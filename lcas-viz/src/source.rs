//! Approximate declaration → source location, by scanning `.lean` files for
//! declaration keywords and tracking `namespace`/`section`/`end`. Good
//! enough to find most declarations; an exact map needs Lean itself
//! (`findDeclarationRanges`), which means building the project.

use rustc_hash::FxHashMap;
use std::path::{Path, PathBuf};

pub struct Loc {
    pub file: u32,
    pub line: u32,
}

pub struct Sources {
    pub root: PathBuf,
    pub files: Vec<PathBuf>,
    pub by_name: FxHashMap<String, Loc>,
    texts: FxHashMap<u32, Vec<String>>,
}

const KEYWORDS: &[&str] = &["theorem", "lemma", "def", "abbrev", "structure", "class", "instance", "inductive", "opaque", "axiom"];
const MODIFIERS: &[&str] = &["private", "protected", "noncomputable", "partial", "unsafe", "nonrec", "public"];

fn lean_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    let mut entries: Vec<_> = rd.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            lean_files(&p, out);
        } else if p.extension().is_some_and(|e| e == "lean") {
            out.push(p);
        }
    }
}

/// The declared name on a line, if it starts a declaration.
fn decl_name(line: &str) -> Option<&str> {
    let mut rest = line.trim_start();
    // attributes: @[...]
    while rest.starts_with("@[") {
        let end = rest.find(']')?;
        rest = rest[end + 1..].trim_start();
    }
    loop {
        let w = rest.split_whitespace().next()?;
        if MODIFIERS.contains(&w) {
            rest = rest[w.len()..].trim_start();
        } else {
            break;
        }
    }
    let kw = rest.split_whitespace().next()?;
    if !KEYWORDS.contains(&kw) {
        return None;
    }
    let name = rest[kw.len()..].split_whitespace().next()?;
    let name = name.trim_end_matches(':');
    if name.is_empty() || name.starts_with(['(', '{', '[', '⦃', ':']) {
        return None; // anonymous instance
    }
    Some(name)
}

impl Sources {
    pub fn scan(root: &Path) -> Sources {
        let mut files = Vec::new();
        lean_files(root, &mut files);
        let mut by_name = FxHashMap::default();
        for (fi, f) in files.iter().enumerate() {
            let Ok(text) = std::fs::read_to_string(f) else { continue };
            // Scope stack: (is_namespace, name)
            let mut scopes: Vec<(bool, String)> = Vec::new();
            for (li, line) in text.lines().enumerate() {
                let t = line.trim_start();
                if let Some(ns) = t.strip_prefix("namespace ") {
                    scopes.push((true, ns.trim().to_string()));
                    continue;
                }
                if t == "section" || t.starts_with("section ") {
                    scopes.push((false, String::new()));
                    continue;
                }
                if t == "end" || t.starts_with("end ") {
                    scopes.pop();
                    continue;
                }
                if line.starts_with(' ') {
                    continue; // declarations of interest start a line
                }
                let Some(name) = decl_name(line) else { continue };
                let full = if let Some(r) = name.strip_prefix("_root_.") {
                    r.to_string()
                } else {
                    let mut parts: Vec<&str> = scopes.iter().filter(|s| s.0).map(|s| s.1.as_str()).collect();
                    parts.push(name);
                    parts.join(".")
                };
                by_name.entry(full).or_insert(Loc { file: fi as u32, line: li as u32 + 1 });
            }
        }
        Sources { root: root.to_path_buf(), files, by_name, texts: FxHashMap::default() }
    }

    /// Location of a declaration name as the export spells it.
    pub fn find(&self, name: &str) -> Option<&Loc> {
        let n = lcas::report::unprivate(name);
        if let Some(l) = self.by_name.get(n) {
            return Some(l);
        }
        // Generated auxiliaries: the nearest declared prefix.
        let mut s = n;
        while let Some(d) = s.rfind('.') {
            s = &s[..d];
            if let Some(l) = self.by_name.get(s) {
                return Some(l);
            }
        }
        None
    }

    pub fn rel(&self, loc: &Loc) -> String {
        let p = &self.files[loc.file as usize];
        format!("{}:{}", p.strip_prefix(&self.root).unwrap_or(p).display(), loc.line)
    }

    /// The doc comment above a declaration and its header, up to `:=`.
    pub fn snippet(&mut self, loc: &Loc) -> (String, String) {
        let lines = self.texts.entry(loc.file).or_insert_with(|| {
            std::fs::read_to_string(&self.files[loc.file as usize]).unwrap_or_default().lines().map(|s| s.to_string()).collect()
        });
        let at = loc.line as usize - 1;
        // doc comment: walk up from the line above while inside /-- ... -/
        let mut doc = Vec::new();
        if at > 0 && lines[at - 1].trim_end().ends_with("-/") {
            let mut i = at - 1;
            loop {
                doc.push(lines[i].as_str());
                if lines[i].trim_start().starts_with("/--") || i == 0 || doc.len() > 40 {
                    break;
                }
                i -= 1;
            }
            doc.reverse();
        }
        let mut head = Vec::new();
        for l in lines.iter().skip(at).take(25) {
            head.push(l.as_str());
            if l.contains(":=") || l.trim_end().ends_with(" where") || l.trim_end() == "where" {
                break;
            }
        }
        (doc.join("\n"), head.join("\n"))
    }
}
