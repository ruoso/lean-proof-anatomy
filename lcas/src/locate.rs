//! Source locations of declarations, from the `.ilean` files a Lean build
//! writes next to its `.olean` files (`.lake/build/lib/lean`). Each holds,
//! for its module, the range of every declaration (`decls`: start line,
//! column, end line, column, then the name's range; lines from 0).
//!
//! The export has no positions, so this is how a report points back at the
//! source. The `.ilean` files must come from the same build as the export.

use serde_json::Value;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;

fn walk(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            walk(&p, out);
        } else if p.extension().is_some_and(|x| x == "ilean") {
            out.push(p);
        }
    }
}

/// Write OUTDIR/locations.tsv: name, source file (the module path, relative
/// to the package's source directory), line of the name, last line; lines
/// from 1.
pub fn run(dirs: &[std::path::PathBuf], out: &Path) {
    let mut files = Vec::new();
    for d in dirs {
        walk(d, &mut files);
    }
    files.sort();
    let mut w = BufWriter::new(File::create(out.join("locations.tsv")).unwrap());
    writeln!(w, "name\tfile\tline\tend").unwrap();
    let (mut n, mut bad) = (0usize, 0usize);
    for f in &files {
        let Ok(v) = serde_json::from_reader::<_, Value>(std::io::BufReader::new(File::open(f).unwrap())) else {
            bad += 1;
            continue;
        };
        let (Some(module), Some(decls)) = (v.get("module").and_then(|m| m.as_str()), v.get("decls").and_then(|d| d.as_object())) else {
            bad += 1;
            continue;
        };
        let file = format!("{}.lean", module.replace('.', "/"));
        for (name, r) in decls {
            let Some(r) = r.as_array() else { continue };
            let num = |i: usize| r.get(i).and_then(|x| x.as_u64());
            let (Some(end), Some(sel)) = (num(2), num(4).or(num(0))) else { continue };
            writeln!(w, "{}\t{}\t{}\t{}", name, file, sel + 1, end + 1).unwrap();
            n += 1;
        }
    }
    w.flush().unwrap();
    println!("{} .ilean files ({} unreadable), {} declarations -> locations.tsv", files.len(), bad, n);
}

/// Read OUTDIR/locations.tsv, if present: name -> "file:line".
pub fn load(dir: &Path) -> Option<rustc_hash::FxHashMap<String, String>> {
    use std::io::BufRead;
    let f = File::open(dir.join("locations.tsv")).ok()?;
    let mut m = rustc_hash::FxHashMap::default();
    for line in std::io::BufReader::new(f).lines().skip(1) {
        let line = line.unwrap();
        let mut p = line.split('\t');
        if let (Some(n), Some(file), Some(l)) = (p.next(), p.next(), p.next()) {
            m.insert(n.to_string(), format!("{}:{}", file, l));
        }
    }
    Some(m)
}
