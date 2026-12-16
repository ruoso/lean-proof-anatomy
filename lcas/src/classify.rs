//! `lcas classify`: which declarations of an export are the project's and
//! which are library code, when the project has no common name prefix.
//!
//! The rules, in order, for each declaration:
//!
//! 1. **Known library names** (from a reference edition or a list) are
//!    library, also behind a `_private` prefix.
//! 2. **Private names** carry their module: library if its top-level module
//!    is a library one (`Mathlib`, `Init`, `Lean`, …), project otherwise.
//! 3. **Project namespaces** are the top-level namespaces of private names
//!    from project modules that no known library name uses. A name in one
//!    of them is project.
//! 4. **Anything else** is decided by its dependencies, in export order (so
//!    they are already decided): project if it uses any project
//!    declaration, library otherwise.

use crate::report::unprivate;
use rustc_hash::{FxHashMap, FxHashSet};

pub const LIBRARY_MODULES: &[&str] = &["Mathlib", "Init", "Lean", "Std", "Batteries", "Aesop", "Qq", "Plausible", "ImportGraph", "LeanSearchClient", "ProofWidgets"];

/// The module of a private name (`_private.<Module>.0.<name>`), top level.
fn private_module(name: &str) -> Option<&str> {
    let rest = name.strip_prefix("_private.")?;
    let p = rest.find(".0.")?;
    Some(rest[..p].split('.').next().unwrap())
}

fn top(name: &str) -> Option<&str> {
    name.split_once('.').map(|(a, _)| a)
}

#[derive(Debug, Default)]
pub struct Outcome {
    /// Per declaration: project?
    pub project: Vec<bool>,
    pub project_namespaces: Vec<(String, usize)>,
    /// (rule, project, library) counts.
    pub by_rule: Vec<(&'static str, usize, usize)>,
}

/// `names` in export order; `edges` from a declaration to ones exported
/// before it.
pub fn classify(names: &[&str], edges: &[(u32, u32)], known: &FxHashSet<String>, library_modules: &[String]) -> Outcome {
    let n = names.len();
    let is_lib_module = |m: &str| library_modules.iter().any(|l| l == m);
    let lib_ns: FxHashSet<&str> = known.iter().filter_map(|x| top(x)).collect();
    let mut evidence: FxHashMap<&str, usize> = FxHashMap::default();
    for &x in names {
        if let Some(m) = private_module(x) {
            if !is_lib_module(m) {
                if let Some(t) = top(unprivate(x)) {
                    *evidence.entry(t).or_default() += 1;
                }
            }
        }
    }
    let proj_ns: FxHashSet<&str> = evidence.keys().copied().filter(|t| !lib_ns.contains(t)).collect();

    const UNDECIDED: u8 = 2;
    let mut cls = vec![UNDECIDED; n];
    let mut rule = vec![0u8; n];
    for (i, &x) in names.iter().enumerate() {
        let u = unprivate(x);
        if known.contains(x) || known.contains(u) {
            cls[i] = 0;
        } else if let Some(m) = private_module(x) {
            cls[i] = !is_lib_module(m) as u8;
            rule[i] = 1;
        } else if top(u).is_some_and(|t| proj_ns.contains(t)) {
            cls[i] = 1;
            rule[i] = 2;
        } else {
            rule[i] = 3;
        }
    }
    let mut start = vec![0usize; n + 1];
    for &(s, _) in edges {
        start[s as usize + 1] += 1;
    }
    for i in 0..n {
        start[i + 1] += start[i];
    }
    let mut deps = vec![0u32; edges.len()];
    let mut fill = start.clone();
    for &(s, t) in edges {
        assert!(t < s, "edge {} -> {} is not dependency-ordered", s, t);
        deps[fill[s as usize]] = t;
        fill[s as usize] += 1;
    }
    for i in 0..n {
        if cls[i] == UNDECIDED {
            cls[i] = deps[start[i]..start[i + 1]].iter().any(|&d| cls[d as usize] == 1) as u8;
        }
    }
    const RULES: [&str; 4] = ["known library name", "private name, by module", "project namespace", "by dependencies"];
    let mut by_rule: Vec<(&'static str, usize, usize)> = RULES.iter().map(|&r| (r, 0, 0)).collect();
    for i in 0..n {
        if cls[i] == 1 {
            by_rule[rule[i] as usize].1 += 1;
        } else {
            by_rule[rule[i] as usize].2 += 1;
        }
    }
    let mut project_namespaces: Vec<(String, usize)> = proj_ns.iter().map(|&t| (t.to_string(), evidence[t])).collect();
    project_namespaces.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    Outcome { project: cls.iter().map(|&c| c == 1).collect(), project_namespaces, by_rule }
}
