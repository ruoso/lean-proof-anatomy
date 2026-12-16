//! The content graph: the unit of every analysis.
//!
//! A **node** is a piece of content, not a name:
//!
//! * a theorem is its canonical statement (L1), since proofs are irrelevant;
//! * every other declaration is its content hash (L0), which covers its
//!   type and body.
//!
//! Declarations with the same content are the same node, whatever they are
//! called and however many times they were written. A node's dependencies
//! are those of its **representative**, its first declaration in export
//! order: for a definition every copy has the same body, and for a theorem
//! one proof is enough, the other copies' proofs being redundant work.
//!
//! This makes the graph acyclic by construction. The representative's
//! dependencies were all exported before it, so each points to a node whose
//! representative comes earlier still. Node ids follow the order of their
//! representatives, so every edge goes from a higher id to a lower one, and
//! one pass in id order visits dependencies first.
//!
//! Names never enter the graph. [`Labels`] picks, for display only, which of
//! a node's names to show and whether it counts as project or library code.

use crate::graph::DeclRow;
use crate::report::is_generated;
use rustc_hash::FxHashMap;

pub struct Nodes {
    pub n: usize,
    /// Declaration (row of `decls.tsv`) -> node.
    pub of_decl: Vec<u32>,
    /// Node -> its representative: the first declaration with its content.
    pub rep: Vec<u32>,
    start: Vec<u32>,
    list: Vec<u32>,
    /// Dependencies between nodes, from representatives only; sorted,
    /// without repeats, and every edge goes from a higher id to a lower one.
    pub edges: Vec<(u32, u32)>,
}

impl Nodes {
    /// `decls` in export order; `edges` between declaration indices, each
    /// from a declaration to one exported before it.
    pub fn build(decls: &[DeclRow], edges: &[(u32, u32)]) -> Nodes {
        let mut id: FxHashMap<(bool, u128), u32> = FxHashMap::default();
        let mut of_decl = Vec::with_capacity(decls.len());
        let mut rep = Vec::new();
        for (i, d) in decls.iter().enumerate() {
            let next = rep.len() as u32;
            let v = *id.entry(d.key).or_insert(next);
            if v == next {
                rep.push(i as u32);
            }
            of_decl.push(v);
        }
        let n = rep.len();
        let mut start = vec![0u32; n + 1];
        for &v in &of_decl {
            start[v as usize + 1] += 1;
        }
        for v in 0..n {
            start[v + 1] += start[v];
        }
        let mut fill = start.clone();
        let mut list = vec![0u32; decls.len()];
        for (i, &v) in of_decl.iter().enumerate() {
            list[fill[v as usize] as usize] = i as u32;
            fill[v as usize] += 1;
        }
        let mut e: Vec<(u32, u32)> = edges
            .iter()
            .filter(|&&(s, _)| rep[of_decl[s as usize] as usize] == s)
            .map(|&(s, d)| (of_decl[s as usize], of_decl[d as usize]))
            .filter(|(a, b)| a != b)
            .collect();
        e.sort_unstable();
        e.dedup();
        for &(a, b) in &e {
            assert!(a > b, "node edge {} -> {} does not point to an earlier node: edges must follow export order", a, b);
        }
        Nodes { n, of_decl, rep, start, list, edges: e }
    }

    /// The declarations with this node's content, in export order (the
    /// representative first).
    pub fn members(&self, v: u32) -> &[u32] {
        &self.list[self.start[v as usize] as usize..self.start[v as usize + 1] as usize]
    }
}

/// What to call each node, decided only for display.
pub struct Labels {
    /// The member shown as the node's name, the first in export order of:
    /// hand-written library names (the established name of a fact the
    /// project restates), hand-written project names, generated names.
    pub name: Vec<u32>,
    /// Project code: the representative (whose proof the node uses) is.
    pub project: Vec<bool>,
    /// The shown name is hand-written.
    pub written: Vec<bool>,
}

impl Labels {
    pub fn new(nodes: &Nodes, decls: &[DeclRow], is_project: impl Fn(&str) -> bool) -> Labels {
        let mut name = Vec::with_capacity(nodes.n);
        let mut project = Vec::with_capacity(nodes.n);
        let mut written = Vec::with_capacity(nodes.n);
        for v in 0..nodes.n as u32 {
            let m = nodes.members(v);
            let shown = *m.iter().min_by_key(|&&i| (is_generated(&decls[i as usize].name), is_project(&decls[i as usize].name))).unwrap();
            name.push(shown);
            written.push(!is_generated(&decls[shown as usize].name));
            project.push(is_project(&decls[nodes.rep[v as usize] as usize].name));
        }
        Labels { name, project, written }
    }
}
