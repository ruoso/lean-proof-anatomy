//! Declarations and their dependency edges as `scan` wrote them, and the
//! dominator tree of the content graph built from them (see `nodes`).
//!
//! During `scan`, `Refs` writes `edges.bin`: little-endian `u32` pairs
//! (source, target) of declaration indices, i.e. rows of `decls.tsv`. Every
//! target was exported before its source.

use crate::dom::{dominators, Csr, DomTree, NONE};
use crate::nodes::{Labels, Nodes};
use crate::store::{Col, Store, K};
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Read, Write};
use std::path::Path;

/// Collects the declarations an expression mentions.
pub struct Refs {
    stamp: Col<u32>,
    epoch: u32,
    /// name id -> declaration index
    decl_of: Vec<u32>,
    stack: Vec<u32>,
    pub out: BufWriter<File>,
    pub n_edges: u64,
}

impl Refs {
    pub fn new(work: &Path, out: &Path, expr_cap: usize) -> Refs {
        Refs {
            stamp: Col::new(work, "refs_stamp", expr_cap),
            epoch: 0,
            decl_of: Vec::new(),
            stack: Vec::new(),
            out: BufWriter::with_capacity(1 << 22, File::create(out.join("edges.bin")).unwrap()),
            n_edges: 0,
        }
    }

    pub fn declare(&mut self, names: &[u32], idx: u32) {
        for &n in names {
            let i = n as usize;
            if i >= self.decl_of.len() {
                self.decl_of.resize(i + 1, NONE);
            }
            self.decl_of[i] = idx;
        }
    }

    fn target(&self, name: u32) -> u32 {
        self.decl_of.get(name as usize).copied().unwrap_or(NONE)
    }

    /// Distinct declarations mentioned by `roots`, excluding `own`.
    pub fn collect(&mut self, st: &Store, roots: &[u32], own: u32, out: &mut Vec<u32>) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.epoch = 1; // 0 is the initial stamp of every expression
        }
        out.clear();
        self.stack.extend_from_slice(roots);
        while let Some(e) = self.stack.pop() {
            if self.stamp.get(e as usize) == self.epoch {
                continue;
            }
            self.stamp.set(e as usize, self.epoch);
            match st.kind(e) {
                K::Const => out.push(self.target(st.a(e))),
                K::App | K::Lam | K::Pi => {
                    self.stack.push(st.a(e));
                    self.stack.push(st.b(e));
                }
                K::Let => {
                    self.stack.push(st.a(e));
                    self.stack.push(st.b(e));
                    self.stack.push(st.c(e));
                }
                K::Proj => {
                    out.push(self.target(st.a(e)));
                    self.stack.push(st.c(e));
                }
                K::MData => self.stack.push(st.a(e)),
                _ => {}
            }
        }
        out.sort_unstable();
        out.dedup();
        out.retain(|&t| t != NONE && t != own);
    }

    pub fn write(&mut self, src: u32, dsts: &[u32]) {
        for &d in dsts {
            self.out.write_all(&src.to_le_bytes()).unwrap();
            self.out.write_all(&d.to_le_bytes()).unwrap();
        }
        self.n_edges += dsts.len() as u64;
    }
}

/// One row of `decls.tsv`, as far as the graph needs it.
pub struct DeclRow {
    pub name: String,
    /// `thm`, `def`, `inductive`, `axiom`, `opaque` or `quot`.
    pub kind: String,
    /// Content identity: (true, canonical statement) for a theorem,
    /// (false, content hash) for anything else.
    pub key: (bool, u128),
}

pub struct Analysis {
    pub tree: DomTree,
    pub root: u32,
}

/// Dominator tree of a node graph from `root`. `tree.subtree[v]` is the
/// number of nodes v dominates (itself included); 0 if unreachable.
pub fn analyse(n: usize, edges: &[(u32, u32)], root: u32) -> Analysis {
    let succ = Csr::from_edges(n, edges);
    let pred = succ.reversed(n);
    Analysis { tree: dominators(n, &succ, &pred, root), root }
}

/// Sum of `w` over the nodes each node dominates (itself included).
pub fn dominated_weight(a: &Analysis, w: &[u64]) -> Vec<u64> {
    let n = w.len();
    let mut order: Vec<u32> = (0..n as u32).filter(|&v| a.tree.subtree[v as usize] > 0).collect();
    order.sort_unstable_by_key(|&v| std::cmp::Reverse(a.tree.depth[v as usize]));
    let mut out = vec![0u64; n];
    for &v in &order {
        out[v as usize] += w[v as usize];
        let p = a.tree.idom[v as usize];
        if p != NONE && v != a.root {
            out[p as usize] += out[v as usize];
        }
    }
    out
}

fn hex128(s: &str) -> u128 {
    u128::from_str_radix(s, 16).unwrap_or_else(|_| panic!("bad hash {:?} in decls.tsv", s))
}

pub fn load(dir: &Path) -> (Vec<DeclRow>, Vec<(u32, u32)>) {
    let mut decls = Vec::new();
    for line in BufReader::with_capacity(1 << 22, File::open(dir.join("decls.tsv")).expect("decls.tsv")).lines().skip(1) {
        let line = line.unwrap();
        let f: Vec<&str> = line.splitn(5, '\t').collect();
        let key = if f[1] == "thm" { (true, hex128(f[3])) } else { (false, hex128(f[2])) };
        decls.push(DeclRow { name: f[0].to_string(), kind: f[1].to_string(), key });
    }
    let mut buf = Vec::new();
    File::open(dir.join("edges.bin")).expect("edges.bin (rerun scan)").read_to_end(&mut buf).unwrap();
    let edges = buf
        .chunks_exact(8)
        .map(|c| (u32::from_le_bytes([c[0], c[1], c[2], c[3]]), u32::from_le_bytes([c[4], c[5], c[6], c[7]])))
        .collect();
    (decls, edges)
}

/// `lcas dom`: the dominator tree of the content graph from `root`.
pub fn run(dir: &Path, prefixes: &[String], root: &str, top: usize, chains: &[String]) {
    let (decls, edges) = load(dir);
    let nodes = Nodes::build(&decls, &edges);
    let labels = Labels::new(&nodes, &decls, |n| crate::report::is_project(n, prefixes));
    let name = |v: u32| decls[labels.name[v as usize] as usize].name.as_str();
    let node_of = |want: &str| decls.iter().position(|d| d.name == want).map(|i| nodes.of_decl[i]);
    let Some(rootv) = node_of(root) else {
        eprintln!("root {} not declared", root);
        std::process::exit(1)
    };
    let a = analyse(nodes.n, &nodes.edges, rootv);
    let reached = a.tree.reached;
    println!(
        "{} declarations -> {} content nodes, {} edges -> {} node edges; reachable from {}: {} nodes",
        decls.len(),
        nodes.n,
        edges.len(),
        nodes.edges.len(),
        root,
        reached
    );
    let names_of = |v: u32| nodes.members(v).len();

    let out = dir.join("dom.tsv");
    let mut w = BufWriter::new(File::create(&out).unwrap());
    writeln!(w, "node\tnames\tidom\tdominated\tdepth").unwrap();
    for v in 0..nodes.n as u32 {
        if a.tree.subtree[v as usize] == 0 {
            continue;
        }
        let id = a.tree.idom[v as usize];
        writeln!(
            w,
            "{}\t{}\t{}\t{}\t{}",
            name(v),
            names_of(v),
            if id == NONE || v == a.root { "" } else { name(id) },
            a.tree.subtree[v as usize],
            a.tree.depth[v as usize]
        )
        .unwrap();
    }
    w.flush().unwrap();

    let mut order: Vec<u32> = (0..nodes.n as u32).filter(|&v| v != a.root && a.tree.subtree[v as usize] > 1).collect();
    order.sort_unstable_by_key(|&v| std::cmp::Reverse(a.tree.subtree[v as usize]));
    println!("top {} dominators (dominated = nodes reachable only through it, itself included)", top);
    println!("{:>9} {:>5}  node (names)  [idom]", "nodes", "depth");
    for &v in order.iter().take(top) {
        let id = a.tree.idom[v as usize];
        println!(
            "{:>9} {:>5}  {} ({})  [{}]",
            a.tree.subtree[v as usize],
            a.tree.depth[v as usize],
            name(v),
            names_of(v),
            if id == a.root { "<root>" } else { name(id) }
        );
    }

    // Spine: from the root, follow the child that dominates the most.
    let mut children: Vec<Vec<u32>> = vec![Vec::new(); nodes.n];
    for v in 0..nodes.n as u32 {
        let p = a.tree.idom[v as usize];
        if p != NONE && v != a.root && a.tree.subtree[v as usize] > 0 {
            children[p as usize].push(v);
        }
    }
    println!("\nspine (largest child at each step, while it dominates >= 1% of the reachable nodes):");
    let mut v = a.root;
    let mut steps = 0;
    loop {
        println!("  {:>9}  {} ({})", a.tree.subtree[v as usize], name(v), names_of(v));
        let Some(&c) = children[v as usize].iter().max_by_key(|&&c| a.tree.subtree[c as usize]) else { break };
        if (a.tree.subtree[c as usize] as usize) * 100 < reached {
            break;
        }
        v = c;
        steps += 1;
    }
    println!("  ({} steps)", steps);

    for c in chains {
        println!("\nchain {}:", c);
        let Some(mut v) = node_of(c) else {
            println!("  not declared");
            continue;
        };
        if a.tree.subtree[v as usize] == 0 {
            println!("  not reachable from {}", root);
            continue;
        }
        loop {
            println!("  {:>9}  {} ({})", a.tree.subtree[v as usize], name(v), names_of(v));
            if v == a.root {
                break;
            }
            v = a.tree.idom[v as usize];
        }
    }
}
