//! Dependency graph and dominator trees over it, at three levels:
//!
//! * `name`: one node per declaration (an inductive block is one node).
//! * `fold`: generated auxiliaries (`_proof_N`, `match_N`, ...) declared before
//!   their owner are folded into it. Ones declared after it (equation lemmas,
//!   made on first use) stay separate: they depend on the owner.
//! * `stmt`: `fold`, plus hand-written theorems with the same canonical
//!   statement, and hand-written definitions with the same content, merged
//!   into one node. Every such merge is backed by a kernel-checkable bridge
//!   (equal statements) or by definitional identity (equal content).
//!
//! During `scan`, `Refs` writes `edges.bin`: little-endian `u32` pairs
//! (source, target) of declaration indices, i.e. rows of `decls.tsv`.

use crate::dom::{dominators, Csr, DomTree, NONE};
use crate::report::is_generated;
use crate::store::{Col, Store, K};
use rustc_hash::FxHashMap;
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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Level {
    Name,
    Fold,
    Stmt,
}

impl Level {
    pub fn parse(s: &str) -> Option<Level> {
        match s {
            "name" => Some(Level::Name),
            "fold" => Some(Level::Fold),
            "stmt" => Some(Level::Stmt),
            _ => None,
        }
    }
    pub fn str(self) -> &'static str {
        match self {
            Level::Name => "name",
            Level::Fold => "fold",
            Level::Stmt => "stmt",
        }
    }
}

/// One row of `decls.tsv`, as far as the graph needs it.
pub struct DeclRow {
    pub name: String,
    /// `thm`, `def`, `inductive`, `axiom`, `opaque` or `quot`.
    pub kind: String,
    /// Merge key at the `stmt` level: statement hash for theorems, content
    /// hash for definitions, none otherwise.
    pub key: Option<String>,
}

fn find(p: &mut [u32], mut x: u32) -> u32 {
    while p[x as usize] != x {
        p[x as usize] = p[p[x as usize] as usize];
        x = p[x as usize];
    }
    x
}

fn union(p: &mut [u32], a: u32, b: u32) {
    let (a, b) = (find(p, a), find(p, b));
    if a != b {
        // Keep the smaller index (the earlier declaration) as the root.
        let (lo, hi) = if a < b { (a, b) } else { (b, a) };
        p[hi as usize] = lo;
    }
}

/// The declaration a generated name belongs to: strip trailing components
/// until a declared, hand-written name is left.
pub fn owner(name: &str, by_name: &FxHashMap<&str, u32>) -> Option<u32> {
    let mut s = name;
    while let Some(dot) = s.rfind('.') {
        s = &s[..dot];
        if let Some(&i) = by_name.get(s) {
            if !is_generated(s) {
                return Some(i);
            }
        }
    }
    None
}

/// Declaration -> node, and node count.
pub fn classes(decls: &[DeclRow], level: Level) -> (Vec<u32>, usize) {
    let n = decls.len();
    let mut p: Vec<u32> = (0..n as u32).collect();
    if level != Level::Name {
        let by_name: FxHashMap<&str, u32> = decls.iter().enumerate().map(|(i, d)| (d.name.as_str(), i as u32)).collect();
        for (i, d) in decls.iter().enumerate() {
            if is_generated(&d.name) {
                // Only auxiliaries created while the owner was elaborated
                // (declared before it) are part of it. Equation lemmas and
                // the like are made later, on first use, and depend on the
                // owner's dependents; folding them would make cycles.
                if let Some(o) = owner(&d.name, &by_name).filter(|&o| (i as u32) < o) {
                    union(&mut p, i as u32, o);
                }
            }
        }
    }
    if level == Level::Stmt {
        // Only hand-written declarations merge by key: generated side goals
        // of unrelated proofs often share a statement, and merging them would
        // merge their owners.
        let mut first: FxHashMap<&str, u32> = FxHashMap::default();
        for (i, d) in decls.iter().enumerate() {
            if is_generated(&d.name) {
                continue;
            }
            if let Some(k) = &d.key {
                let f = *first.entry(k.as_str()).or_insert(i as u32);
                union(&mut p, i as u32, f);
            }
        }
    }
    let mut node = vec![NONE; n];
    let mut count = 0usize;
    let mut cls = vec![0u32; n];
    for i in 0..n as u32 {
        let r = find(&mut p, i) as usize;
        if node[r] == NONE {
            node[r] = count as u32;
            count += 1;
        }
        cls[i as usize] = node[r];
    }
    (cls, count)
}

pub struct Analysis {
    pub cls: Vec<u32>,
    pub n: usize,
    pub tree: DomTree,
    /// Declarations per node.
    pub weight: Vec<u64>,
    /// Declarations dominated by each node (itself included).
    pub dominated: Vec<u64>,
    pub root: u32,
    pub n_edges: usize,
}

/// Edges between nodes of a level, without self-loops or repeats.
pub fn node_edges(cls: &[u32], edges: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let mut e: Vec<(u32, u32)> = edges
        .iter()
        .map(|&(s, d)| (cls[s as usize], cls[d as usize]))
        .filter(|(s, d)| s != d)
        .collect();
    e.sort_unstable();
    e.dedup();
    e
}

pub fn analyse(decls: &[DeclRow], edges: &[(u32, u32)], level: Level, root_decl: u32) -> Analysis {
    let (cls, n) = classes(decls, level);
    let e = node_edges(&cls, edges);
    let succ = Csr::from_edges(n, &e);
    let pred = succ.reversed(n);
    let root = cls[root_decl as usize];
    let tree = dominators(n, &succ, &pred, root);
    let mut weight = vec![0u64; n];
    for &c in &cls {
        weight[c as usize] += 1;
    }
    // Weighted subtree sizes: children before parents (deeper first).
    let mut order: Vec<u32> = (0..n as u32).filter(|&v| tree.subtree[v as usize] > 0).collect();
    order.sort_unstable_by_key(|&v| std::cmp::Reverse(tree.depth[v as usize]));
    let mut dominated = vec![0u64; n];
    for &v in &order {
        dominated[v as usize] += weight[v as usize];
        let p = tree.idom[v as usize];
        if p != NONE && v != root {
            dominated[p as usize] += dominated[v as usize];
        }
    }
    Analysis { cls, n, tree, weight, dominated, root, n_edges: e.len() }
}

pub fn load(dir: &Path) -> (Vec<DeclRow>, Vec<(u32, u32)>) {
    let mut decls = Vec::new();
    for line in BufReader::with_capacity(1 << 22, File::open(dir.join("decls.tsv")).expect("decls.tsv")).lines().skip(1) {
        let line = line.unwrap();
        let f: Vec<&str> = line.splitn(5, '\t').collect();
        let key = match f[1] {
            "thm" => Some(format!("s{}", f[3])),
            "def" => Some(format!("c{}", f[2])),
            _ => None,
        };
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

/// Representative name of a node: a hand-written member, the shortest.
pub fn rep_names(decls: &[DeclRow], cls: &[u32], n: usize) -> Vec<String> {
    let mut rep: Vec<Option<usize>> = vec![None; n];
    for (i, d) in decls.iter().enumerate() {
        let c = cls[i] as usize;
        let better = match rep[c] {
            None => true,
            Some(j) => {
                let o = &decls[j].name;
                (is_generated(&d.name), d.name.len()) < (is_generated(o), o.len())
            }
        };
        if better {
            rep[c] = Some(i);
        }
    }
    rep.into_iter().map(|r| r.map(|i| decls[i].name.clone()).unwrap_or_default()).collect()
}

pub fn run(dir: &Path, level: Level, root: &str, top: usize, chains: &[String]) {
    let (decls, edges) = load(dir);
    let Some(root_decl) = decls.iter().position(|d| d.name == root) else {
        eprintln!("root {} not declared", root);
        std::process::exit(1)
    };
    let a = analyse(&decls, &edges, level, root_decl as u32);
    let names = rep_names(&decls, &a.cls, a.n);
    let reached = a.tree.reached;
    let reached_decls: u64 = a.dominated[a.root as usize];
    println!(
        "level {}: {} decls -> {} nodes, {} raw edges -> {} edges; reachable from {}: {} nodes, {} decls",
        level.str(),
        decls.len(),
        a.n,
        edges.len(),
        a.n_edges,
        root,
        reached,
        reached_decls
    );

    let out = dir.join(format!("dom_{}.tsv", level.str()));
    let mut w = BufWriter::new(File::create(&out).unwrap());
    writeln!(w, "node\tmembers\tidom\tdominated_decls\tdominated_nodes\tdepth").unwrap();
    for v in 0..a.n {
        if a.tree.subtree[v] == 0 {
            continue;
        }
        let id = a.tree.idom[v];
        writeln!(
            w,
            "{}\t{}\t{}\t{}\t{}\t{}",
            names[v],
            a.weight[v],
            if id == NONE { "" } else { &names[id as usize] },
            a.dominated[v],
            a.tree.subtree[v],
            a.tree.depth[v]
        )
        .unwrap();
    }
    w.flush().unwrap();

    let mut order: Vec<u32> = (0..a.n as u32).filter(|&v| v != a.root && a.tree.subtree[v as usize] > 1).collect();
    order.sort_unstable_by_key(|&v| std::cmp::Reverse(a.dominated[v as usize]));
    println!("top {} dominators (dominated = declarations reachable only through it, itself included)", top);
    println!("{:>9} {:>7} {:>5}  node (members)  [idom]", "decls", "nodes", "depth");
    for &v in order.iter().take(top) {
        let id = a.tree.idom[v as usize];
        println!(
            "{:>9} {:>7} {:>5}  {} ({})  [{}]",
            a.dominated[v as usize],
            a.tree.subtree[v as usize],
            a.tree.depth[v as usize],
            names[v as usize],
            a.weight[v as usize],
            if id == a.root { "<root>".to_string() } else { names[id as usize].clone() }
        );
    }

    // Spine: from the root, follow the child that dominates the most.
    let mut children: Vec<Vec<u32>> = vec![Vec::new(); a.n];
    for v in 0..a.n as u32 {
        let p = a.tree.idom[v as usize];
        if p != NONE && v != a.root {
            children[p as usize].push(v);
        }
    }
    println!("\nspine (largest child at each step, while it dominates >= 1% of the reachable decls):");
    let mut v = a.root;
    let mut steps = 0;
    loop {
        println!("  {:>9}  {} ({})", a.dominated[v as usize], names[v as usize], a.weight[v as usize]);
        let Some(&c) = children[v as usize].iter().max_by_key(|&&c| a.dominated[c as usize]) else { break };
        if a.dominated[c as usize] * 100 < reached_decls {
            break;
        }
        v = c;
        steps += 1;
    }
    println!("  ({} steps)", steps);

    for c in chains {
        println!("\nchain {}:", c);
        let Some(i) = decls.iter().position(|d| &d.name == c) else {
            println!("  not declared");
            continue;
        };
        let mut v = a.cls[i];
        if a.tree.subtree[v as usize] == 0 {
            println!("  not reachable from {}", root);
            continue;
        }
        loop {
            println!("  {:>9}  {} ({})", a.dominated[v as usize], names[v as usize], a.weight[v as usize]);
            if v == a.root {
                break;
            }
            v = a.tree.idom[v as usize];
        }
    }
}
