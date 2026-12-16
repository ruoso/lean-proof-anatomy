//! Fan-out: how a node's dependencies split among its direct children.
//!
//! For a node v with children c_1..c_k, closure(c_i) is everything c_i
//! depends on (itself included). A node of closure(v) is *exclusive* to c_i
//! when no other child reaches it, and *shared* otherwise.
//!
//! All of this comes from one pass over closure(v) in dependency order
//! (dependents first): each child gets a bit, and every node's mask is the
//! OR of its predecessors' masks. popcount(mask) is the number of children
//! that reach the node. With more than 64 children the mask is several words.
//!
//! Cycles (statement merges can create them) are collapsed first: the pass
//! runs over strongly connected components, whose order Tarjan's algorithm
//! gives for free (a component is finished after everything it reaches).

use crate::dom::Csr;
use crate::graph::{classes, load, node_edges, owner, rep_names, Level};
use crate::report::is_generated;
use rustc_hash::FxHashMap;
use crate::report::is_project;
use serde_json::json;
use std::collections::BinaryHeap;
use std::io::Write;
use std::path::Path;

/// Strongly connected components. Returns (component of each node, count);
/// component ids are in finishing order, so every edge goes from a higher
/// id to a lower or equal one.
pub fn scc(n: usize, succ: &Csr) -> (Vec<u32>, usize) {
    const UNSEEN: u32 = u32::MAX;
    let mut index = vec![UNSEEN; n];
    let mut low = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut comp = vec![UNSEEN; n];
    let mut stack: Vec<u32> = Vec::new();
    let mut call: Vec<(u32, usize)> = Vec::new();
    let (mut next, mut ncomp) = (0u32, 0u32);
    for s in 0..n as u32 {
        if index[s as usize] != UNSEEN {
            continue;
        }
        call.push((s, 0));
        index[s as usize] = next;
        low[s as usize] = next;
        next += 1;
        stack.push(s);
        on_stack[s as usize] = true;
        while let Some(&mut (v, ref mut i)) = call.last_mut() {
            let nb = succ.neighbours(v);
            if *i < nb.len() {
                let w = nb[*i];
                *i += 1;
                if index[w as usize] == UNSEEN {
                    index[w as usize] = next;
                    low[w as usize] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w as usize] = true;
                    call.push((w, 0));
                } else if on_stack[w as usize] {
                    low[v as usize] = low[v as usize].min(index[w as usize]);
                }
                continue;
            }
            call.pop();
            if let Some(&(p, _)) = call.last() {
                low[p as usize] = low[p as usize].min(low[v as usize]);
            }
            if low[v as usize] == index[v as usize] {
                loop {
                    let w = stack.pop().unwrap();
                    on_stack[w as usize] = false;
                    comp[w as usize] = ncomp;
                    if w == v {
                        break;
                    }
                }
                ncomp += 1;
            }
        }
    }
    (comp, ncomp as usize)
}

/// The component graph, with two weights per component.
pub struct Dag {
    pub n: usize,
    pub succ: Csr,
    pub w_all: Vec<u64>,
    pub w_proj: Vec<u64>,
    // scratch
    stamp: Vec<u32>,
    pos: Vec<u32>,
    epoch: u32,
}

impl Dag {
    pub fn new(n: usize, edges: &[(u32, u32)], w_all: Vec<u64>, w_proj: Vec<u64>) -> (Dag, Vec<u32>) {
        let g = Csr::from_edges(n, edges);
        let (comp, nc) = scc(n, &g);
        let mut ce: Vec<(u32, u32)> = edges.iter().map(|&(a, b)| (comp[a as usize], comp[b as usize])).filter(|(a, b)| a != b).collect();
        ce.sort_unstable();
        ce.dedup();
        let (mut wa, mut wp) = (vec![0u64; nc], vec![0u64; nc]);
        for v in 0..n {
            wa[comp[v] as usize] += w_all[v];
            wp[comp[v] as usize] += w_proj[v];
        }
        (Dag { n: nc, succ: Csr::from_edges(nc, &ce), w_all: wa, w_proj: wp, stamp: vec![0; nc], pos: vec![0; nc], epoch: 0 }, comp)
    }

    /// closure(v) (v included), sorted dependents first.
    fn closure(&mut self, v: u32) -> Vec<u32> {
        self.epoch += 1;
        let mut out = vec![v];
        self.stamp[v as usize] = self.epoch;
        let mut i = 0;
        while i < out.len() {
            let x = out[i];
            i += 1;
            for &y in self.succ.neighbours(x) {
                if self.stamp[y as usize] != self.epoch {
                    self.stamp[y as usize] = self.epoch;
                    out.push(y);
                }
            }
        }
        // Higher component id = finished later = closer to the dependents.
        out.sort_unstable_by(|a, b| b.cmp(a));
        for (p, &x) in out.iter().enumerate() {
            self.pos[x as usize] = p as u32;
        }
        out
    }

    /// Fan-out of `v` with children grouped for display: `group[x]` is the
    /// node that x is shown as (its owner, for generated auxiliaries; itself
    /// otherwise). Nodes of v's own group that v reaches through its group
    /// count as part of v; their dependencies are v's children. Children
    /// with the same group share one bit, so a row's closure is the union.
    pub fn fanout(&mut self, v: u32, group: &[u32], top_pairs: usize) -> Fanout {
        let cl = self.closure(v);
        let gv = group[v as usize];
        // v's own part: v plus its group members reachable through the group.
        let mut is_self = vec![false; cl.len()];
        let mut st = vec![v];
        is_self[0] = true;
        let mut keys: Vec<u32> = Vec::new();
        let mut bit_of: rustc_hash::FxHashMap<u32, usize> = rustc_hash::FxHashMap::default();
        let mut seeds: Vec<(usize, usize)> = Vec::new();
        while let Some(x) = st.pop() {
            for &y in self.succ.neighbours(x) {
                let q = self.pos[y as usize] as usize;
                if group[y as usize] == gv {
                    if !is_self[q] {
                        is_self[q] = true;
                        st.push(y);
                    }
                    continue;
                }
                let g = group[y as usize];
                let b = *bit_of.entry(g).or_insert_with(|| {
                    keys.push(g);
                    keys.len() - 1
                });
                seeds.push((q, b));
            }
        }
        // A seed can turn out to be part of v (reached later through the group).
        seeds.retain(|&(q, _)| !is_self[q]);
        let k = keys.len();
        let words = k.div_ceil(64).max(1);
        let mut mask = vec![0u64; cl.len() * words];
        for &(q, b) in &seeds {
            mask[q * words + b / 64] |= 1 << (b % 64);
        }
        // Propagate, dependents first; v's own part carries no bits.
        for (p, &x) in cl.iter().enumerate() {
            if is_self[p] {
                continue;
            }
            for &y in self.succ.neighbours(x) {
                let q = self.pos[y as usize] as usize;
                for w in 0..words {
                    let m = mask[p * words + w];
                    mask[q * words + w] |= m;
                }
            }
        }
        let mut ch: Vec<ChildStat> = keys
            .iter()
            .map(|&g| ChildStat { node: g, closure: 0, closure_proj: 0, exclusive: 0, exclusive_proj: 0 })
            .collect();
        let mut hist: Vec<(u64, u64)> = vec![(0, 0); k + 1];
        let (mut own, mut own_proj) = (0u64, 0u64);
        for (p, &x) in cl.iter().enumerate() {
            let (wa, wp) = (self.w_all[x as usize], self.w_proj[x as usize]);
            if is_self[p] {
                own += wa;
                own_proj += wp;
                continue;
            }
            let m = &mask[p * words..(p + 1) * words];
            let cnt: u32 = m.iter().map(|w| w.count_ones()).sum();
            hist[cnt as usize].0 += wa;
            hist[cnt as usize].1 += wp;
            for (wi, &word) in m.iter().enumerate() {
                let mut b = word;
                while b != 0 {
                    let i = wi * 64 + b.trailing_zeros() as usize;
                    b &= b - 1;
                    ch[i].closure += wa;
                    ch[i].closure_proj += wp;
                    if cnt == 1 {
                        ch[i].exclusive += wa;
                        ch[i].exclusive_proj += wp;
                    }
                }
            }
        }
        // Pairwise overlap among the largest children.
        let mut order: Vec<usize> = (0..k).collect();
        order.sort_by_key(|&i| std::cmp::Reverse((ch[i].closure_proj, ch[i].closure)));
        order.truncate(top_pairs);
        let t = order.len();
        let mut pair = vec![(0u64, 0u64); t * t];
        for (p, &x) in cl.iter().enumerate() {
            if is_self[p] {
                continue;
            }
            let m = &mask[p * words..(p + 1) * words];
            let has: Vec<usize> = (0..t).filter(|&a| m[order[a] / 64] >> (order[a] % 64) & 1 == 1).collect();
            if has.len() < 2 {
                continue;
            }
            let (wa, wp) = (self.w_all[x as usize], self.w_proj[x as usize]);
            for (ai, &a) in has.iter().enumerate() {
                for &b in &has[ai + 1..] {
                    pair[a * t + b].0 += wa;
                    pair[a * t + b].1 += wp;
                }
            }
        }
        let total: u64 = cl.iter().map(|&x| self.w_all[x as usize]).sum::<u64>() - own;
        let total_proj: u64 = cl.iter().map(|&x| self.w_proj[x as usize]).sum::<u64>() - own_proj;
        Fanout { children: ch, hist, top: order.iter().map(|&i| keys[i]).collect(), pair, total, total_proj, own, own_proj }
    }
}

#[derive(Clone, Debug)]
pub struct ChildStat {
    pub node: u32,
    pub closure: u64,
    pub closure_proj: u64,
    pub exclusive: u64,
    pub exclusive_proj: u64,
}

pub struct Fanout {
    pub children: Vec<ChildStat>,
    /// Weight of closure(v) \ {v} by how many children reach it.
    pub hist: Vec<(u64, u64)>,
    /// The children `pair` is about, and their pairwise overlaps
    /// (upper triangle of a top.len()² matrix).
    pub top: Vec<u32>,
    pub pair: Vec<(u64, u64)>,
    /// closure(v) minus v's own part.
    pub total: u64,
    pub total_proj: u64,
    /// v's own part: v and the auxiliaries folded into it.
    pub own: u64,
    pub own_proj: u64,
}

pub struct Opts {
    pub level: Level,
    pub root: String,
    pub prefixes: Vec<String>,
    pub max_nodes: usize,
    pub min_frac: f64,
    pub max_children: usize,
    pub top_pairs: usize,
}

pub fn run(dir: &Path, o: &Opts) {
    let t0 = std::time::Instant::now();
    let (decls, edges) = load(dir);
    let (cls, n) = classes(&decls, o.level);
    let e = node_edges(&cls, &edges);
    let names = rep_names(&decls, &cls, n);
    let (mut wa, mut wp) = (vec![0u64; n], vec![0u64; n]);
    for (i, d) in decls.iter().enumerate() {
        wa[cls[i] as usize] += 1;
        if is_project(&d.name, &o.prefixes) {
            wp[cls[i] as usize] += 1;
        }
    }
    let (mut dag, comp) = Dag::new(n, &e, wa, wp);
    // Component names: the heaviest-project member node's name.
    let mut cname: Vec<(u64, String)> = vec![(0, String::new()); dag.n];
    {
        let mut nw = vec![(0u64, 0u64); n];
        for (i, d) in decls.iter().enumerate() {
            nw[cls[i] as usize].0 += 1;
            nw[cls[i] as usize].1 += is_project(&d.name, &o.prefixes) as u64;
        }
        for v in 0..n {
            let c = comp[v] as usize;
            let score = nw[v].1 * 1_000_000 + nw[v].0;
            if cname[c].1.is_empty() || score > cname[c].0 {
                cname[c] = (score, names[v].clone());
            }
        }
    }
    // Display grouping: a generated auxiliary is shown as its owner.
    let mut group: Vec<u32> = (0..dag.n as u32).collect();
    {
        let by_name: FxHashMap<&str, u32> = decls.iter().enumerate().map(|(i, d)| (d.name.as_str(), i as u32)).collect();
        for (i, d) in decls.iter().enumerate() {
            if is_generated(&d.name) {
                if let Some(ow) = owner(&d.name, &by_name) {
                    group[comp[cls[i] as usize] as usize] = comp[cls[ow as usize] as usize];
                }
            }
        }
    }
    let mut group_size = vec![0u64; dag.n];
    for c in 0..dag.n {
        group_size[group[c] as usize] += dag.w_all[c];
    }
    let Some(root_decl) = decls.iter().position(|d| d.name == o.root) else {
        eprintln!("root {} not declared", o.root);
        std::process::exit(1)
    };
    let root = comp[cls[root_decl] as usize];
    eprintln!("{} decls, {} nodes, {} components, {} edges ({:.1?})", decls.len(), n, dag.n, e.len(), t0.elapsed());
    {
        let mut sz = vec![0u32; dag.n];
        for &c in &comp {
            sz[c as usize] += 1;
        }
        let mut big: Vec<(u32, u64, u32)> = (0..dag.n as u32).filter(|&c| sz[c as usize] > 1).map(|c| (sz[c as usize], dag.w_all[c as usize], c)).collect();
        big.sort_unstable_by(|a, b| b.cmp(a));
        eprintln!("cycles: {} components with 2+ nodes; largest:", big.len());
        for (s, w, c) in big.iter().take(5) {
            eprintln!("  {} nodes, {} decls: {}", s, w, cname[*c as usize].1);
        }
    }

    // Expand the largest closures first.
    let mut heap = BinaryHeap::new();
    let mut done = std::collections::HashSet::new();
    heap.push((u64::MAX, root));
    let mut root_total = 0u64;
    let mut out_nodes = serde_json::Map::new();
    while let Some((_, v)) = heap.pop() {
        if !done.insert(v) || done.len() > o.max_nodes {
            continue;
        }
        let f = dag.fanout(v, &group, o.top_pairs);
        if v == root {
            root_total = f.total_proj.max(1);
        }
        let mut ch = f.children.clone();
        ch.sort_by_key(|c| std::cmp::Reverse((c.closure_proj, c.closure)));
        let (shown, rest) = ch.split_at(ch.len().min(o.max_children));
        let child_json: Vec<_> = shown
            .iter()
            .map(|c| {
                json!({"id": c.node, "name": cname[c.node as usize].1, "closure": c.closure, "closure_proj": c.closure_proj,
                       "exclusive": c.exclusive, "exclusive_proj": c.exclusive_proj,
                       "own": group_size[c.node as usize]})
            })
            .collect();
        for c in shown {
            if (c.closure_proj as f64) >= o.min_frac * root_total as f64 && c.closure_proj > 1 {
                heap.push((c.closure_proj, c.node));
            }
        }
        let others = json!({"count": rest.len(),
            "exclusive": rest.iter().map(|c| c.exclusive).sum::<u64>(),
            "exclusive_proj": rest.iter().map(|c| c.exclusive_proj).sum::<u64>()});
        let t = f.top.len();
        let mut pairs = Vec::new();
        for a in 0..t {
            for b in a + 1..t {
                let (x, y) = f.pair[a * t + b];
                if x > 0 {
                    pairs.push(json!([f.top[a], f.top[b], x, y]));
                }
            }
        }
        out_nodes.insert(
            v.to_string(),
            json!({"name": cname[v as usize].1, "total": f.total, "total_proj": f.total_proj, "own": f.own, "own_proj": f.own_proj,
                   "n_children": f.children.len(), "children": child_json, "others": others,
                   "hist": f.hist.iter().enumerate().filter(|(_, h)| h.0 > 0).map(|(i, h)| json!([i, h.0, h.1])).collect::<Vec<_>>(),
                   "pairs": pairs}),
        );
    }
    let doc = json!({"level": o.level.str(), "root": root, "root_name": o.root, "prefixes": o.prefixes, "nodes": out_nodes});
    let path = dir.join(format!("fanout_{}.json", o.level.str()));
    let mut w = std::io::BufWriter::new(std::fs::File::create(&path).unwrap());
    serde_json::to_writer(&mut w, &doc).unwrap();
    w.flush().unwrap();
    eprintln!("expanded {} nodes -> {} ({:.1?})", out_nodes_len(&doc), path.display(), t0.elapsed());
}

fn out_nodes_len(doc: &serde_json::Value) -> usize {
    doc["nodes"].as_object().map(|m| m.len()).unwrap_or(0)
}

/// Balance of a node: its project closure (without its own part) minus the
/// largest child group's project closure.
#[derive(Clone, Debug, PartialEq)]
pub struct Balance {
    pub node: u32,
    pub total: u64,
    pub biggest: u64,
    pub biggest_group: u32,
    pub children: u32,
}

/// Exhaustive balances over an acyclic graph whose edges all go from a
/// higher index to a lower one (a lean4export's declaration order).
/// `group` is the display grouping, as for `Dag::fanout`; a balance is
/// computed for every node with `want[v]`, which must be its own group.
/// Every project node gets a bit; a node's set is the OR of its
/// successors' sets, computed dependencies first.
pub fn balances(n: usize, edges: &[(u32, u32)], is_proj: &[bool], group: &[u32], want: &[bool]) -> Vec<Balance> {
    for &(s, d) in edges {
        assert!(d < s, "edge {} -> {} is not dependency-ordered", s, d);
    }
    let succ = Csr::from_edges(n, edges);
    let mut bit = vec![u32::MAX; n];
    let mut nb = 0u32;
    for v in 0..n {
        if is_proj[v] {
            bit[v] = nb;
            nb += 1;
        }
    }
    let words = (nb as usize).div_ceil(64).max(1);
    // Sets only for nodes that reach a project node.
    const NO: u32 = u32::MAX;
    let mut slot = vec![NO; n];
    let mut arena: Vec<u64> = Vec::new();
    for v in 0..n {
        let has = is_proj[v] || succ.neighbours(v as u32).iter().any(|&y| slot[y as usize] != NO);
        if !has {
            continue;
        }
        let base = arena.len();
        arena.resize(base + words, 0);
        for &y in succ.neighbours(v as u32) {
            let s = slot[y as usize];
            if s != NO {
                let yb = s as usize * words;
                for w in 0..words {
                    arena[base + w] |= arena[yb + w];
                }
            }
        }
        if is_proj[v] {
            let b = bit[v] as usize;
            arena[base + b / 64] |= 1 << (b % 64);
        }
        slot[v] = (base / words) as u32;
    }

    let mut out = Vec::new();
    let mut own: Vec<u32> = Vec::new();
    let mut in_own = vec![false; n];
    let mut acc = vec![0u64; words];
    let mut total = vec![0u64; words];
    for v in 0..n as u32 {
        if !want[v as usize] {
            continue;
        }
        // Own part: v and its group members reachable through the group.
        own.clear();
        own.push(v);
        in_own[v as usize] = true;
        let mut i = 0;
        while i < own.len() {
            let x = own[i];
            i += 1;
            for &y in succ.neighbours(x) {
                if group[y as usize] == group[v as usize] && !in_own[y as usize] {
                    in_own[y as usize] = true;
                    own.push(y);
                }
            }
        }
        // Child groups and their seeds.
        let mut seeds: Vec<(u32, u32)> = Vec::new();
        for &x in &own {
            for &y in succ.neighbours(x) {
                if !in_own[y as usize] {
                    seeds.push((group[y as usize], y));
                }
            }
        }
        seeds.sort_unstable();
        seeds.dedup();
        // Bits of the own part, to clear from every set.
        let own_bits: Vec<usize> = own.iter().filter(|&&x| is_proj[x as usize]).map(|&x| bit[x as usize] as usize).collect();
        let count = |set: &mut [u64]| -> u64 {
            for &b in &own_bits {
                set[b / 64] &= !(1 << (b % 64));
            }
            set.iter().map(|w| w.count_ones() as u64).sum()
        };
        total.iter_mut().for_each(|w| *w = 0);
        let (mut biggest, mut biggest_group, mut ngroups) = (0u64, u32::MAX, 0u32);
        let mut j = 0;
        while j < seeds.len() {
            let g = seeds[j].0;
            acc.iter_mut().for_each(|w| *w = 0);
            while j < seeds.len() && seeds[j].0 == g {
                let s = slot[seeds[j].1 as usize];
                if s != NO {
                    let yb = s as usize * words;
                    for w in 0..words {
                        acc[w] |= arena[yb + w];
                    }
                }
                j += 1;
            }
            ngroups += 1;
            for w in 0..words {
                total[w] |= acc[w];
            }
            let c = count(&mut acc);
            if c > biggest || biggest_group == u32::MAX {
                biggest = c;
                biggest_group = g;
            }
        }
        let t = count(&mut total);
        for &x in &own {
            in_own[x as usize] = false;
        }
        out.push(Balance { node: v, total: t, biggest, biggest_group, children: ngroups });
    }
    out
}

pub fn run_balance(dir: &Path, prefixes: &[String], top: usize) {
    let t0 = std::time::Instant::now();
    let (decls, edges) = load(dir);
    let n = decls.len();
    let is_proj: Vec<bool> = decls.iter().map(|d| is_project(&d.name, prefixes)).collect();
    let by_name: FxHashMap<&str, u32> = decls.iter().enumerate().map(|(i, d)| (d.name.as_str(), i as u32)).collect();
    let group: Vec<u32> = decls
        .iter()
        .enumerate()
        .map(|(i, d)| if is_generated(&d.name) { owner(&d.name, &by_name).unwrap_or(i as u32) } else { i as u32 })
        .collect();
    let want: Vec<bool> = (0..n).map(|i| is_proj[i] && group[i] == i as u32).collect();
    let mut e = edges.clone();
    e.sort_unstable();
    e.dedup();
    let mut b = balances(n, &e, &is_proj, &group, &want);
    eprintln!("{} project nodes ranked ({:.1?})", b.len(), t0.elapsed());
    b.sort_by_key(|x| std::cmp::Reverse((x.total - x.biggest, x.total)));
    let path = dir.join("balance.tsv");
    let mut w = std::io::BufWriter::new(std::fs::File::create(&path).unwrap());
    writeln!(w, "balance\tclosure\tbiggest\tchildren\tnode\tbiggest_child").unwrap();
    for x in &b {
        let bg = if x.biggest_group == u32::MAX { "-" } else { decls[x.biggest_group as usize].name.as_str() };
        writeln!(w, "{}\t{}\t{}\t{}\t{}\t{}", x.total - x.biggest, x.total, x.biggest, x.children, decls[x.node as usize].name, bg).unwrap();
    }
    w.flush().unwrap();
    println!("{:>7} {:>7} {:>7} {:>5}  node  <- biggest child", "balance", "closure", "biggest", "kids");
    for x in b.iter().take(top) {
        let bg = if x.biggest_group == u32::MAX { "-" } else { decls[x.biggest_group as usize].name.as_str() };
        println!("{:>7} {:>7} {:>7} {:>5}  {}  <- {}", x.total - x.biggest, x.total, x.biggest, x.children, decls[x.node as usize].name, bg);
    }
    eprintln!("wrote {}", path.display());
}

// ------------------------------------------------------------ partition

/// One node of a flow partition.
#[derive(Clone, Debug)]
pub enum PartKind {
    /// A declaration group, or a collapsed chain of them (first to last).
    Branch(Vec<u32>),
}

#[derive(Clone, Debug)]
pub struct PartNode {
    pub kind: PartKind,
    /// Column: the longest path from the focus among visible nodes.
    pub col: usize,
    /// (all, project): its own part plus its shares of its visible children.
    pub value: (f64, f64),
    /// Visible nodes using it directly.
    pub users: usize,
}

#[derive(Clone, Debug)]
pub struct Partition {
    pub nodes: Vec<PartNode>,
    /// (from, to, all, project)
    pub bands: Vec<(usize, usize, f64, f64)>,
}

pub struct PartParams {
    /// A child is shown if its size is at least this share of its parent's...
    pub theta: f64,
    /// A node with one visible child, used by nothing else visible, merges
    /// with it if the child has at least this share of its size.
    pub collapse: f64,
    pub max_cols: usize,
    /// ... and at least this share of the focus's size.
    pub min_abs: f64,
    pub max_nodes: usize,
    pub proj: bool,
}

impl Dag {
    /// Flow diagram of closure(root), as a fresh traversal from it.
    ///
    /// Phase 1 picks visible groups (largest first, by `size`, children
    /// against their parent and the focus) and merges single-child chains;
    /// visible nodes are linked when one reaches the other without passing
    /// through a third, and sit at the longest path from the focus.
    ///
    /// Phase 2: a hidden declaration belongs equally to the nearest visible
    /// nodes above it; V(v) = own(v) + sum of V(c)/users(c) over its visible
    /// children, and the band v -> c carries V(c)/users(c). Inflows equal
    /// values and the focus holds the whole closure.
    pub fn partition(&mut self, root: u32, group: &[u32], size: &dyn Fn(u32) -> f64, p: &PartParams) -> Partition {
        let cl = self.closure(root);
        let m = cl.len();
        let mut members: FxHashMap<u32, Vec<usize>> = FxHashMap::default();
        for x in 0..m {
            members.entry(group[cl[x] as usize]).or_default().push(x);
        }
        let rootg = group[root as usize];
        let s0 = size(rootg).max(1.0);
        let children = |g: u32| -> Vec<u32> {
            let mut out: Vec<u32> = Vec::new();
            for &x in &members[&g] {
                for &y in self.succ.neighbours(cl[x]) {
                    let h = group[y as usize];
                    if h != g && !out.contains(&h) {
                        out.push(h);
                    }
                }
            }
            out
        };

        // Phase 1: visible groups, largest first.
        let mut chain: Vec<Vec<u32>> = vec![vec![rootg]];
        let mut vid: FxHashMap<u32, usize> = FxHashMap::from_iter([(rootg, 0)]);
        let mut heap: std::collections::BinaryHeap<(u64, u32)> = std::collections::BinaryHeap::new();
        let offer = |heap: &mut std::collections::BinaryHeap<(u64, u32)>, g: u32| {
            let sg = size(g);
            for c in children(g) {
                let sc = size(c);
                if sc > 0.0 && sc >= p.theta * sg && sc >= p.min_abs * s0 {
                    heap.push(((sc * 1000.0) as u64, c));
                }
            }
        };
        offer(&mut heap, rootg);
        while chain.len() < p.max_nodes {
            let Some((_, g)) = heap.pop() else { break };
            if vid.contains_key(&g) {
                continue;
            }
            vid.insert(g, chain.len());
            chain.push(vec![g]);
            offer(&mut heap, g);
        }

        let wv = |x: usize| (self.w_all[cl[x] as usize] as f64, self.w_proj[cl[x] as usize] as f64);
        loop {
            // Visible parents and own parts, in one pass in dependency order.
            let nv = chain.len();
            let words = nv.div_ceil(64);
            let mut lab = vec![0u64; m * words];
            let mut parents: Vec<Vec<usize>> = vec![Vec::new(); nv];
            let mut own = vec![(0.0f64, 0.0f64); nv];
            for x in 0..m {
                let l = &lab[x * words..(x + 1) * words];
                let bits: Vec<usize> = (0..nv).filter(|&b| (l[b / 64] >> (b % 64)) & 1 == 1).collect();
                let w = wv(x);
                if let Some(&i) = vid.get(&group[cl[x] as usize]) {
                    for b in bits {
                        if b != i && !parents[i].contains(&b) {
                            parents[i].push(b);
                        }
                    }
                    own[i].0 += w.0;
                    own[i].1 += w.1;
                    for v in &mut lab[x * words..(x + 1) * words] {
                        *v = 0;
                    }
                    lab[x * words + i / 64] |= 1 << (i % 64);
                } else if !bits.is_empty() {
                    let f = 1.0 / bits.len() as f64;
                    for b in bits {
                        own[b].0 += w.0 * f;
                        own[b].1 += w.1 * f;
                    }
                }
                for &y in self.succ.neighbours(cl[x]) {
                    let q = self.pos[y as usize] as usize;
                    for wi in 0..words {
                        let v = lab[x * words + wi];
                        lab[q * words + wi] |= v;
                    }
                }
            }
            let mut kids: Vec<Vec<usize>> = vec![Vec::new(); nv];
            for (c, ps) in parents.iter().enumerate() {
                for &u in ps {
                    kids[u].push(c);
                }
            }
            // Collapse single-child steps (disjoint merges, all in one round).
            let szs: Vec<f64> = chain.iter().map(|ch| size(*ch.last().unwrap())).collect();
            let mut touched = vec![false; nv];
            let mut merged = false;
            for v in 0..nv {
                if kids[v].len() != 1 {
                    continue;
                }
                let c = kids[v][0];
                if touched[v] || touched[c] || parents[c].len() != 1 || szs[c] < p.collapse * szs[v] {
                    continue;
                }
                touched[v] = true;
                touched[c] = true;
                let moved = std::mem::take(&mut chain[c]);
                chain[v].extend(moved);
                merged = true;
            }
            if merged {
                chain.retain(|ch| !ch.is_empty());
                vid.clear();
                for (i, ch) in chain.iter().enumerate() {
                    for &g in ch {
                        vid.insert(g, i);
                    }
                }
                continue;
            }
            // Levels: longest path, in topological order (Kahn).
            let mut indeg: Vec<usize> = parents.iter().map(|ps| ps.len()).collect();
            let mut order: Vec<usize> = (0..nv).filter(|&i| indeg[i] == 0).collect();
            let mut level = vec![0usize; nv];
            let mut k = 0;
            while k < order.len() {
                let u = order[k];
                k += 1;
                for &c in &kids[u] {
                    level[c] = level[c].max(level[u] + 1);
                    indeg[c] -= 1;
                    if indeg[c] == 0 {
                        order.push(c);
                    }
                }
            }
            // (a cycle between groups would leave nodes out; keep them at
            // their parents' level + 1 as far as known)
            for i in 0..nv {
                if !order.contains(&i) {
                    order.push(i);
                }
            }
            let too_deep: Vec<usize> = (1..nv).filter(|&i| level[i] >= p.max_cols).collect();
            if !too_deep.is_empty() {
                let keep: Vec<Vec<u32>> = (0..nv).filter(|i| !too_deep.contains(i)).map(|i| chain[i].clone()).collect();
                chain = keep;
                vid.clear();
                for (i, ch) in chain.iter().enumerate() {
                    for &g in ch {
                        vid.insert(g, i);
                    }
                }
                continue;
            }
            // Phase 2: values bottom-up.
            let mut val = own.clone();
            for &v in order.iter().rev() {
                for &c in &kids[v] {
                    let n = parents[c].len() as f64;
                    val[v].0 += val[c].0 / n;
                    val[v].1 += val[c].1 / n;
                }
            }
            let mut out = Partition { nodes: Vec::new(), bands: Vec::new() };
            for i in 0..nv {
                out.nodes.push(PartNode { kind: PartKind::Branch(chain[i].clone()), col: level[i], value: val[i], users: parents[i].len() });
            }
            for &v in &order {
                for &c in &kids[v] {
                    let n = parents[c].len() as f64;
                    out.bands.push((v, c, val[c].0 / n, val[c].1 / n));
                }
            }
            return out;
        }
    }
}
