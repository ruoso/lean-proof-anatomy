//! The flow partition: what a focus depends on, as a few visible nodes and
//! the bands between them.
//!
//! 1. **Visible nodes.** From the focus, a child is shown if its closure
//!    size is at least `theta` of its parent's (and `min_abs` of the
//!    focus's), largest first, up to `max_nodes`. Candidates are direct
//!    dependencies, but a shortcut edge can't change the choice: closure
//!    sizes never shrink towards the focus and ties go to the higher id
//!    (the ancestor), so a node offered early through a shortcut is still
//!    picked only after the nodes on its longer path, which pass the
//!    thresholds whenever it does.
//! 2. **Hidden nodes** go to their **lowest visible ancestors**: the visible
//!    nodes that reach them and have no visible node below them that also
//!    reaches them. A hidden node with several such ancestors is split
//!    equally among them. This depends only on what reaches what, not on
//!    which edges a proof happens to have: a proof that mentions a lemma
//!    and also that lemma's dependency gets nothing extra.
//! 3. **Visible edges** are the transitive reduction of reachability among
//!    visible nodes.
//! 4. A visible node with one visible child, used by nothing else visible,
//!    merges with it if the child is at least `collapse` of its size; nodes
//!    deeper than `max_cols` columns are dropped. Both redo step 2.
//! 5. **Values**, bottom-up: a node's hidden part plus an equal share of
//!    each visible child's value per visible user. A band carries that
//!    share.
//!
//! Step 2 reads the visible nodes' closures from the closure index, region
//! by region; nothing walks the graph.

use crate::closure::Index;
use crate::dom::Csr;
use crate::fanout::{PartKind, PartNode, PartParams, Partition};
use rustc_hash::FxHashMap;

/// Hidden parts and visible parents of the visible units (chains of nodes).
fn attribute(ix: &Index, proj: &[u64], root: u32, units: &[Vec<u32>]) -> (Vec<(f64, f64)>, Vec<Vec<usize>>) {
    let nv = units.len();
    let uw = nv.div_ceil(64).max(1);
    // Units below each unit: U reaches a member of W.
    let mut desc = vec![0u64; nv * uw];
    for (u, us) in units.iter().enumerate() {
        for (w, ws) in units.iter().enumerate() {
            if u != w && us.iter().any(|&a| ws.iter().any(|&m| ix.contains(a, m))) {
                desc[u * uw + w / 64] |= 1 << (w % 64);
            }
        }
    }
    let has = |m: &[u64], i: usize| (m[i / 64] >> (i % 64)) & 1 == 1;
    // Lowest units of a set S: those with no unit of S below them.
    let mut memo: FxHashMap<Vec<u64>, Vec<u32>> = FxHashMap::default();
    let mut own = vec![(0f64, 0f64); nv];
    let w = ix.w();
    let mut rows = vec![0u64; nv * w];
    let mut tmp = vec![0u64; w];
    let mut vis = vec![0u64; w];
    let mut sets = vec![0u64; 64 * uw];
    for r in ix.regions_of(root).collect::<Vec<_>>() {
        let lo = (r * ix.bb) as u32;
        let hi = lo + ix.bb as u32;
        // Each unit's closure in this region, and the visible nodes in it.
        let mut present = Vec::new();
        vis.fill(0);
        for (u, us) in units.iter().enumerate() {
            let dst = &mut rows[u * w..(u + 1) * w];
            dst.fill(0);
            let mut any = false;
            for &a in us {
                if let Some(row) = ix.row(a, r) {
                    row.decode(&mut tmp);
                    for (d, t) in dst.iter_mut().zip(&tmp) {
                        *d |= *t;
                    }
                    any = true;
                }
                if (lo..hi).contains(&a) {
                    let o = (a - lo) as usize;
                    vis[o / 64] |= 1 << (o % 64);
                }
            }
            if any {
                present.push(u);
            }
        }
        for j in 0..ix.w_of(r) {
            let mut union = 0u64;
            for &u in &present {
                union |= rows[u * w + j];
            }
            let hidden = union & !vis[j];
            if hidden == 0 {
                continue;
            }
            // The set of units reaching each hidden bit.
            let mut b = hidden;
            while b != 0 {
                let t = b.trailing_zeros() as usize;
                b &= b - 1;
                sets[t * uw..(t + 1) * uw].fill(0);
            }
            for &u in &present {
                let mut x = rows[u * w + j] & hidden;
                while x != 0 {
                    let t = x.trailing_zeros() as usize;
                    x &= x - 1;
                    sets[t * uw + u / 64] |= 1 << (u % 64);
                }
            }
            let pw = proj.get((lo as usize) / 64 + j).copied().unwrap_or(0);
            let mut b = hidden;
            while b != 0 {
                let t = b.trailing_zeros() as usize;
                b &= b - 1;
                let s = &sets[t * uw..(t + 1) * uw];
                let low = memo.entry(s.to_vec()).or_insert_with(|| {
                    let mut out = Vec::new();
                    for (i, &word) in s.iter().enumerate() {
                        let mut y = word;
                        while y != 0 {
                            let u = i * 64 + y.trailing_zeros() as usize;
                            y &= y - 1;
                            if (0..uw).all(|k| desc[u * uw + k] & s[k] == 0) {
                                out.push(u as u32);
                            }
                        }
                    }
                    out
                });
                let k = low.len() as f64;
                let p = ((pw >> t) & 1) as f64;
                for &u in low.iter() {
                    own[u as usize].0 += 1.0 / k;
                    own[u as usize].1 += p / k;
                }
            }
        }
    }
    // The visible units themselves count in their own part.
    for (u, us) in units.iter().enumerate() {
        for &a in us {
            own[u].0 += 1.0;
            own[u].1 += ((proj[a as usize / 64] >> (a % 64)) & 1) as f64;
        }
    }
    // Visible parents: the transitive reduction.
    let mut parents = vec![Vec::new(); nv];
    for u in 0..nv {
        let du = &desc[u * uw..(u + 1) * uw];
        for c in 0..nv {
            if has(du, c) && !(0..nv).any(|z| z != c && has(du, z) && has(&desc[z * uw..(z + 1) * uw], c)) {
                parents[c].push(u);
            }
        }
    }
    (own, parents)
}

/// The flow partition of `root`'s closure. `size(v)` is the size used to
/// pick visible nodes (the viewer passes project closure sizes). Node ids
/// throughout; `succ` must be the graph the index was built from, and
/// `size` must not shrink towards the root (closure sizes don't). The
/// result depends only on what reaches what.
pub fn partition(ix: &Index, succ: &Csr, proj: &[u64], root: u32, size: &dyn Fn(u32) -> f64, p: &PartParams) -> Partition {
    let s0 = size(root).max(1.0);
    // Phase 1: visible nodes, largest first.
    let mut chain: Vec<Vec<u32>> = vec![vec![root]];
    let mut vid: FxHashMap<u32, usize> = FxHashMap::from_iter([(root, 0)]);
    let mut heap: std::collections::BinaryHeap<(u64, u32)> = std::collections::BinaryHeap::new();
    let offer = |heap: &mut std::collections::BinaryHeap<(u64, u32)>, g: u32| {
        let sg = size(g);
        for &c in succ.neighbours(g) {
            let sc = size(c);
            if sc > 0.0 && sc >= p.theta * sg && sc >= p.min_abs * s0 {
                heap.push(((sc * 1000.0) as u64, c));
            }
        }
    };
    offer(&mut heap, root);
    while chain.len() < p.max_nodes {
        let Some((_, g)) = heap.pop() else { break };
        if vid.contains_key(&g) {
            continue;
        }
        vid.insert(g, chain.len());
        chain.push(vec![g]);
        offer(&mut heap, g);
    }

    loop {
        let nv = chain.len();
        let (own, parents) = attribute(ix, proj, root, &chain);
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
        assert_eq!(order.len(), nv, "reachability among visible nodes is acyclic");
        let too_deep: Vec<usize> = (1..nv).filter(|&i| level[i] >= p.max_cols).collect();
        if !too_deep.is_empty() {
            chain = (0..nv).filter(|i| !too_deep.contains(i)).map(|i| chain[i].clone()).collect();
            continue;
        }
        // Values bottom-up.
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
