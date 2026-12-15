//! Dominator tree by the semi-NCA algorithm (Georgiadis 2005), a variant of
//! Lengauer–Tarjan that is near-linear in practice and simple to make fully
//! iterative. The graph has ~1.5M nodes and dependency chains can be very deep,
//! so nothing here recurses.

pub const NONE: u32 = u32::MAX;

/// Compressed sparse row adjacency: the neighbours of `v` are
/// `targets[offsets[v]..offsets[v + 1]]`.
pub struct Csr {
    pub offsets: Vec<u64>,
    pub targets: Vec<u32>,
}

impl Csr {
    /// Build from an edge list over nodes `0..n`. Consumes the edges to keep
    /// peak memory at one copy of the target array plus the offsets.
    pub fn from_edges(n: usize, edges: &[(u32, u32)]) -> Csr {
        let mut offsets = vec![0u64; n + 1];
        for &(s, _) in edges {
            offsets[s as usize + 1] += 1;
        }
        for i in 0..n {
            offsets[i + 1] += offsets[i];
        }
        let mut fill = offsets.clone();
        let mut targets = vec![0u32; edges.len()];
        for &(s, t) in edges {
            let slot = &mut fill[s as usize];
            targets[*slot as usize] = t;
            *slot += 1;
        }
        Csr { offsets, targets }
    }

    pub fn reversed(&self, n: usize) -> Csr {
        let mut offsets = vec![0u64; n + 1];
        for &t in &self.targets {
            offsets[t as usize + 1] += 1;
        }
        for i in 0..n {
            offsets[i + 1] += offsets[i];
        }
        let mut fill = offsets.clone();
        let mut targets = vec![0u32; self.targets.len()];
        for v in 0..n {
            for &t in self.neighbours(v as u32) {
                let slot = &mut fill[t as usize];
                targets[*slot as usize] = v as u32;
                *slot += 1;
            }
        }
        Csr { offsets, targets }
    }

    #[inline]
    pub fn neighbours(&self, v: u32) -> &[u32] {
        let a = self.offsets[v as usize] as usize;
        let b = self.offsets[v as usize + 1] as usize;
        &self.targets[a..b]
    }
}

/// Result of a dominator computation from a single root.
pub struct DomTree {
    /// Immediate dominator of each node; `NONE` for the root and for nodes
    /// not reachable from the root.
    pub idom: Vec<u32>,
    /// Number of nodes in each node's dominator subtree, itself included
    /// (0 for unreachable nodes). For node `v` this is the number of
    /// declarations that every dependency path from the root must reach
    /// through `v`.
    pub subtree: Vec<u32>,
    /// Depth in the dominator tree (root = 0; `NONE` if unreachable).
    pub depth: Vec<u32>,
    /// Number of nodes reachable from the root.
    pub reached: usize,
}

pub fn dominators(n: usize, succ: &Csr, pred: &Csr, root: u32) -> DomTree {
    // 1. Iterative DFS for a preorder numbering and the DFS-tree parents.
    let mut pre = vec![NONE; n]; // node -> preorder number
    let mut order: Vec<u32> = Vec::new(); // preorder number -> node
    let mut parent: Vec<u32> = Vec::new(); // preorder number -> parent preorder number
    {
        // Stack of (node, next neighbour index).
        let mut stack: Vec<(u32, usize)> = vec![(root, 0)];
        pre[root as usize] = 0;
        order.push(root);
        parent.push(NONE);
        while let Some(&mut (v, ref mut i)) = stack.last_mut() {
            let ns = succ.neighbours(v);
            if *i < ns.len() {
                let w = ns[*i];
                *i += 1;
                if pre[w as usize] == NONE {
                    pre[w as usize] = order.len() as u32;
                    parent.push(pre[v as usize]);
                    order.push(w);
                    stack.push((w, 0));
                }
            } else {
                stack.pop();
            }
        }
    }
    let m = order.len();

    // 2. Semidominators, in preorder numbers, with path-compressed eval.
    let mut semi: Vec<u32> = (0..m as u32).collect();
    let mut label: Vec<u32> = (0..m as u32).collect();
    let mut ancestor: Vec<u32> = vec![NONE; m];
    let mut idom: Vec<u32> = parent.clone();
    let mut path: Vec<u32> = Vec::new();

    for w in (1..m).rev() {
        let mut s = semi[w];
        for &pv in pred.neighbours(order[w]) {
            let v = pre[pv as usize];
            if v == NONE {
                continue; // predecessor not reachable from the root
            }
            let u = eval(v, &mut ancestor, &mut label, &semi, &mut path);
            if semi[u as usize] < s {
                s = semi[u as usize];
            }
        }
        semi[w] = s;
        ancestor[w] = parent[w]; // link(parent[w], w)
    }

    // 3. Nearest common ancestor step: idom is the nearest ancestor of the
    //    DFS parent whose preorder number is at most the semidominator.
    for w in 1..m {
        let mut d = idom[w];
        while d > semi[w] {
            d = idom[d as usize];
        }
        idom[w] = d;
    }

    // 4. Subtree sizes (children have larger preorder numbers than their
    //    idom, so one reverse sweep suffices) and depths (one forward sweep).
    let mut sub_pre = vec![1u32; m];
    for w in (1..m).rev() {
        let d = idom[w] as usize;
        sub_pre[d] += sub_pre[w];
    }
    let mut depth_pre = vec![0u32; m];
    for w in 1..m {
        depth_pre[w] = depth_pre[idom[w] as usize] + 1;
    }

    // 5. Back to node numbering.
    let mut out_idom = vec![NONE; n];
    let mut subtree = vec![0u32; n];
    let mut depth = vec![NONE; n];
    for w in 0..m {
        let v = order[w] as usize;
        out_idom[v] = if w == 0 { NONE } else { order[idom[w] as usize] };
        subtree[v] = sub_pre[w];
        depth[v] = depth_pre[w];
    }
    DomTree { idom: out_idom, subtree, depth, reached: m }
}

/// Lengauer–Tarjan EVAL with path compression, iterative. Returns the vertex
/// with minimum semidominator on the forest path from `v` up to (excluding)
/// its forest root; `v` itself if it has not been linked yet.
fn eval(v: u32, ancestor: &mut [u32], label: &mut [u32], semi: &[u32], path: &mut Vec<u32>) -> u32 {
    if ancestor[v as usize] == NONE {
        return v;
    }
    path.clear();
    let mut x = v;
    while ancestor[ancestor[x as usize] as usize] != NONE {
        path.push(x);
        x = ancestor[x as usize];
    }
    // Process from the node nearest the forest root down to v.
    for &x in path.iter().rev() {
        let a = ancestor[x as usize] as usize;
        if semi[label[a] as usize] < semi[label[x as usize] as usize] {
            label[x as usize] = label[a];
        }
        ancestor[x as usize] = ancestor[a];
    }
    label[v as usize]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(n: usize, edges: &[(u32, u32)], root: u32) -> DomTree {
        let succ = Csr::from_edges(n, edges);
        let pred = succ.reversed(n);
        dominators(n, &succ, &pred, root)
    }

    /// Brute force: d dominates v iff v is unreachable from root once d is removed.
    fn brute_idom(n: usize, edges: &[(u32, u32)], root: u32) -> Vec<u32> {
        let reach = |skip: u32| {
            let mut seen = vec![false; n];
            if root == skip {
                return seen;
            }
            let mut st = vec![root];
            seen[root as usize] = true;
            while let Some(v) = st.pop() {
                for &(s, t) in edges {
                    if s == v && t != skip && !seen[t as usize] {
                        seen[t as usize] = true;
                        st.push(t);
                    }
                }
            }
            seen
        };
        let all = reach(NONE);
        // doms[v] = set of strict dominators of v
        let mut doms: Vec<Vec<u32>> = vec![Vec::new(); n];
        for d in 0..n as u32 {
            if !all[d as usize] {
                continue;
            }
            let r = reach(d);
            for v in 0..n {
                if all[v] && v as u32 != d && !r[v] {
                    doms[v].push(d);
                }
            }
        }
        // The idom is the strict dominator dominated by all the others,
        // i.e. the one with the most strict dominators itself.
        (0..n)
            .map(|v| {
                if !all[v] || v as u32 == root {
                    NONE
                } else {
                    *doms[v].iter().max_by_key(|&&d| doms[d as usize].len()).unwrap()
                }
            })
            .collect()
    }

    #[test]
    fn lengauer_tarjan_paper_example() {
        // The 13-node example from Lengauer & Tarjan (1979), R=0, A=1, ... L=12.
        let (r, a, b, c, d, e, f, g, h, i, j, k, l) = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12);
        let edges = [
            (r, a), (r, b), (r, c), (a, d), (b, a), (b, d), (b, e), (c, f), (c, g),
            (d, l), (e, h), (f, i), (g, i), (g, j), (h, e), (h, k), (i, k), (j, i),
            (k, i), (k, r), (l, h),
        ];
        let t = run(13, &edges, r);
        let expect = [NONE, r, r, r, r, r, c, c, r, r, g, r, d];
        assert_eq!(t.idom, expect);
        assert_eq!(t.subtree[r as usize], 13);
        assert_eq!(t.subtree[c as usize], 4); // c, f, g, j
        assert_eq!(t.subtree[d as usize], 2); // d, l
    }

    #[test]
    fn chain_and_unreachable() {
        // 0 -> 1 -> 2 -> 3, plus 4 unreachable pointing into 2.
        let t = run(5, &[(0, 1), (1, 2), (2, 3), (4, 2)], 0);
        assert_eq!(t.idom, vec![NONE, 0, 1, 2, NONE]);
        assert_eq!(t.subtree, vec![4, 3, 2, 1, 0]);
        assert_eq!(t.depth, vec![0, 1, 2, 3, NONE]);
        assert_eq!(t.reached, 4);
    }

    #[test]
    fn matches_brute_force_on_random_graphs() {
        // Small deterministic LCG so the test needs no dependencies.
        let mut seed: u64 = 0x2545F4914F6CDD1D;
        let mut rnd = |m: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % m
        };
        for _ in 0..300 {
            let n = 2 + rnd(14) as usize;
            let ne = rnd(3 * n as u64 + 1) as usize;
            let edges: Vec<(u32, u32)> =
                (0..ne).map(|_| (rnd(n as u64) as u32, rnd(n as u64) as u32)).collect();
            let t = run(n, &edges, 0);
            assert_eq!(t.idom, brute_idom(n, &edges, 0), "edges {:?}", edges);
        }
    }
}
