//! Everything the viewer shows, loaded from an `lcas scan` output directory.
//! Declarations are indexed by their row in `decls.tsv` (export order, so
//! every edge goes from a higher index to a lower one).

use lcas::dom::{Csr, NONE};
use lcas::fanout::{balances, Balance, Dag, Fanout, PartKind, PartParams, Partition};
use lcas::graph::{analyse, load, node_edges, owner, DeclRow, Level};
use lcas::report::{is_generated, is_project};
use rustc_hash::FxHashMap;
use std::path::Path;
use std::sync::mpsc::{channel, Receiver, Sender};

pub struct Model {
    pub decls: Vec<DeclRow>,
    pub is_proj: Vec<bool>,
    /// Display owner of each declaration (itself unless a generated
    /// auxiliary of a declared owner).
    pub group: Vec<u32>,
    /// Number of declarations shown as each owner.
    pub group_size: Vec<u32>,
    /// Direct dependents, as owners, deduplicated.
    pub pred: Csr,
    pub root: u32,
    /// Dominator tree (name level).
    pub idom: Vec<u32>,
    pub dom_children: Vec<Vec<u32>>,
    pub dominated: Vec<u64>,
    pub dominated_proj: Vec<u64>,
    /// Balance of every hand-written project declaration, by index.
    pub balance: FxHashMap<u32, Balance>,
    /// Ranking: indices into `balance`, best first.
    pub ranking: Vec<u32>,
    /// Hand-written theorems with the same canonical statement.
    pub same_stmt: FxHashMap<u32, Vec<u32>>,
}

/// A partition request: focus and (theta, collapse) in tenths of a percent,
/// columns, project-only, max nodes.
pub type PartKey = (u32, u32, u32, usize, bool, usize);

enum Req {
    Fanout(u32),
    Part(PartKey),
}

enum Res {
    Fanout(u32, Fanout),
    Part(PartKey, Partition),
}

pub struct FanoutWorker {
    tx: Sender<Req>,
    rx: Receiver<Res>,
    pub cache: FxHashMap<u32, Fanout>,
    pending: rustc_hash::FxHashSet<u32>,
    parts: FxHashMap<PartKey, Partition>,
    parts_pending: rustc_hash::FxHashSet<PartKey>,
}

impl FanoutWorker {
    fn drain(&mut self) {
        while let Ok(r) = self.rx.try_recv() {
            match r {
                Res::Fanout(k, f) => {
                    self.pending.remove(&k);
                    self.cache.insert(k, f);
                }
                Res::Part(k, p) => {
                    self.parts_pending.remove(&k);
                    self.parts.insert(k, p);
                }
            }
        }
    }

    /// Results for `v`, requesting them if needed.
    pub fn get(&mut self, v: u32) -> Option<&Fanout> {
        self.drain();
        if !self.cache.contains_key(&v) && self.pending.insert(v) {
            self.tx.send(Req::Fanout(v)).ok();
        }
        self.cache.get(&v)
    }

    /// The flow partition for `k` (node ids are declaration indices).
    pub fn part(&mut self, k: PartKey) -> Option<&Partition> {
        self.drain();
        if !self.parts.contains_key(&k) && self.parts_pending.insert(k) {
            self.tx.send(Req::Part(k)).ok();
        }
        self.parts.get(&k)
    }

    /// Any partition already computed for this focus (shown while a new
    /// setting computes).
    pub fn any_part(&self, v: u32) -> Option<&Partition> {
        self.parts.iter().find(|(k, _)| k.0 == v).map(|(_, p)| p)
    }
}

fn say(t0: std::time::Instant, what: &str) {
    eprintln!("[{:6.1}s] {}", t0.elapsed().as_secs_f64(), what);
}

pub fn load_model(dir: &Path, prefixes: &[String], root_name: &str, repaint: impl Fn() + Send + 'static) -> (Model, FanoutWorker) {
    let t0 = std::time::Instant::now();
    let (decls, edges) = load(dir);
    let n = decls.len();
    say(t0, &format!("{} declarations, {} edges", n, edges.len()));
    let is_proj: Vec<bool> = decls.iter().map(|d| is_project(&d.name, prefixes)).collect();
    let by_name: FxHashMap<String, u32> = decls.iter().enumerate().map(|(i, d)| (d.name.clone(), i as u32)).collect();
    let group: Vec<u32> = {
        let by: FxHashMap<&str, u32> = decls.iter().enumerate().map(|(i, d)| (d.name.as_str(), i as u32)).collect();
        decls
            .iter()
            .enumerate()
            .map(|(i, d)| if is_generated(&d.name) { owner(&d.name, &by).unwrap_or(i as u32) } else { i as u32 })
            .collect()
    };
    let mut group_size = vec![0u32; n];
    for &g in &group {
        group_size[g as usize] += 1;
    }
    let root = *by_name.get(root_name).unwrap_or_else(|| panic!("root {} not declared", root_name));

    let ident: Vec<u32> = (0..n as u32).collect();
    let e = node_edges(&ident, &edges);
    drop(edges);
    // Dependents, as owners.
    let pred = {
        let mut r: Vec<(u32, u32)> = e.iter().map(|&(s, d)| (d, group[s as usize])).filter(|(d, s)| group[*d as usize] != *s).collect();
        r.sort_unstable();
        r.dedup();
        Csr::from_edges(n, &r)
    };
    say(t0, "dependents");

    let a = analyse(&decls, &e, Level::Name, root);
    let mut dom_children = vec![Vec::new(); n];
    for v in 0..n as u32 {
        let p = a.tree.idom[v as usize];
        if p != NONE && v != a.root && a.tree.subtree[v as usize] > 0 {
            dom_children[p as usize].push(v);
        }
    }
    let mut dominated_proj = vec![0u64; n];
    {
        let mut order: Vec<u32> = (0..n as u32).filter(|&v| a.tree.subtree[v as usize] > 0).collect();
        order.sort_unstable_by_key(|&v| std::cmp::Reverse(a.tree.depth[v as usize]));
        for &v in &order {
            dominated_proj[v as usize] += is_proj[v as usize] as u64;
            let p = a.tree.idom[v as usize];
            if p != NONE && v != a.root {
                dominated_proj[p as usize] += dominated_proj[v as usize];
            }
        }
    }
    for c in dom_children.iter_mut() {
        c.sort_unstable_by_key(|&v| std::cmp::Reverse((dominated_proj[v as usize], a.dominated[v as usize])));
    }
    say(t0, "dominator tree");

    let want: Vec<bool> = (0..n).map(|i| is_proj[i] && group[i] == i as u32).collect();
    let bl = balances(n, &e, &is_proj, &group, &want);
    let mut ranking: Vec<u32> = bl.iter().map(|b| b.node).collect();
    let balance: FxHashMap<u32, Balance> = bl.into_iter().map(|b| (b.node, b)).collect();
    ranking.sort_by_key(|v| {
        let b = &balance[v];
        std::cmp::Reverse((b.total - b.biggest, b.total))
    });
    say(t0, "balances");

    let mut same: FxHashMap<&str, Vec<u32>> = FxHashMap::default();
    for (i, d) in decls.iter().enumerate() {
        if d.kind == "thm" && !is_generated(&d.name) {
            if let Some(k) = &d.key {
                same.entry(k.as_str()).or_default().push(i as u32);
            }
        }
    }
    let mut same_stmt = FxHashMap::default();
    for v in same.values().filter(|v| v.len() > 1) {
        for &i in v {
            same_stmt.insert(i, v.iter().copied().filter(|&j| j != i).collect());
        }
    }

    // The fan-out worker owns the component graph (name level: acyclic,
    // so one component per declaration).
    let wa = vec![1u64; n];
    let wp: Vec<u64> = is_proj.iter().map(|&p| p as u64).collect();
    let (dag, comp) = Dag::new(n, &e, wa, wp);
    assert_eq!(dag.n, n, "the name-level graph has a cycle");
    let mut node_of = vec![0u32; n];
    for (v, &c) in comp.iter().enumerate() {
        node_of[c as usize] = v as u32;
    }
    let cgroup: Vec<u32> = {
        let mut g = vec![0u32; n];
        for v in 0..n {
            g[comp[v] as usize] = comp[group[v] as usize];
        }
        g
    };
    // Sizes for choosing what the flow shows: exact project closures.
    let sizes: Vec<f64> = {
        let mut v = vec![0f64; n];
        for (&d, b) in &balance {
            v[comp[d as usize] as usize] = b.total as f64;
        }
        v
    };
    let (tx, rx_req) = channel::<Req>();
    let (tx_res, rx) = channel::<Res>();
    std::thread::spawn(move || {
        let mut dag = dag;
        while let Ok(req) = rx_req.recv() {
            let res = match req {
                Req::Fanout(v) => {
                    let mut f = dag.fanout(comp[v as usize], &cgroup, 12);
                    // Back to declaration indices.
                    for c in f.children.iter_mut() {
                        c.node = node_of[c.node as usize];
                    }
                    for t in f.top.iter_mut() {
                        *t = node_of[*t as usize];
                    }
                    Res::Fanout(v, f)
                }
                Req::Part(k) => {
                    let pp = PartParams { theta: k.1 as f64 / 1000.0, collapse: k.2 as f64 / 1000.0, max_cols: k.3, min_abs: 0.0025, max_nodes: k.5, proj: k.4 };
                    let mut p = dag.partition(comp[k.0 as usize], &cgroup, &|g| sizes[g as usize], &pp);
                    for nd in p.nodes.iter_mut() {
                        let PartKind::Branch(ch) = &mut nd.kind;
                        ch.iter_mut().for_each(|x| *x = node_of[*x as usize]);
                    }
                    Res::Part(k, p)
                }
            };
            if tx_res.send(res).is_err() {
                break;
            }
            repaint();
        }
    });
    say(t0, "ready");

    let model = Model {
        decls,
        is_proj,
        group,
        group_size,
        pred,
        root,
        idom: a.tree.idom,
        dom_children,
        dominated: a.dominated,
        dominated_proj,
        balance,
        ranking,
        same_stmt,
    };
    (model, FanoutWorker { tx, rx, cache: FxHashMap::default(), pending: Default::default(), parts: FxHashMap::default(), parts_pending: Default::default() })
}
