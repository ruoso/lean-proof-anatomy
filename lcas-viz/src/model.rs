//! Everything the viewer shows, loaded from an `lcas scan` output directory.
//!
//! Every index is a content node (see `lcas::nodes`): a theorem's canonical
//! statement or another declaration's content, whatever it is called.
//! Node ids follow export order, so every edge goes from a higher id to a
//! lower one. Names only come in for display, through the methods below.

use lcas::dom::{Csr, NONE};
use lcas::closure::{self, balances, Balance};
use lcas::fanout::{Dag, Fanout, PartKind, PartParams, Partition};
use lcas::graph::{analyse, dominated_weight, load, DeclRow};
use lcas::nodes::{Labels, Nodes};
use lcas::report::{is_project, unprivate};
use rustc_hash::FxHashMap;
use std::path::Path;
use std::sync::mpsc::{channel, Receiver, Sender};

pub struct Model {
    pub decls: Vec<DeclRow>,
    pub nodes: Nodes,
    pub labels: Labels,
    /// Project code, per node.
    pub is_proj: Vec<bool>,
    /// Direct dependents of each node.
    pub pred: Csr,
    pub root: u32,
    /// Dominator tree from the root.
    pub idom: Vec<u32>,
    pub dom_children: Vec<Vec<u32>>,
    /// Nodes dominated (itself included), all and project.
    pub dominated: Vec<u64>,
    pub dominated_proj: Vec<u64>,
    /// Balance of every hand-written project node.
    pub balance: FxHashMap<u32, Balance>,
    /// Ranking: keys of `balance`, best first.
    pub ranking: Vec<u32>,
    by_name: FxHashMap<String, u32>,
}

impl Model {
    /// The name a node is shown as.
    pub fn name(&self, v: u32) -> &str {
        &self.decls[self.labels.name[v as usize] as usize].name
    }

    pub fn kind(&self, v: u32) -> &str {
        &self.decls[self.labels.name[v as usize] as usize].kind
    }

    /// Every name the node's content was declared under, in export order.
    pub fn names(&self, v: u32) -> impl Iterator<Item = &str> {
        self.nodes.members(v).iter().map(|&i| self.decls[i as usize].name.as_str())
    }

    /// The node declared under `name` (also matching without the
    /// `_private` prefix).
    pub fn node_named(&self, name: &str) -> Option<u32> {
        self.by_name.get(name).copied()
    }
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

    /// The flow partition for `k`.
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
    let nodes = Nodes::build(&decls, &edges);
    drop(edges);
    let n = nodes.n;
    say(t0, &format!("{} declarations -> {} content nodes, {} edges", decls.len(), n, nodes.edges.len()));
    let labels = Labels::new(&nodes, &decls, |s| is_project(s, prefixes));
    let is_proj = labels.project.clone();
    let mut by_name: FxHashMap<String, u32> = FxHashMap::default();
    for (i, d) in decls.iter().enumerate() {
        let v = nodes.of_decl[i];
        by_name.insert(d.name.clone(), v);
        let u = unprivate(&d.name);
        if u != d.name {
            by_name.entry(u.to_string()).or_insert(v);
        }
    }
    let root = *by_name.get(root_name).unwrap_or_else(|| panic!("root {} not declared", root_name));
    let pred = {
        let r: Vec<(u32, u32)> = nodes.edges.iter().map(|&(s, d)| (d, s)).collect();
        Csr::from_edges(n, &r)
    };
    say(t0, "dependents");

    let a = analyse(n, &nodes.edges, root);
    let mut dom_children = vec![Vec::new(); n];
    for v in 0..n as u32 {
        let p = a.tree.idom[v as usize];
        if p != NONE && v != a.root && a.tree.subtree[v as usize] > 0 {
            dom_children[p as usize].push(v);
        }
    }
    let dominated = dominated_weight(&a, &vec![1u64; n]);
    let dominated_proj = dominated_weight(&a, &is_proj.iter().map(|&p| p as u64).collect::<Vec<_>>());
    for c in dom_children.iter_mut() {
        c.sort_unstable_by_key(|&v| std::cmp::Reverse((dominated_proj[v as usize], dominated[v as usize])));
    }
    say(t0, "dominator tree");

    // Exact closure sizes: saved by `lcas balance`, or computed here
    // (file-backed, in the output directory) and saved for next time.
    let succ = Csr::from_edges(n, &nodes.edges);
    let cpath = dir.join("closure.bin");
    let counts = closure::load(&cpath, n, nodes.edges.len()).unwrap_or_else(|| {
        let c = closure::closure_counts(&succ, &is_proj, dir, &closure::Params::default(), &|d, b| {
            if d == b || d % 16 == 0 {
                say(t0, &format!("closure sizes: block {}/{}", d, b));
            }
        });
        closure::save(&cpath, &c, nodes.edges.len());
        c
    });
    let want: Vec<bool> = (0..n).map(|v| is_proj[v] && labels.written[v]).collect();
    let bl = balances(&succ, &is_proj, &counts.proj, &want);
    drop(succ);
    let mut ranking: Vec<u32> = bl.iter().map(|b| b.node).collect();
    let balance: FxHashMap<u32, Balance> = bl.into_iter().map(|b| (b.node, b)).collect();
    ranking.sort_by_key(|v| {
        let b = &balance[v];
        std::cmp::Reverse((b.total - b.biggest, b.total))
    });
    say(t0, "balances");

    // The fan-out worker owns the component graph: the content graph is
    // acyclic, so one component per node.
    let wa = vec![1u64; n];
    let wp: Vec<u64> = is_proj.iter().map(|&p| p as u64).collect();
    let (dag, comp) = Dag::new(n, &nodes.edges, wa, wp);
    assert_eq!(dag.n, n, "the content graph is acyclic");
    let mut node_of = vec![0u32; n];
    for (v, &c) in comp.iter().enumerate() {
        node_of[c as usize] = v as u32;
    }
    let cgroup: Vec<u32> = (0..n as u32).collect();
    // Sizes for choosing what the flow shows: exact project closures.
    let sizes: Vec<f64> = {
        let mut v = vec![0f64; n];
        for x in 0..n {
            v[comp[x] as usize] = (counts.proj[x] - is_proj[x] as u32) as f64;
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
                    // Back to node ids.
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

    let model = Model { decls, nodes, labels, is_proj, pred, root, idom: a.tree.idom, dom_children, dominated, dominated_proj, balance, ranking, by_name };
    (model, FanoutWorker { tx, rx, cache: FxHashMap::default(), pending: Default::default(), parts: FxHashMap::default(), parts_pending: Default::default() })
}
