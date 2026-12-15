//! Dominator-tree analysis of the dependency graph written by rhgraph.
//!
//! Reads, from the rhgraph output directory:
//!   names.tsv    id, full name, kind, is_primary   (kind empty if not declared)
//!   closure.tsv  primary name id of each declaration block in the closure
//!   edges.tsv    src primary id, dst name id     (direct constant uses)
//!
//! Nodes are declaration blocks. rhgraph emits edges to whatever name a term
//! mentions, which for inductive types may be a constructor or recursor
//! (`Eq.refl`, `Eq.rec`) rather than the block's primary name (`Eq`). Those are
//! mapped to their block by stripping trailing name components until a primary
//! inductive name is found; names that cannot be resolved that way (possible
//! for non-primary types of mutual blocks) stay separate nodes, and their
//! count is reported.
//!
//! Writes `dom.tsv` (one row per reachable block) and prints a summary.

mod dom;

use dom::{dominators, Csr, NONE};
use std::collections::HashMap;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::PathBuf;
use std::time::Instant;

struct Args {
    dir: PathBuf,
    root: String,
    out: PathBuf,
    top: usize,
    chains: Vec<String>,
}

fn usage() -> ! {
    eprintln!(
        "usage: domtree RHGRAPH_OUT_DIR [--root NAME] [--out FILE] [--top N] [--chain NAME]...\n\
         \n\
         --root   declaration to compute dominators from (default riemannHypothesis)\n\
         --out    output TSV (default RHGRAPH_OUT_DIR/dom.tsv)\n\
         --top    how many top dominators to print (default 50)\n\
         --chain  print the dominator chain from NAME up to the root (repeatable)"
    );
    std::process::exit(2)
}

fn parse_args() -> Args {
    let mut it = std::env::args().skip(1);
    let mut dir = None;
    let mut root = "riemannHypothesis".to_string();
    let mut out = None;
    let mut top = 50;
    let mut chains = Vec::new();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--root" => root = it.next().unwrap_or_else(|| usage()),
            "--out" => out = Some(PathBuf::from(it.next().unwrap_or_else(|| usage()))),
            "--top" => top = it.next().and_then(|s| s.parse().ok()).unwrap_or_else(|| usage()),
            "--chain" => chains.push(it.next().unwrap_or_else(|| usage())),
            "-h" | "--help" => usage(),
            _ if dir.is_none() && !a.starts_with("--") => dir = Some(PathBuf::from(a)),
            _ => usage(),
        }
    }
    let dir = dir.unwrap_or_else(|| usage());
    let out = out.unwrap_or_else(|| dir.join("dom.tsv"));
    Args { dir, root, out, top, chains }
}

fn open(dir: &PathBuf, f: &str) -> BufReader<File> {
    let p = dir.join(f);
    BufReader::with_capacity(
        1 << 22,
        File::open(&p).unwrap_or_else(|e| {
            eprintln!("{}: {}", p.display(), e);
            std::process::exit(1)
        }),
    )
}

fn parse_u32(s: &[u8]) -> u32 {
    let mut v: u32 = 0;
    for &c in s {
        assert!(c.is_ascii_digit(), "bad number {:?}", String::from_utf8_lossy(s));
        v = v * 10 + (c - b'0') as u32;
    }
    v
}

struct Names {
    name: Vec<String>,    // indexed by rhgraph name id
    kind: Vec<String>,
    primary: Vec<bool>,
    by_name: HashMap<String, u32>,
}

fn load_names(dir: &PathBuf) -> Names {
    let mut n = Names { name: Vec::new(), kind: Vec::new(), primary: Vec::new(), by_name: HashMap::new() };
    for line in open(dir, "names.tsv").lines() {
        let line = line.expect("read names.tsv");
        let mut f = line.split('\t');
        let id: usize = f.next().unwrap().parse().unwrap();
        let name = f.next().unwrap_or("").to_string();
        let kind = f.next().unwrap_or("").to_string();
        let primary = f.next() == Some("1");
        if id >= n.name.len() {
            n.name.resize(id + 1, String::new());
            n.kind.resize(id + 1, String::new());
            n.primary.resize(id + 1, false);
        }
        n.by_name.insert(name.clone(), id as u32);
        n.name[id] = name;
        n.kind[id] = kind;
        n.primary[id] = primary;
    }
    n
}

/// Map a name id to the primary name id of its declaration block.
fn block_of(names: &Names, id: u32) -> Option<u32> {
    let id_us = id as usize;
    if id_us < names.primary.len() && names.primary[id_us] {
        return Some(id);
    }
    // Non-primary: a constructor/recursor/auxiliary of an inductive block.
    let mut s: &str = names.name.get(id_us)?;
    while let Some(dot) = s.rfind('.') {
        s = &s[..dot];
        if let Some(&p) = names.by_name.get(s) {
            if names.primary[p as usize] && names.kind[p as usize] == "inductive" {
                return Some(p);
            }
        }
    }
    None
}

fn main() {
    let args = parse_args();
    let t0 = Instant::now();

    let names = load_names(&args.dir);
    eprintln!("names: {} ids, {} named ({:.1?})", names.name.len(), names.by_name.len(), t0.elapsed());

    // Dense node numbering over closure blocks.
    let mut node_of = vec![NONE; names.name.len()];
    let mut node_name: Vec<u32> = Vec::new();
    for line in open(&args.dir, "closure.tsv").split(b'\n') {
        let line = line.expect("read closure.tsv");
        if line.is_empty() {
            continue;
        }
        let id = parse_u32(&line);
        if node_of[id as usize] == NONE {
            node_of[id as usize] = node_name.len() as u32;
            node_name.push(id);
        }
    }

    // Resolve every name id to a node once, up front.
    let mut unresolved_names = 0usize;
    let mut resolve = vec![NONE; names.name.len()];
    for id in 0..names.name.len() as u32 {
        if names.name[id as usize].is_empty() {
            continue;
        }
        match block_of(&names, id) {
            // A block outside the closure stays NONE: no closure edge can reach it.
            Some(b) => resolve[id as usize] = node_of[b as usize],
            None => unresolved_names += 1,
        }
    }

    // Edges. Unresolvable destinations become their own extra nodes so that
    // no dependency is silently dropped.
    let mut edges: Vec<(u32, u32)> = Vec::new();
    let (mut raw, mut self_loops, mut extra_nodes) = (0u64, 0u64, 0usize);
    for line in open(&args.dir, "edges.tsv").split(b'\n') {
        let line = line.expect("read edges.tsv");
        if line.is_empty() {
            continue;
        }
        raw += 1;
        let tab = line.iter().position(|&c| c == b'\t').expect("edge without tab");
        let (s, d) = (parse_u32(&line[..tab]), parse_u32(&line[tab + 1..]));
        let sn = node_of[s as usize];
        assert!(sn != NONE, "edge source {} is not a closure block", names.name[s as usize]);
        let mut dn = resolve[d as usize];
        if dn == NONE {
            dn = node_name.len() as u32;
            node_name.push(d);
            resolve[d as usize] = dn;
            extra_nodes += 1;
        }
        if sn == dn {
            self_loops += 1;
            continue;
        }
        edges.push((sn, dn));
    }
    let n = node_name.len();
    edges.sort_unstable();
    edges.dedup();
    eprintln!(
        "graph: {} nodes ({} unresolved extra), {} raw edges, {} self-loops, {} edges after block merge ({:.1?})",
        n, extra_nodes, raw, self_loops, edges.len(), t0.elapsed()
    );
    if unresolved_names > 0 {
        eprintln!("note: {} declared non-primary names did not map to a block by prefix", unresolved_names);
    }

    let succ = Csr::from_edges(n, &edges);
    drop(edges);
    let pred = succ.reversed(n);

    let root_id = *names.by_name.get(&args.root).unwrap_or_else(|| {
        eprintln!("root {} not in names.tsv", args.root);
        std::process::exit(1)
    });
    let root = node_of[root_id as usize];
    assert!(root != NONE, "root {} is not a closure block", args.root);

    let t = dominators(n, &succ, &pred, root);
    eprintln!("dominators: {} of {} nodes reachable from {} ({:.1?})", t.reached, n, args.root, t0.elapsed());

    // dom.tsv
    let nm = |v: u32| -> &str { &names.name[node_name[v as usize] as usize] };
    let kd = |v: u32| -> &str { &names.kind[node_name[v as usize] as usize] };
    {
        let mut w = BufWriter::new(File::create(&args.out).expect("create output"));
        writeln!(w, "name\tkind\tidom\tdominated\tdepth\tin_degree\tout_degree").unwrap();
        for v in 0..n as u32 {
            if t.subtree[v as usize] == 0 {
                continue;
            }
            let id = t.idom[v as usize];
            writeln!(
                w,
                "{}\t{}\t{}\t{}\t{}\t{}\t{}",
                nm(v),
                kd(v),
                if id == NONE { "" } else { nm(id) },
                t.subtree[v as usize],
                t.depth[v as usize],
                pred.neighbours(v).len(),
                succ.neighbours(v).len()
            )
            .unwrap();
        }
    }
    eprintln!("wrote {}", args.out.display());

    // Summary: the root's direct children are what is left when the root is
    // the only gate; deeper large subtrees are the bottleneck lemmas.
    let mut order: Vec<u32> = (0..n as u32).filter(|&v| v != root && t.subtree[v as usize] > 1).collect();
    order.sort_unstable_by_key(|&v| std::cmp::Reverse(t.subtree[v as usize]));
    println!("top {} dominators from {} (dominated = declarations reachable only through it, itself included)", args.top, args.root);
    println!("{:>9}  {:>5}  {:<9}  name  [idom]", "dominated", "depth", "kind");
    for &v in order.iter().take(args.top) {
        let id = t.idom[v as usize];
        println!(
            "{:>9}  {:>5}  {:<9}  {}  [{}]",
            t.subtree[v as usize],
            t.depth[v as usize],
            kd(v),
            nm(v),
            if id == root { "<root>" } else { nm(id) }
        );
    }

    for c in &args.chains {
        println!("\nchain {}:", c);
        let Some(v0) = names.by_name.get(c).and_then(|&id| block_of(&names, id)).map(|b| node_of[b as usize]).filter(|&v| v != NONE) else {
            println!("  not a closure block");
            continue;
        };
        if t.subtree[v0 as usize] == 0 {
            println!("  not reachable from {}", args.root);
            continue;
        }
        let mut v = v0;
        loop {
            println!("  {:>9}  {}", t.subtree[v as usize], nm(v));
            if v == root {
                break;
            }
            v = t.idom[v as usize];
        }
    }
}
