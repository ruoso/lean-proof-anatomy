//! lcas: a content-addressed view of a Lean proof export.
//!
//!   zstd -dc export.ndjson.zst | lcas scan WORKDIR OUTDIR [--selftest-every N] [--fragments] [--jobs N]
//!   lcas report OUTDIR [--project PREFIX]... [--library NAMES_FILE]
//!   zstd -dc export.ndjson.zst | lcas bridges WORKDIR OUTDIR
//!   lcas classify OUTDIR --out LIBRARY_FILE [--reference REF_OUTDIR --reference-project PREFIX] [--known NAMES_FILE]
//!   lcas dom OUTDIR [--root NAME] [--project PREFIX]... [--library FILE] [--top N] [--chain NAME]...
//!   lcas locate OUTDIR ILEAN_DIR...
//!   lcas concepts OUTDIR [--project PREFIX]... [--library FILE] [--min-theorems N] [--library-common N] [--top N] [--include-library]
//!   lcas fanout OUTDIR [--root NAME] [--project PREFIX]... [--max-nodes N] [--min-frac F]
//!
//! `scan` streams a lean4export 3.x NDJSON export, computes L0 content hashes
//! for every declaration and L1 canonical statements and clauses for every
//! theorem, and writes OUTDIR/decls.tsv, OUTDIR/clauses.tsv and the
//! hypotheses of every theorem to OUTDIR/hyps.tsv. Large
//! expression columns live in sparse files in WORKDIR (which must be on a
//! real disk, not tmpfs). `report` groups duplicates and finds subsumed
//! clauses.

use lcas::{bridge, canon, closure, concepts, fanout, locate, graph, hash, parse, permute, report, store};

use canon::{Canon, Hashing};
use hash::hex;
use parse::{parse_line, DeclKind, Rec_};
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use rustc_hash::FxHashSet;
use std::path::PathBuf;
use std::time::Instant;
use store::Store;

fn usage() -> ! {
    eprintln!(
        "usage:\n  zstd -dc EXPORT | lcas scan WORKDIR OUTDIR [--cap EXPRS] [--selftest-every N] [--fragments] [--jobs N]\n  lcas report OUTDIR [--project PREFIX]... [--library NAMES_FILE]\n  zstd -dc EXPORT | lcas bridges WORKDIR OUTDIR\n  lcas classify OUTDIR --out LIBRARY_FILE [--reference REF_OUTDIR --reference-project PREFIX]... [--known NAMES_FILE]... [--library-module M]...\n  lcas dom OUTDIR [--root NAME] [--project PREFIX]... [--library FILE] [--top N] [--chain NAME]...\n  lcas locate OUTDIR ILEAN_DIR...\n  lcas concepts OUTDIR [--project PREFIX]... [--library FILE] [--min-theorems N] [--library-common N] [--top N] [--include-library]\n  lcas fanout OUTDIR [--root NAME] [--project PREFIX]... [--library FILE] [--max-nodes N] [--min-frac F] [--max-children N]\n  lcas balance OUTDIR [--project PREFIX]... [--library FILE] [--top N] [--work DIR] [--block-bits N] [--jobs N]"
    );
    std::process::exit(2)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    // Deep terms are hashed recursively; give the worker a large stack.
    let child = std::thread::Builder::new()
        .stack_size(1 << 32)
        .spawn(move || match args.get(1).map(|s| s.as_str()) {
            Some("scan") => scan(&args[2..]),
            Some("bridges") => {
                if args.len() < 4 {
                    usage();
                }
                bridge::run(&PathBuf::from(&args[2]), &PathBuf::from(&args[3]), 1 << 31)
            }
            Some("balance") => {
                if args.len() < 3 {
                    usage();
                }
                let (mut prefixes, mut top, mut work, mut cp) = (Vec::new(), 30usize, None, closure::Params::default());
                let mut it = args[3..].iter();
                while let Some(a) = it.next() {
                    match a.as_str() {
                        "--project" => prefixes.push(it.next().unwrap_or_else(|| usage()).clone()),
                        "--library" => {
                            let n = report::load_library(&PathBuf::from(it.next().unwrap_or_else(|| usage())));
                            eprintln!("library names: {}", n);
                        }
                        "--top" => top = it.next().and_then(|s| s.parse().ok()).unwrap_or_else(|| usage()),
                        "--work" => work = Some(PathBuf::from(it.next().unwrap_or_else(|| usage()))),
                        "--block-bits" => cp.block_bits = it.next().and_then(|s| s.parse().ok()).unwrap_or_else(|| usage()),
                        "--jobs" => cp.threads = it.next().and_then(|s| s.parse().ok()).filter(|&j| j > 0).unwrap_or_else(|| usage()),
                        _ => usage(),
                    }
                }
                let dir = PathBuf::from(&args[2]);
                let work = work.unwrap_or_else(|| dir.clone());
                fanout::run_balance(&dir, &work, &prefixes, top, &cp)
            }
            Some("locate") => {
                if args.len() < 4 {
                    usage();
                }
                let dirs: Vec<PathBuf> = args[3..].iter().map(PathBuf::from).collect();
                locate::run(&dirs, &PathBuf::from(&args[2]))
            }
            Some("concepts") => {
                if args.len() < 3 {
                    usage();
                }
                let mut o = concepts::Opts { prefixes: Vec::new(), min_theorems: 15, library_common: 100, top: 30, include_library: false };
                let mut it = args[3..].iter();
                while let Some(a) = it.next() {
                    let mut val = || it.next().unwrap_or_else(|| usage()).clone();
                    match a.as_str() {
                        "--project" => o.prefixes.push(val()),
                        "--library" => {
                            let n = report::load_library(&PathBuf::from(val()));
                            eprintln!("library names: {}", n);
                        }
                        "--min-theorems" => o.min_theorems = val().parse().ok().filter(|&n| n >= 2).unwrap_or_else(|| usage()),
                        "--library-common" => o.library_common = val().parse().unwrap_or_else(|_| usage()),
                        "--top" => o.top = val().parse().unwrap_or_else(|_| usage()),
                        "--include-library" => o.include_library = true,
                        _ => usage(),
                    }
                }
                concepts::run(&PathBuf::from(&args[2]), &o)
            }
            Some("fanout") => {
                if args.len() < 3 {
                    usage();
                }
                let mut o = fanout::Opts {
                    root: "riemannHypothesis".to_string(),
                    prefixes: Vec::new(),
                    max_nodes: 600,
                    min_frac: 0.002,
                    max_children: 40,
                    top_pairs: 12,
                };
                let mut it = args[3..].iter();
                while let Some(a) = it.next() {
                    let mut val = || it.next().unwrap_or_else(|| usage()).clone();
                    match a.as_str() {
                        "--root" => o.root = val(),
                        "--project" => o.prefixes.push(val()),
                        "--library" => {
                            let n = report::load_library(&PathBuf::from(val()));
                            eprintln!("library names: {}", n);
                        }
                        "--max-nodes" => o.max_nodes = val().parse().unwrap_or_else(|_| usage()),
                        "--min-frac" => o.min_frac = val().parse().unwrap_or_else(|_| usage()),
                        "--max-children" => o.max_children = val().parse().unwrap_or_else(|_| usage()),
                        _ => usage(),
                    }
                }
                fanout::run(&PathBuf::from(&args[2]), &o)
            }
            Some("classify") => {
                if args.len() < 3 {
                    usage();
                }
                let dir = PathBuf::from(&args[2]);
                let (mut out, mut known, mut refs, mut ref_prefixes) = (None, FxHashSet::default(), Vec::new(), Vec::new());
                let mut modules: Vec<String> = lcas::classify::LIBRARY_MODULES.iter().map(|s| s.to_string()).collect();
                let mut it = args[3..].iter();
                while let Some(a) = it.next() {
                    let mut val = || it.next().unwrap_or_else(|| usage()).clone();
                    match a.as_str() {
                        "--out" => out = Some(PathBuf::from(val())),
                        "--known" => {
                            for l in BufReader::new(File::open(val()).expect("--known file")).lines() {
                                let l = l.unwrap();
                                if !l.is_empty() {
                                    known.insert(l);
                                }
                            }
                        }
                        "--reference" => refs.push(PathBuf::from(val())),
                        "--reference-project" => ref_prefixes.push(val()),
                        "--library-module" => modules.push(val()),
                        _ => usage(),
                    }
                }
                let Some(out) = out else { usage() };
                if !refs.is_empty() && ref_prefixes.is_empty() {
                    eprintln!("--reference needs --reference-project PREFIX");
                    usage();
                }
                // A reference edition's library: its declarations outside the
                // project prefixes.
                for r in &refs {
                    let before = known.len();
                    for line in BufReader::new(File::open(r.join("decls.tsv")).expect("reference decls.tsv")).lines().skip(1) {
                        let line = line.unwrap();
                        let name = line.split('\t').next().unwrap();
                        if !report::is_project(name, &ref_prefixes) {
                            known.insert(name.to_string());
                        }
                    }
                    eprintln!("{}: {} library names", r.display(), known.len() - before);
                }
                let (decls, edges) = graph::load(&dir);
                let names: Vec<&str> = decls.iter().map(|d| d.name.as_str()).collect();
                let o = lcas::classify::classify(&names, &edges, &known, &modules);
                let mut w = BufWriter::new(File::create(&out).expect("--out file"));
                let mut nl = 0;
                for (i, &x) in names.iter().enumerate() {
                    if !o.project[i] {
                        writeln!(w, "{}", x).unwrap();
                        nl += 1;
                    }
                }
                w.flush().unwrap();
                println!("{} declarations; {} project namespaces", names.len(), o.project_namespaces.len());
                println!("{:>9} {:>9}  decided by", "project", "library");
                for (r, p, l) in &o.by_rule {
                    println!("{:>9} {:>9}  {}", p, l, r);
                }
                println!("total: {} project, {} library -> {}", names.len() - nl, nl, out.display());
                let top: Vec<String> = o.project_namespaces.iter().take(20).map(|(t, c)| format!("{} ({})", t, c)).collect();
                println!("largest project namespaces: {}", top.join(", "));
            }
            Some("dom") => {
                if args.len() < 3 {
                    usage();
                }
                let (mut root, mut top, mut chains, mut prefixes) = ("riemannHypothesis".to_string(), 40usize, Vec::new(), Vec::new());
                let mut it = args[3..].iter();
                while let Some(a) = it.next() {
                    match a.as_str() {
                        "--root" => root = it.next().unwrap_or_else(|| usage()).clone(),
                        "--top" => top = it.next().and_then(|s| s.parse().ok()).unwrap_or_else(|| usage()),
                        "--chain" => chains.push(it.next().unwrap_or_else(|| usage()).clone()),
                        "--project" => prefixes.push(it.next().unwrap_or_else(|| usage()).clone()),
                        "--library" => {
                            report::load_library(&PathBuf::from(it.next().unwrap_or_else(|| usage())));
                        }
                        _ => usage(),
                    }
                }
                graph::run(&PathBuf::from(&args[2]), &prefixes, &root, top, &chains)
            }
            Some("report") => {
                let dir = PathBuf::from(args.get(2).unwrap_or_else(|| usage()));
                let mut prefixes = Vec::new();
                let mut it = args[3..].iter();
                while let Some(a) = it.next() {
                    match a.as_str() {
                        "--project" => prefixes.push(it.next().unwrap_or_else(|| usage()).clone()),
                        "--library" => {
                            let n = report::load_library(&PathBuf::from(it.next().unwrap_or_else(|| usage())));
                            eprintln!("library names: {}", n);
                        }
                        _ => usage(),
                    }
                }
                report::run(&dir, &prefixes)
            }
            _ => usage(),
        })
        .unwrap();
    child.join().unwrap();
}

fn clause_row(w: &mut impl Write, name: &str, idx: &str, c: &Canon) {
    let comps: Vec<String> = c.comps.iter().map(|&h| hex(h)).collect();
    writeln!(w, "{}\t{}\t{}\t{}", name, idx, hex(c.key), comps.join(",")).unwrap();
}

/// Declarations in flight between the parser and the writer at most: this
/// bounds the memory the reorder buffer can take while one large proof holds
/// up the output order.
const WINDOW: usize = 1 << 16;
/// Capacity of the job and result channels.
const CHANNEL: usize = 4096;

/// A declaration on its way to the writer: a finished row, or a theorem whose
/// canonical statement and fragments a worker computes.
enum Item {
    Row(String),
    Thm { name: String, content: hash::H, d: parse::Decl },
}

/// What one declaration contributes to the outputs.
struct ThmOut {
    row: String,
    clauses: Vec<u8>,
    hyps: Vec<u8>,
    frags: Vec<u8>,
    tie: bool,
    n_frags: u64,
    skipped: u64,
}

#[derive(Default)]
struct Totals {
    ties: u64,
    frags: u64,
    skipped: u64,
}

/// Where a theorem comes from, as far as the kernel term shows: `f` for a
/// structure field's projection (`fun … self => self.i`), `i` for an
/// instance with a generated name (`inst…`), `-` otherwise.
fn decl_origin(st: &Store, name: &str, d: &parse::Decl) -> char {
    if let Some(mut v) = d.value {
        v = st.strip(v);
        while st.kind(v) == store::K::Lam {
            v = st.strip(st.b(v));
        }
        if st.kind(v) == store::K::Proj && st.kind(st.strip(st.c(v))) == store::K::BVar {
            return 'f';
        }
    }
    let last = lcas::report::unprivate(name).rsplit('.').next().unwrap_or("");
    if last.len() > 4 && last.starts_with("inst") && last[4..].starts_with(|c: char| c.is_ascii_uppercase()) {
        return 'i';
    }
    '-'
}

fn thm_out(st: &Store, h: &mut Hashing, name: &str, content: hash::H, d: &parse::Decl, fragments: bool) -> ThmOut {
    let (whole, clauses) = h.statement(st, d);
    let ties = whole.ties + clauses.iter().map(|c| c.ties).sum::<u32>();
    let roles: Vec<String> = whole.roles.iter().map(|r| r.str()).collect();
    let row = format!(
        "{}\tthm\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
        name,
        hex(content),
        hex(whole.stmt),
        hex(whole.key),
        whole.roles.len(),
        whole.n_num,
        whole.comps.len(),
        clauses.len().max(1),
        ties,
        roles.join(",")
    );
    let mut cl = Vec::new();
    if clauses.is_empty() {
        clause_row(&mut cl, name, "-", &whole);
    } else {
        for (i, c) in clauses.iter().enumerate() {
            clause_row(&mut cl, name, &i.to_string(), c);
        }
    }
    let mut hy = Vec::new();
    let origin = decl_origin(st, name, d);
    for x in h.hypotheses(st, d.ty) {
        let refs: Vec<String> = x.refs.iter().map(|r| r.to_string()).collect();
        writeln!(
            hy,
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            name,
            x.idx,
            x.info,
            hex(x.hash),
            refs.join(","),
            x.names.iter().map(|n| n.replace(['\t', '\n', ','], " ")).collect::<Vec<_>>().join(","),
            if x.specific { 's' } else { '-' },
            origin,
            x.text.replace(['\t', '\n'], " ")
        )
        .unwrap();
    }
    let (mut fr, mut n_frags, mut skipped) = (Vec::new(), 0, 0);
    if fragments {
        let mut frags = Vec::new();
        skipped = h.fragments(st, d, 256, &mut frags) as u64;
        for f in &frags {
            let comps: Vec<String> = f.canon.comps.iter().map(|&x| hex(x)).collect();
            let via = if f.via == u32::MAX { "-".to_string() } else { st.name(f.via) };
            writeln!(fr, "{}\t{}\t{}\t{}\t{}\t{}", name, f.kind as char, f.depth, hex(f.canon.key), comps.join(","), via).unwrap();
        }
        n_frags = frags.len() as u64;
    }
    ThmOut { row, clauses: cl, hyps: hy, frags: fr, tie: ties > 0, n_frags, skipped }
}

fn scan(args: &[String]) {
    let mut pos = Vec::new();
    let mut cap: usize = 1 << 31;
    let mut selftest: usize = 0;
    let mut fragments = false;
    // leave room for the parser, the writer and the decompressor
    let mut jobs = std::thread::available_parallelism().map_or(1, |n| n.get()).saturating_sub(2).clamp(1, 16);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--cap" => cap = it.next().and_then(|s| s.parse().ok()).unwrap_or_else(|| usage()),
            "--selftest-every" => selftest = it.next().and_then(|s| s.parse().ok()).unwrap_or_else(|| usage()),
            "--fragments" => fragments = true,
            "--jobs" => jobs = it.next().and_then(|s| s.parse().ok()).filter(|&n| n > 0).unwrap_or_else(|| usage()),
            _ => pos.push(PathBuf::from(a)),
        }
    }
    if pos.len() != 2 {
        usage();
    }
    let (work, out) = (&pos[0], &pos[1]);
    std::fs::create_dir_all(work).unwrap();
    std::fs::create_dir_all(out).unwrap();
    let t0 = Instant::now();

    let st = Store::new(work, cap);
    let mut h = Hashing::new();
    let mut refs = graph::Refs::new(work, out, cap);
    let mut targets: Vec<u32> = Vec::new();
    let mut fd = BufWriter::new(File::create(out.join("decls.tsv")).unwrap());
    let mut fc = BufWriter::new(File::create(out.join("clauses.tsv")).unwrap());
    writeln!(fd, "name\tkind\tcontent\tstmt\tkey\tbinders\tnum\tcomps\tclauses\tties\troles").unwrap();
    writeln!(fc, "name\tclause\tkey\tcomps").unwrap();
    let mut fh = BufWriter::new(File::create(out.join("hyps.tsv")).unwrap());
    writeln!(fh, "name\tidx\tinfo\thash\trefs\tnames\tspecific\torigin\ttext").unwrap();
    let mut fs = BufWriter::new(File::create(out.join("structs.tsv")).unwrap());
    writeln!(fs, "name\tfields\thashes").unwrap();
    let mut ff = if fragments {
        let mut w = BufWriter::new(File::create(out.join("frags.tsv")).unwrap());
        writeln!(w, "name\tkind\tdepth\tkey\tcomps\tvia").unwrap();
        Some(w)
    } else {
        None
    };

    let mut rng = permute::Rng::new(0x9E3779B97F4A7C15);
    let (mut n_lines, mut n_decls, mut n_thms) = (0u64, 0u64, 0u64);
    let (mut st_same, mut st_ident, mut st_bad) = (0u64, 0u64, 0u64);

    // Pipeline: this thread parses, hashes content, writes edges and runs the
    // self-check, in export order; `jobs` workers canonicalise theorems;
    // the writer restores export order and writes the rows. The store and
    // the content hashes are append-only and written only here, and a worker
    // only reads what was written before its declaration was sent.
    let (job_tx, job_rx) = crossbeam_channel::bounded::<(u64, Item)>(CHANNEL);
    let (res_tx, res_rx) = crossbeam_channel::bounded::<(u64, Result<String, ThmOut>)>(CHANNEL);
    let (credit_tx, credit_rx) = crossbeam_channel::bounded::<()>(WINDOW);
    for _ in 0..WINDOW {
        credit_tx.send(()).unwrap();
    }
    let st_ref = &st;
    let forks: Vec<Hashing> = (0..jobs).map(|_| h.fork()).collect();
    let (tot, unknown) = std::thread::scope(|s| {
        let workers: Vec<_> = forks
            .into_iter()
            .map(|mut w| {
                let (job_rx, res_tx) = (job_rx.clone(), res_tx.clone());
                std::thread::Builder::new()
                    .stack_size(1 << 32) // deep terms are hashed recursively
                    .spawn_scoped(s, move || {
                        for (seq, it) in job_rx.iter() {
                            let r = match it {
                                Item::Row(r) => Ok(r),
                                Item::Thm { name, content, d } => Err(thm_out(st_ref, &mut w, &name, content, &d, fragments)),
                            };
                            res_tx.send((seq, r)).expect("writer gone");
                        }
                        w.unknown_refs
                    })
                    .expect("spawn worker")
            })
            .collect();
        drop((job_rx, res_tx));
        let writer = s.spawn(move || {
            let mut tot = Totals::default();
            let mut pending: std::collections::HashMap<u64, Result<String, ThmOut>> = Default::default();
            let mut next = 0u64;
            for (seq, r) in res_rx.iter() {
                pending.insert(seq, r);
                while let Some(r) = pending.remove(&next) {
                    match r {
                        Ok(row) => fd.write_all(row.as_bytes()).unwrap(),
                        Err(o) => {
                            fd.write_all(o.row.as_bytes()).unwrap();
                            fc.write_all(&o.clauses).unwrap();
                            fh.write_all(&o.hyps).unwrap();
                            if let Some(w) = ff.as_mut() {
                                w.write_all(&o.frags).unwrap();
                            }
                            tot.ties += o.tie as u64;
                            tot.frags += o.n_frags;
                            tot.skipped += o.skipped;
                        }
                    }
                    next += 1;
                    let _ = credit_tx.send(());
                }
            }
            assert!(pending.is_empty(), "declarations lost in the pipeline");
            fd.flush().unwrap();
            fc.flush().unwrap();
            fh.flush().unwrap();
            if let Some(w) = ff.as_mut() {
                w.flush().unwrap();
            }
            tot
        });

        let mut seq = 0u64;
        let mut send = |it: Item| {
            credit_rx.recv().expect("writer gone");
            job_tx.send((seq, it)).expect("workers gone");
            seq += 1;
        };
        let stdin = std::io::stdin();
        let mut rd = BufReader::with_capacity(1 << 24, stdin.lock());
        let mut line = Vec::with_capacity(1 << 16);
        loop {
            line.clear();
            if rd.read_until(b'\n', &mut line).unwrap() == 0 {
                break;
            }
            n_lines += 1;
            if n_lines % 50_000_000 == 0 {
                eprintln!("lines {} decls {} ({:.0?})", n_lines, n_decls, t0.elapsed());
            }
            let Rec_::Decl(d) = parse_line(st_ref, &line) else { continue };
            n_decls += 1;
            let content = h.declare(st_ref, &d);
            {
                let idx = (n_decls - 1) as u32;
                refs.declare(&d.all_names(), idx);
                let mut roots = vec![d.ty];
                roots.extend(d.value);
                roots.extend(d.types.iter().map(|t| t.ty));
                roots.extend(d.ctors.iter().map(|c| c.ty));
                refs.collect(st_ref, &roots, idx, &mut targets);
                refs.write(idx, &targets);
            }
            let name = st_ref.name(d.name);
            // Structures: one type, one constructor. Their fields, hashed as
            // hypotheses, tell `concepts` which sets are already named.
            if d.kind == DeclKind::Inductive && d.types.len() == 1 && d.ctors.len() == 1 && d.types[0].nindices == 0 {
                let c = &d.ctors[0];
                let hs = h.field_hashes(st_ref, &d.level_params, c.ty, c.nparams);
                if !hs.is_empty() {
                    let hs: Vec<String> = hs.iter().map(|&x| hex(x)).collect();
                    writeln!(fs, "{}\t{}\t{}", name, hs.len(), hs.join(",")).unwrap();
                }
            }
            if d.kind != DeclKind::Thm {
                send(Item::Row(format!("{}\t{}\t{}\t-\t-\t-\t-\t-\t-\t-\t-\n", name, d.kind.str(), hex(content))));
                continue;
            }
            n_thms += 1;
            if selftest > 0 && n_thms % selftest as u64 == 0 {
                match permute::check(st_ref, &mut h, d.ty, &d.level_params, &mut rng) {
                    permute::Outcome::Same => st_same += 1,
                    permute::Outcome::Identity => st_ident += 1,
                    permute::Outcome::Mismatch(m) => {
                        st_bad += 1;
                        if st_bad <= 20 {
                            eprintln!("SELFTEST MISMATCH {}: {}", name, m);
                        }
                    }
                }
            }
            send(Item::Thm { name, content, d });
        }
        drop(send);
        drop(job_tx);
        fs.flush().unwrap();
        let unknown: u64 = workers.into_iter().map(|w| w.join().expect("worker panicked")).sum();
        (writer.join().expect("writer panicked"), unknown)
    });
    h.unknown_refs += unknown;
    refs.out.flush().unwrap();
    let mut fs = File::create(out.join("scan_stats.txt")).unwrap();
    let stats = format!(
        "edges\t{}\nfragments\t{}\nfragments_skipped_large_context\t{}\nlines\t{}\nexprs\t{}\ndecls\t{}\ntheorems\t{}\ntheorems_with_ties\t{}\nunknown_refs\t{}\nselftest_same\t{}\nselftest_identity\t{}\nselftest_mismatch\t{}\nseconds\t{:.1}\n",
        refs.n_edges, tot.frags, tot.skipped, n_lines, st.n_exprs(), n_decls, n_thms, tot.ties, h.unknown_refs, st_same, st_ident, st_bad, t0.elapsed().as_secs_f64()
    );
    fs.write_all(stats.as_bytes()).unwrap();
    eprint!("{}", stats);
    if st_bad > 0 {
        std::process::exit(3);
    }
}
