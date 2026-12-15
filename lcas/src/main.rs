//! lcas: a content-addressed view of a Lean proof export.
//!
//!   zstd -dc export.ndjson.zst | lcas scan WORKDIR OUTDIR [--selftest-every N]
//!   lcas report OUTDIR [--project PREFIX]... [--library NAMES_FILE]
//!   zstd -dc export.ndjson.zst | lcas bridges WORKDIR OUTDIR
//!   lcas dom OUTDIR [--level name|fold|stmt] [--root NAME] [--top N] [--chain NAME]...
//!   lcas fanout OUTDIR [--level L] [--root NAME] [--project PREFIX]... [--max-nodes N] [--min-frac F]
//!
//! `scan` streams a lean4export 3.x NDJSON export, computes L0 content hashes
//! for every declaration and L1 canonical statements and clauses for every
//! theorem, and writes OUTDIR/decls.tsv and OUTDIR/clauses.tsv. Large
//! expression columns live in sparse files in WORKDIR (which must be on a
//! real disk, not tmpfs). `report` groups duplicates and finds subsumed
//! clauses.

mod bridge;
mod canon;
mod dom;
mod fanout;
mod graph;
mod hash;
mod parse;
mod permute;
mod report;
mod store;
#[cfg(test)]
mod tests;

use canon::{Canon, Hashing};
use hash::hex;
use parse::{parse_line, DeclKind, Rec_};
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::PathBuf;
use std::time::Instant;
use store::Store;

fn usage() -> ! {
    eprintln!(
        "usage:\n  zstd -dc EXPORT | lcas scan WORKDIR OUTDIR [--cap EXPRS] [--selftest-every N] [--fragments]\n  lcas report OUTDIR [--project PREFIX]... [--library NAMES_FILE]\n  zstd -dc EXPORT | lcas bridges WORKDIR OUTDIR\n  lcas dom OUTDIR [--level name|fold|stmt] [--root NAME] [--top N] [--chain NAME]...\n  lcas fanout OUTDIR [--level L] [--root NAME] [--project PREFIX]... [--library FILE] [--max-nodes N] [--min-frac F] [--max-children N]\n  lcas balance OUTDIR [--project PREFIX]... [--library FILE] [--top N]"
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
                let (mut prefixes, mut top) = (Vec::new(), 30usize);
                let mut it = args[3..].iter();
                while let Some(a) = it.next() {
                    match a.as_str() {
                        "--project" => prefixes.push(it.next().unwrap_or_else(|| usage()).clone()),
                        "--library" => {
                            let n = report::load_library(&PathBuf::from(it.next().unwrap_or_else(|| usage())));
                            eprintln!("library names: {}", n);
                        }
                        "--top" => top = it.next().and_then(|s| s.parse().ok()).unwrap_or_else(|| usage()),
                        _ => usage(),
                    }
                }
                fanout::run_balance(&PathBuf::from(&args[2]), &prefixes, top)
            }
            Some("fanout") => {
                if args.len() < 3 {
                    usage();
                }
                let mut o = fanout::Opts {
                    level: graph::Level::Name,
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
                        "--level" => o.level = graph::Level::parse(&val()).unwrap_or_else(|| usage()),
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
            Some("dom") => {
                if args.len() < 3 {
                    usage();
                }
                let (mut level, mut root, mut top, mut chains) = (graph::Level::Stmt, "riemannHypothesis".to_string(), 40usize, Vec::new());
                let mut it = args[3..].iter();
                while let Some(a) = it.next() {
                    match a.as_str() {
                        "--level" => level = it.next().and_then(|s| graph::Level::parse(s)).unwrap_or_else(|| usage()),
                        "--root" => root = it.next().unwrap_or_else(|| usage()).clone(),
                        "--top" => top = it.next().and_then(|s| s.parse().ok()).unwrap_or_else(|| usage()),
                        "--chain" => chains.push(it.next().unwrap_or_else(|| usage()).clone()),
                        _ => usage(),
                    }
                }
                graph::run(&PathBuf::from(&args[2]), level, &root, top, &chains)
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

fn scan(args: &[String]) {
    let mut pos = Vec::new();
    let mut cap: usize = 1 << 31;
    let mut selftest: usize = 0;
    let mut fragments = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--cap" => cap = it.next().and_then(|s| s.parse().ok()).unwrap_or_else(|| usage()),
            "--selftest-every" => selftest = it.next().and_then(|s| s.parse().ok()).unwrap_or_else(|| usage()),
            "--fragments" => fragments = true,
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

    let mut st = Store::new(work, cap);
    let mut h = Hashing::new();
    let mut refs = graph::Refs::new(work, out, cap);
    let mut targets: Vec<u32> = Vec::new();
    let mut fd = BufWriter::new(File::create(out.join("decls.tsv")).unwrap());
    let mut fc = BufWriter::new(File::create(out.join("clauses.tsv")).unwrap());
    writeln!(fd, "name\tkind\tcontent\tstmt\tkey\tbinders\tnum\tcomps\tclauses\tties\troles").unwrap();
    writeln!(fc, "name\tclause\tkey\tcomps").unwrap();
    let mut ff = if fragments {
        let mut w = BufWriter::new(File::create(out.join("frags.tsv")).unwrap());
        writeln!(w, "name\tkind\tdepth\tkey\tcomps\tvia").unwrap();
        Some(w)
    } else {
        None
    };
    let (mut n_frags, mut n_frag_skipped) = (0u64, 0u64);
    let mut frags = Vec::new();

    let mut rng = permute::Rng::new(0x9E3779B97F4A7C15);
    let (mut n_lines, mut n_decls, mut n_thms, mut n_ties) = (0u64, 0u64, 0u64, 0u64);
    let (mut st_same, mut st_ident, mut st_bad) = (0u64, 0u64, 0u64);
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
        let Rec_::Decl(d) = parse_line(&mut st, &line) else { continue };
        n_decls += 1;
        let content = h.declare(&st, &d);
        {
            let idx = (n_decls - 1) as u32;
            refs.declare(&d.all_names(), idx);
            let mut roots = vec![d.ty];
            roots.extend(d.value);
            roots.extend(d.types.iter().map(|t| t.ty));
            roots.extend(d.ctors.iter().map(|c| c.ty));
            refs.collect(&st, &roots, idx, &mut targets);
            refs.write(idx, &targets);
        }
        let name = st.name(d.name);
        if d.kind != DeclKind::Thm {
            writeln!(fd, "{}\t{}\t{}\t-\t-\t-\t-\t-\t-\t-\t-", name, d.kind.str(), hex(content)).unwrap();
            continue;
        }
        n_thms += 1;
        let (whole, clauses) = h.statement(&st, &d);
        let ties = whole.ties + clauses.iter().map(|c| c.ties).sum::<u32>();
        n_ties += (ties > 0) as u64;
        let roles: Vec<String> = whole.roles.iter().map(|r| r.str()).collect();
        writeln!(
            fd,
            "{}\tthm\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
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
        )
        .unwrap();
        if clauses.is_empty() {
            clause_row(&mut fc, &name, "-", &whole);
        } else {
            for (i, c) in clauses.iter().enumerate() {
                clause_row(&mut fc, &name, &i.to_string(), c);
            }
        }
        if let Some(w) = ff.as_mut() {
            frags.clear();
            n_frag_skipped += h.fragments(&st, &d, 256, &mut frags) as u64;
            for f in &frags {
                let comps: Vec<String> = f.canon.comps.iter().map(|&x| hex(x)).collect();
                let via = if f.via == u32::MAX { "-".to_string() } else { st.name(f.via) };
                writeln!(w, "{}\t{}\t{}\t{}\t{}\t{}", name, f.kind as char, f.depth, hex(f.canon.key), comps.join(","), via).unwrap();
            }
            n_frags += frags.len() as u64;
        }
        if selftest > 0 && n_thms % selftest as u64 == 0 {
            match permute::check(&mut st, &mut h, d.ty, &d.level_params, &mut rng) {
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
    }
    fd.flush().unwrap();
    refs.out.flush().unwrap();
    if let Some(w) = ff.as_mut() {
        w.flush().unwrap();
    }
    fc.flush().unwrap();
    let mut fs = File::create(out.join("scan_stats.txt")).unwrap();
    let stats = format!(
        "edges\t{}\nfragments\t{}\nfragments_skipped_large_context\t{}\nlines\t{}\nexprs\t{}\ndecls\t{}\ntheorems\t{}\ntheorems_with_ties\t{}\nunknown_refs\t{}\nselftest_same\t{}\nselftest_identity\t{}\nselftest_mismatch\t{}\nseconds\t{:.1}\n",
        refs.n_edges, n_frags, n_frag_skipped, n_lines, st.n_exprs, n_decls, n_thms, n_ties, h.unknown_refs, st_same, st_ident, st_bad, t0.elapsed().as_secs_f64()
    );
    fs.write_all(stats.as_bytes()).unwrap();
    eprint!("{}", stats);
    if st_bad > 0 {
        std::process::exit(3);
    }
}
