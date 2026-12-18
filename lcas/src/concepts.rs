//! Concept candidates: sets of hypotheses that recur together.
//!
//! Reads `hyps.tsv` from a scan: one row per hypothesis (an instance or
//! proposition binder) of every theorem, hashed on its own with the binders
//! it mentions numbered locally.
//!
//! For each written project theorem:
//!
//! - hypotheses that another hypothesis of the same theorem mentions are
//!   dropped: `[Field E]` is needed for `[NumberField E]` to typecheck, so it
//!   comes with it and says nothing on its own;
//! - the rest are grouped by the variables they mention (binders that are not
//!   hypotheses). A group is a transaction whose items are (hypothesis hash,
//!   position of the variable in it), so `p.Prime ∧ Odd p` differs from
//!   `p.Prime ∧ Odd q`.
//!
//! Closed frequent item sets over those transactions are the candidates: sets
//! of at least two hypotheses about one variable that appear together in at
//! least `min_theorems` theorems, and that gain no further hypothesis in all
//! of them.
//!
//! Then, to keep what a maintainer would look at:
//!
//! - structure-field projections and generated instances are not theorems
//!   anyone wrote, and are left out;
//! - sets with exactly the same uses (the same hypotheses of the same
//!   theorems, reached through different variables) are one row;
//! - nested sets form a family, named after its best-ranked member;
//! - sets made only of hypotheses common in the library are left out unless
//!   asked for;
//! - rows are ranked by distinct source files, not theorems, since a
//!   `variable` line repeats its hypotheses in every theorem below it;
//! - a set that the fields of an existing structure contain is marked with it.
//!
//! Single hypotheses with a constant or literal argument that recur in many
//! theorems (`HasEnoughRootsOfUnity E 5040`) are reported separately.

use crate::hash::{hex, Hasher, H};
use crate::locate;
use crate::report::{is_generated, is_project};
use rustc_hash::{FxHashMap, FxHashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path;

pub struct Opts {
    pub prefixes: Vec<String>,
    pub min_theorems: usize,
    /// A hypothesis used by at least this many library theorems is marked
    /// as common in the library.
    pub library_common: u32,
    pub top: usize,
    pub include_library: bool,
}

/// One hypothesis about the transaction's variable: its hash and the
/// variable's position among the binders it mentions.
type Item = (H, u32);

pub struct Concept {
    pub items: Vec<u32>,
    /// Transactions (theorem, variable) containing every item.
    pub tids: Vec<u32>,
}

/// Closed item sets of size >= 2 supported by at least `min_support`
/// transactions. `tx` holds sorted item ids. Items below the support are
/// ignored.
pub fn closed_sets(tx: &[Vec<u32>], n_items: usize, min_support: usize) -> Vec<Concept> {
    let mut tids: Vec<Vec<u32>> = vec![Vec::new(); n_items];
    for (t, items) in tx.iter().enumerate() {
        for &i in items {
            tids[i as usize].push(t as u32);
        }
    }
    let mut order: Vec<u32> = (0..n_items as u32).filter(|&i| tids[i as usize].len() >= min_support).collect();
    order.sort_by_key(|&i| (std::cmp::Reverse(tids[i as usize].len()), i));
    let frequent: FxHashSet<u32> = order.iter().copied().collect();

    struct Ctx<'a> {
        tx: &'a [Vec<u32>],
        tids: &'a [Vec<u32>],
        order: &'a [u32],
        frequent: &'a FxHashSet<u32>,
        min_support: usize,
        seen: FxHashSet<Vec<u32>>,
        out: Vec<Concept>,
    }
    // The closure of a transaction set: the frequent items in all of them.
    fn closure(c: &Ctx, ts: &[u32]) -> Vec<u32> {
        let mut s: Vec<u32> = c.tx[ts[0] as usize].iter().copied().filter(|i| c.frequent.contains(i)).collect();
        for &t in &ts[1..] {
            let row = &c.tx[t as usize];
            s.retain(|i| row.binary_search(i).is_ok());
            if s.is_empty() {
                break;
            }
        }
        s
    }
    fn intersect(a: &[u32], b: &[u32]) -> Vec<u32> {
        let (mut i, mut j, mut out) = (0, 0, Vec::new());
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                std::cmp::Ordering::Less => i += 1,
                std::cmp::Ordering::Greater => j += 1,
                std::cmp::Ordering::Equal => {
                    out.push(a[i]);
                    i += 1;
                    j += 1;
                }
            }
        }
        out
    }
    fn dfs(c: &mut Ctx, ts: Vec<u32>, start: usize) {
        let set = closure(c, &ts);
        if !c.seen.insert(set.clone()) {
            return;
        }
        for j in start..c.order.len() {
            let h = c.order[j];
            if set.binary_search(&h).is_ok() {
                continue;
            }
            let nts = intersect(&ts, &c.tids[h as usize]);
            if nts.len() >= c.min_support {
                dfs(c, nts, j + 1);
            }
        }
        if set.len() >= 2 {
            c.out.push(Concept { items: set, tids: ts });
        }
    }
    let mut c = Ctx { tx, tids: &tids, order: &order, frequent: &frequent, min_support, seen: FxHashSet::default(), out: Vec::new() };
    for (j, &h) in order.iter().enumerate() {
        let ts = tids[h as usize].clone();
        dfs(&mut c, ts, j + 1);
    }
    c.out
}


/// Replace `#i` tokens by `names[i]`, then drop arguments that are only an
/// anonymous binder (`_`, mostly instances) and such entries of `‹…›`.
pub fn with_names(text: &str, names: &[String]) -> String {
    let named = substitute(text, names);
    let mut out = String::with_capacity(named.len());
    for (i, part) in named.split(' ').enumerate() {
        let (core, close) = (part.trim_end_matches(')'), &part[part.trim_end_matches(')').len()..]);
        if core == "_" {
            out.push_str(close);
            continue;
        }
        let part = if let Some(inner) = core.strip_prefix('‹').and_then(|x| x.strip_suffix('›')) {
            let kept: Vec<&str> = inner.split(',').filter(|x| *x != "_").collect();
            if kept.is_empty() {
                out.push_str(close);
                continue;
            }
            format!("‹{}›{}", kept.join(","), close)
        } else {
            part.to_string()
        };
        if i > 0 && !out.is_empty() && !out.ends_with('(') {
            out.push(' ');
        }
        out.push_str(&part);
    }
    out
}

fn substitute(text: &str, names: &[String]) -> String {
    let mut out = String::with_capacity(text.len());
    let b = text.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'#' {
            let mut j = i + 1;
            while j < b.len() && b[j].is_ascii_digit() {
                j += 1;
            }
            if j > i + 1 {
                let k: usize = text[i + 1..j].parse().unwrap();
                match names.get(k) {
                    Some(n) => out.push_str(n),
                    None => out.push_str(&text[i..j]),
                }
                i = j;
                continue;
            }
        }
        let c = text[i..].chars().next().unwrap();
        out.push(c);
        i += c.len_utf8();
    }
    out
}

pub fn run(dir: &Path, o: &Opts) {
    struct Hyp {
        idx: u32,
        hash: H,
        refs: Vec<u32>,
        names: Vec<String>,
    }
    let mut text: FxHashMap<H, String> = FxHashMap::default();
    let mut specific: FxHashSet<H> = FxHashSet::default();
    let mut lib_uses: FxHashMap<H, u32> = FxHashMap::default();
    let mut thms: Vec<(String, Vec<Hyp>)> = Vec::new();
    let (mut n_fields, mut n_insts) = (0usize, 0usize);
    let f = File::open(dir.join("hyps.tsv")).expect("hyps.tsv (rerun lcas scan)");
    let mut cur: Option<(String, bool)> = None;
    for line in BufReader::new(f).lines().skip(1) {
        let line = line.unwrap();
        let p: Vec<&str> = line.splitn(9, '\t').collect();
        assert!(p.len() == 9, "hyps.tsv from an older scan; rerun lcas scan");
        let (name, idx, hash, refs, names, spec, origin, t) = (p[0], p[1], p[3], p[4], p[5], p[6], p[7], p[8]);
        let hash = H::from_str_radix(hash, 16).expect("hash");
        if cur.as_ref().is_none_or(|(n, _)| n != name) {
            let mut written = is_project(name, &o.prefixes) && !is_generated(name);
            if written && origin != "-" {
                written = false;
                if origin == "f" {
                    n_fields += 1;
                } else {
                    n_insts += 1;
                }
            }
            if written {
                thms.push((name.to_string(), Vec::new()));
            }
            cur = Some((name.to_string(), written));
        }
        text.entry(hash).or_insert_with(|| t.to_string());
        if spec == "s" {
            specific.insert(hash);
        }
        if cur.as_ref().unwrap().1 {
            let refs = refs.split(',').filter(|s| !s.is_empty()).map(|s| s.parse().unwrap()).collect();
            let names = names.split(',').map(|s| s.to_string()).collect();
            thms.last_mut().unwrap().1.push(Hyp { idx: idx.parse().unwrap(), hash, refs, names });
        } else if !is_project(name, &o.prefixes) {
            *lib_uses.entry(hash).or_default() += 1;
        }
    }
    let common = |h: &H| lib_uses.get(h).copied().unwrap_or(0) >= o.library_common;
    let locs = locate::load(dir);
    let loc = |t: u32| -> String {
        let n = &thms[t as usize].0;
        locs.as_ref().and_then(|m| m.get(n)).cloned().unwrap_or_else(|| "-".into())
    };
    let file_of = |t: u32| -> String {
        let l = loc(t);
        l.rsplit_once(':').map_or(l.clone(), |(f, _)| f.to_string())
    };

    // Structures and the hashes of their fields.
    let mut structs: Vec<(String, usize)> = Vec::new();
    let mut by_field: FxHashMap<H, Vec<u32>> = FxHashMap::default();
    if let Ok(f) = File::open(dir.join("structs.tsv")) {
        for line in BufReader::new(f).lines().skip(1) {
            let line = line.unwrap();
            let p: Vec<&str> = line.split('\t').collect();
            let si = structs.len() as u32;
            let hs: FxHashSet<H> = p[2].split(',').map(|x| H::from_str_radix(x, 16).unwrap()).collect();
            structs.push((p[0].to_string(), hs.len()));
            for h in hs {
                by_field.entry(h).or_default().push(si);
            }
        }
    }

    // Transactions: per theorem and variable, the hypotheses about it.
    let mut ids: FxHashMap<Item, u32> = FxHashMap::default();
    let mut items: Vec<Item> = Vec::new();
    let (mut tx, mut tx_thm): (Vec<Vec<u32>>, Vec<u32>) = (Vec::new(), Vec::new());
    // Per transaction: the variable's binder position, and for each item
    // (sorted by item id) the binder position of its hypothesis.
    let (mut tx_var, mut tx_bind): (Vec<u32>, Vec<Vec<(u32, u32)>>) = (Vec::new(), Vec::new());
    let mut n_hyps = 0usize;
    let mut item_thms: Vec<FxHashSet<u32>> = Vec::new();
    // Single hypotheses: theorems using each.
    let mut single: FxHashMap<H, Vec<(u32, u32)>> = FxHashMap::default();
    for (ti, (_, hs)) in thms.iter().enumerate() {
        n_hyps += hs.len();
        for h in hs {
            if specific.contains(&h.hash) && !common(&h.hash) {
                let v = single.entry(h.hash).or_default();
                if v.last().is_none_or(|x| x.0 != ti as u32) {
                    v.push((ti as u32, h.idx));
                }
            }
        }
        let hyp_idx: FxHashSet<u32> = hs.iter().map(|h| h.idx).collect();
        let used: FxHashSet<u32> = hs.iter().flat_map(|h| h.refs.iter().copied()).collect();
        let mut by_var: FxHashMap<u32, Vec<(u32, u32)>> = FxHashMap::default();
        for h in hs.iter().filter(|h| !used.contains(&h.idx)) {
            for (pos, &r) in h.refs.iter().enumerate() {
                if hyp_idx.contains(&r) {
                    continue;
                }
                let it = (h.hash, pos as u32);
                let id = *ids.entry(it).or_insert_with(|| {
                    items.push(it);
                    items.len() as u32 - 1
                });
                by_var.entry(r).or_default().push((id, h.idx));
            }
        }
        let mut vars: Vec<_> = by_var.into_iter().collect();
        vars.sort_by_key(|(v, _)| *v);
        for (var, mut b) in vars {
            b.sort_unstable();
            b.dedup_by_key(|x| x.0);
            let t: Vec<u32> = b.iter().map(|x| x.0).collect();
            item_thms.resize_with(items.len(), FxHashSet::default);
            for &i in &t {
                item_thms[i as usize].insert(ti as u32);
            }
            if t.len() >= 2 {
                tx.push(t);
                tx_thm.push(ti as u32);
                tx_var.push(var);
                tx_bind.push(b);
            }
        }
    }
    eprintln!(
        "written project theorems with hypotheses {} (left out: {} structure fields, {} generated instances), hypotheses {}, (theorem, variable) groups {}",
        thms.len(),
        n_fields,
        n_insts,
        n_hyps,
        tx.len()
    );
    let hyp_of = |t: u32, idx: u32| thms[t as usize].1.iter().find(|h| h.idx == idx).expect("hypothesis of its theorem");

    let concepts = closed_sets(&tx, items.len(), o.min_theorems);

    struct Row {
        fp: H,
        theorems: usize,
        files: usize,
        top_file: f64,
        size: usize,
        implied: f64,
        lib: usize,
        variable: String,
        hyps: String,
        named_by: String,
        sample: String,
        items: Vec<u32>,
        /// Items in display order, and the transactions.
        order: Vec<u32>,
        tids: Vec<u32>,
        /// The uses: (theorem, sorted hypothesis binders).
        uses: Vec<(u32, Vec<u32>)>,
        family: H,
        variants: usize,
    }
    let mut rows: Vec<Row> = Vec::new();
    for c in &concepts {
        let mut names: Vec<u32> = c.tids.iter().map(|&t| tx_thm[t as usize]).collect();
        names.sort_unstable();
        names.dedup();
        if names.len() < o.min_theorems {
            continue;
        }
        let lib = c.items.iter().filter(|&&i| common(&items[i as usize].0)).count();
        if lib == c.items.len() && !o.include_library {
            continue;
        }
        let mut its: Vec<u32> = c.items.clone();
        its.sort_by_key(|&i| (std::cmp::Reverse(item_thms[i as usize].len()), items[i as usize]));
        // The rarest hypothesis, and how often it comes with all the others.
        let rarest = *its.last().unwrap();
        let mut keyed: Vec<Item> = c.items.iter().map(|&i| items[i as usize]).collect();
        keyed.sort_unstable();
        let mut hh = Hasher::new(b"concept");
        for &(h, p) in &keyed {
            hh.h(h).u32(p);
        }
        // Files.
        let mut per_file: FxHashMap<String, usize> = FxHashMap::default();
        for &t in &names {
            *per_file.entry(file_of(t)).or_default() += 1;
        }
        let top = per_file.values().copied().max().unwrap_or(0);
        // Uses, and the rendering from the first one.
        let mut uses: Vec<(u32, Vec<u32>)> = c
            .tids
            .iter()
            .map(|&t| {
                let mut b: Vec<u32> = tx_bind[t as usize].iter().filter(|x| c.items.binary_search(&x.0).is_ok()).map(|x| x.1).collect();
                b.sort_unstable();
                (tx_thm[t as usize], b)
            })
            .collect();
        uses.sort();
        uses.dedup();
        let t0 = c.tids[0];
        let b0 = &tx_bind[t0 as usize];
        let th0 = tx_thm[t0 as usize];
        let render = |i: u32| {
            let (h, _) = items[i as usize];
            let idx = b0[b0.binary_search_by_key(&i, |x| x.0).unwrap()].1;
            let mut s = with_names(&text[&h], &hyp_of(th0, idx).names);
            if common(&h) {
                s.push_str(" [lib]");
            }
            s
        };
        let (h0, p0) = items[its[0] as usize];
        let _ = h0;
        let first = hyp_of(th0, b0[b0.binary_search_by_key(&its[0], |x| x.0).unwrap()].1);
        let variable = first.names.get(p0 as usize).cloned().unwrap_or_else(|| "?".into());
        // Structures whose fields contain every hypothesis.
        let mut named: Option<Vec<u32>> = None;
        for &i in &c.items {
            let s: Vec<u32> = by_field.get(&items[i as usize].0).cloned().unwrap_or_default();
            named = Some(match named {
                None => s,
                Some(prev) => prev.into_iter().filter(|x| s.contains(x)).collect(),
            });
        }
        let mut named = named.unwrap_or_default();
        named.sort_by_key(|&si| (structs[si as usize].1, structs[si as usize].0.clone()));
        rows.push(Row {
            fp: hh.done(),
            theorems: names.len(),
            files: per_file.len(),
            top_file: top as f64 / names.len() as f64,
            size: its.len(),
            implied: names.len() as f64 / item_thms[rarest as usize].len() as f64,
            lib,
            variable,
            hyps: its.iter().map(|&i| render(i)).collect::<Vec<_>>().join(" ; "),
            named_by: named.iter().take(3).map(|&si| structs[si as usize].0.as_str()).collect::<Vec<_>>().join(" "),
            sample: names.iter().take(3).map(|&t| thms[t as usize].0.as_str()).collect::<Vec<_>>().join(" "),
            items: c.items.clone(),
            order: its,
            tids: c.tids.clone(),
            uses,
            family: 0,
            variants: 1,
        });
    }
    // Rank: distinct files, then hypotheses a name would replace.
    rows.sort_by(|a, b| {
        (b.files * (b.size - 1)).cmp(&(a.files * (a.size - 1))).then((b.theorems * (b.size - 1)).cmp(&(a.theorems * (a.size - 1)))).then(a.fp.cmp(&b.fp))
    });
    // One row per set of uses; families of nested sets (by hypothesis hash).
    let mut kept: Vec<Row> = Vec::new();
    let mut seen_uses: FxHashMap<Vec<(u32, Vec<u32>)>, usize> = FxHashMap::default();
    for mut r in rows {
        if let Some(&k) = seen_uses.get(&r.uses) {
            kept[k].variants += 1;
            continue;
        }
        let hs: FxHashSet<H> = r.items.iter().map(|&i| items[i as usize].0).collect();
        r.family = r.fp;
        for k in &kept {
            let ks: FxHashSet<H> = k.items.iter().map(|&i| items[i as usize].0).collect();
            if hs.is_subset(&ks) || ks.is_subset(&hs) {
                r.family = k.family;
                break;
            }
        }
        seen_uses.insert(r.uses.clone(), kept.len());
        kept.push(r);
    }
    let rows = kept;

    let mut w = BufWriter::new(File::create(dir.join("concepts.tsv")).unwrap());
    writeln!(w, "fingerprint\tfamily\tfiles\ttop_file\ttheorems\tsize\timplied\tlibrary_common\tvariants\tvariable\thypotheses\tnamed_by\tsample").unwrap();
    for r in &rows {
        writeln!(
            w,
            "{}\t{}\t{}\t{:.2}\t{}\t{}\t{:.2}\t{}\t{}\t{}\t{}\t{}\t{}",
            hex(r.fp),
            hex(r.family),
            r.files,
            r.top_file,
            r.theorems,
            r.size,
            r.implied,
            r.lib,
            r.variants,
            r.variable,
            r.hyps.replace('\t', " "),
            if r.named_by.is_empty() { "-" } else { &r.named_by },
            r.sample
        )
        .unwrap();
    }
    w.flush().unwrap();

    // Every use: the theorem, where it is, the variable, and the hypotheses'
    // binders in the order of the `hypotheses` column (leading binders,
    // from 0).
    let mut w = BufWriter::new(File::create(dir.join("concept_uses.tsv")).unwrap());
    writeln!(w, "fingerprint\ttheorem\tlocation\tvariable\thypotheses").unwrap();
    let mut n_uses = 0usize;
    for r in &rows {
        for &t in &r.tids {
            let b = &tx_bind[t as usize];
            let pos: Vec<String> = r
                .order
                .iter()
                .map(|i| b[b.binary_search_by_key(i, |x| x.0).expect("item in its transaction")].1.to_string())
                .collect();
            let th = tx_thm[t as usize];
            writeln!(w, "{}\t{}\t{}\t{}\t{}", hex(r.fp), thms[th as usize].0, loc(th), tx_var[t as usize], pos.join(",")).unwrap();
            n_uses += 1;
        }
    }
    w.flush().unwrap();

    // Recurring single assumptions.
    struct One {
        hash: H,
        theorems: usize,
        files: usize,
        text: String,
        sample: String,
    }
    let mut ones: Vec<One> = Vec::new();
    for (h, v) in &single {
        if v.len() < o.min_theorems {
            continue;
        }
        let files: FxHashSet<String> = v.iter().map(|&(t, _)| file_of(t)).collect();
        if files.len() < 2 {
            continue;
        }
        let (t0, i0) = v[0];
        ones.push(One {
            hash: *h,
            theorems: v.len(),
            files: files.len(),
            text: with_names(&text[h], &hyp_of(t0, i0).names),
            sample: v.iter().take(3).map(|&(t, _)| loc(t)).collect::<Vec<_>>().join(" "),
        });
    }
    ones.sort_by(|a, b| b.files.cmp(&a.files).then(b.theorems.cmp(&a.theorems)).then(a.hash.cmp(&b.hash)));
    let mut w = BufWriter::new(File::create(dir.join("recurring.tsv")).unwrap());
    writeln!(w, "hash\tfiles\ttheorems\thypothesis\tsample").unwrap();
    for x in &ones {
        writeln!(w, "{}\t{}\t{}\t{}\t{}", hex(x.hash), x.files, x.theorems, x.text, x.sample).unwrap();
    }
    w.flush().unwrap();

    if locs.is_none() {
        println!("no locations.tsv (run lcas locate): file counts are unknown");
    }
    println!(
        "candidate concepts (>= {} theorems{}): {} in {} families (concepts.tsv), {} uses (concept_uses.tsv)",
        o.min_theorems,
        if o.include_library { "" } else { ", not all library-common" },
        rows.len(),
        rows.iter().map(|r| r.family).collect::<FxHashSet<_>>().len(),
        n_uses
    );
    println!("  already contained in a structure's fields: {}", rows.iter().filter(|r| !r.named_by.is_empty()).count());
    println!();
    println!("{:>5} {:>8} {:>8} {:>4}  hypotheses about one variable; best of each family", "files", "top_file", "theorems", "size");
    let mut shown: FxHashSet<H> = FxHashSet::default();
    for r in &rows {
        if shown.len() >= o.top {
            break;
        }
        if !shown.insert(r.family) {
            continue;
        }
        let mut h = format!("[{}] {}", r.variable, r.hyps);
        if !r.named_by.is_empty() {
            h.push_str(&format!("  (in {})", r.named_by));
        }
        if h.chars().count() > 150 {
            h = h.chars().take(150).collect::<String>() + "…";
        }
        println!("{:>5} {:>8.2} {:>8} {:>4}  {}", r.files, r.top_file, r.theorems, r.size, h);
    }
    println!();
    println!("recurring single assumptions with a constant or literal (recurring.tsv): {}", ones.len());
    for x in ones.iter().take(o.top.min(15)) {
        println!("{:>5} {:>8}  {}", x.files, x.theorems, x.text.chars().take(120).collect::<String>());
    }
}
