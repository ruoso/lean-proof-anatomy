//! Duplicate and subsumption report over the scan output.
//!
//! L0 groups: theorems with the same content hash (same statement up to
//! names of constants, binder names and binder info).
//! L1 groups: theorems with the same canonical statement (additionally up to
//! the order of the leading binders).
//! Clause subsumption: clauses with the same key (conclusion and numbered
//! variable types) where one's component multiset is contained in the
//! other's, i.e. one is the other with extra hypotheses or variables.
//!
//! Every name is classified as project or library (by namespace prefix) and
//! as written or generated (by the compiler: `_simp_`, `_proof_`, ...), and
//! the summary is broken down by that, since generated restatements dominate
//! the raw counts and are not refactoring targets.

use crate::hash::H;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path;

/// Multiset inclusion of sorted lists.
pub fn subset(a: &[H], b: &[H]) -> bool {
    if a.len() > b.len() {
        return false;
    }
    let mut j = 0;
    for &x in a {
        while j < b.len() && b[j] < x {
            j += 1;
        }
        if j == b.len() || b[j] != x {
            return false;
        }
        j += 1;
    }
    true
}

/// Name components produced by the compiler rather than written by a person.
/// Lean's generated components start with `_` (`_simp_1`, `_proof_2`,
/// `_abel_1_1`, `_auxLemma`, `_@`, `_hyg`, `_unfold`, ...); a few others are
/// recognised by shape (`proof_3`, `match_1`, `eq_2`, `eq_def`, ...).
pub fn is_generated(name: &str) -> bool {
    unprivate(name).split('.').any(|c| {
        let digits_after = |p: &str| c.strip_prefix(p).is_some_and(|r| !r.is_empty() && r.chars().all(|x| x.is_ascii_digit() || x == '_'));
        c.starts_with('_')
            || digits_after("proof_")
            || digits_after("match_")
            || digits_after("eq_")
            || c == "eq_def"
            || c == "congr_simp"
            || c == "injEq"
            || c == "sizeOf_spec"
    })
}

/// The user-facing part of a name: `_private.<Module>.0.<name>` -> `<name>`.
pub fn unprivate(name: &str) -> &str {
    if let Some(rest) = name.strip_prefix("_private.") {
        if let Some(p) = rest.find(".0.") {
            return &rest[p + 3..];
        }
    }
    name
}

// Exact library names (`--library FILE`). When set, every other name is
// project code and the prefixes are ignored.
thread_local! {
    pub static LIBRARY: RefCell<Option<FxHashSet<String>>> = const { RefCell::new(None) };
}

pub fn set_library(set: FxHashSet<String>) {
    LIBRARY.with(|l| *l.borrow_mut() = Some(set));
}

pub fn load_library(path: &Path) -> usize {
    let set: FxHashSet<String> = BufReader::new(File::open(path).expect("library file")).lines().map(|l| l.unwrap()).filter(|l| !l.is_empty()).collect();
    let n = set.len();
    set_library(set);
    n
}

pub fn is_project(name: &str, prefixes: &[String]) -> bool {
    if let Some(r) = LIBRARY.with(|l| l.borrow().as_ref().map(|lib| !lib.contains(name) && !lib.contains(unprivate(name)))) {
        return r;
    }
    let n = unprivate(name);
    prefixes.iter().any(|p| n.starts_with(p.as_str()))
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Class {
    pub project: bool,
    pub written: bool,
}
impl Class {
    pub fn of(name: &str, prefixes: &[String]) -> Class {
        Class { project: is_project(name, prefixes), written: !is_generated(name) }
    }
    fn tag(self) -> &'static str {
        match (self.project, self.written) {
            (true, true) => "P",
            (true, false) => "p",
            (false, true) => "L",
            (false, false) => "l",
        }
    }
}

pub struct Bucket {
    /// For each class, the preferred strictly-included class: one marked
    /// preferred if any, then fewest components, then lowest index.
    pub general: Vec<Option<usize>>,
    /// For each class, how many classes strictly subsume it.
    pub n_general: Vec<u32>,
    /// Pairs of classes of equal size that differ in exactly one component.
    pub near: Vec<(usize, usize)>,
}

/// Relations among the distinct component lists of one key bucket.
pub fn analyze_bucket(classes: &[Vec<H>], preferred: &[bool], near_cap: usize) -> Bucket {
    let k = classes.len();
    let mut general = vec![None; k];
    let mut n_general = vec![0u32; k];
    let rank = |a: usize| (!preferred[a], classes[a].len(), a);
    let consider = |b: usize, a: usize, general: &mut Vec<Option<usize>>, n_general: &mut Vec<u32>| {
        if a != b && classes[a].len() < classes[b].len() && subset(&classes[a], &classes[b]) {
            n_general[b] += 1;
            if general[b].is_none_or(|g| rank(a) < rank(g)) {
                general[b] = Some(a);
            }
        }
    };
    if k <= 4000 {
        for b in 0..k {
            for a in 0..k {
                consider(b, a, &mut general, &mut n_general);
            }
        }
    } else {
        // Inverted index: a candidate's distinct components must all occur in b.
        let distinct: Vec<Vec<H>> = classes
            .iter()
            .map(|c| {
                let mut d = c.clone();
                d.dedup();
                d
            })
            .collect();
        let mut post: FxHashMap<H, Vec<usize>> = FxHashMap::default();
        let mut empty = Vec::new();
        for (i, d) in distinct.iter().enumerate() {
            if d.is_empty() {
                empty.push(i);
            }
            for &x in d {
                post.entry(x).or_default().push(i);
            }
        }
        let mut cnt: FxHashMap<usize, usize> = FxHashMap::default();
        for b in 0..k {
            cnt.clear();
            for x in &distinct[b] {
                for &a in &post[x] {
                    *cnt.entry(a).or_default() += 1;
                }
            }
            let cands: Vec<usize> =
                cnt.iter().filter(|&(&a, &c)| c == distinct[a].len()).map(|(&a, _)| a).chain(empty.iter().copied()).collect();
            for a in cands {
                consider(b, a, &mut general, &mut n_general);
            }
        }
    }
    // Near pairs: same size, differ in one component.
    let mut sig: FxHashMap<(usize, Vec<H>), Vec<usize>> = FxHashMap::default();
    for (i, c) in classes.iter().enumerate() {
        for j in 0..c.len() {
            if j > 0 && c[j] == c[j - 1] {
                continue;
            }
            let mut r = c.clone();
            r.remove(j);
            sig.entry((c.len(), r)).or_default().push(i);
        }
    }
    let mut near = Vec::new();
    for (_, v) in sig {
        let lim = v.len().min(near_cap);
        for x in 0..lim {
            for y in x + 1..lim {
                near.push((v[x].min(v[y]), v[x].max(v[y])));
            }
        }
    }
    near.sort();
    near.dedup();
    Bucket { general, n_general, near }
}

fn parse_h(s: &str) -> H {
    u128::from_str_radix(s, 16).expect("hash")
}

/// Names sorted project-written first, each tagged with its class.
fn tagged(names: &[String], prefixes: &[String]) -> (usize, String) {
    let mut v: Vec<(u8, &String, Class)> = names
        .iter()
        .map(|n| {
            let c = Class::of(n, prefixes);
            let order = match (c.project, c.written) {
                (true, true) => 0,
                (false, true) => 1,
                (true, false) => 2,
                (false, false) => 3,
            };
            (order, n, c)
        })
        .collect();
    v.sort();
    let pw = v.iter().filter(|x| x.0 == 0).count();
    (pw, v.iter().map(|(_, n, c)| format!("{}:{}", c.tag(), n)).collect::<Vec<_>>().join(" "))
}

pub fn run(dir: &Path, prefixes: &[String]) {
    let mut out = BufWriter::new(File::create(dir.join("report.txt")).unwrap());
    macro_rules! say {
        ($($t:tt)*) => {{ let s = format!($($t)*); println!("{}", s); writeln!(out, "{}", s).unwrap(); }};
    }
    say!("project prefixes: {:?}   (tags: P project-written, p project-generated, L library-written, l library-generated)", prefixes);

    // ---- statement-level groups ----
    let mut l0: FxHashMap<H, Vec<String>> = FxHashMap::default();
    let mut l1: FxHashMap<H, Vec<(String, H)>> = FxHashMap::default();
    let (mut n_thm, mut n_ties, mut n_pw) = (0usize, 0usize, 0usize);
    for line in BufReader::new(File::open(dir.join("decls.tsv")).unwrap()).lines().skip(1) {
        let line = line.unwrap();
        let f: Vec<&str> = line.split('\t').collect();
        if f[1] != "thm" {
            continue;
        }
        n_thm += 1;
        let c = Class::of(f[0], prefixes);
        n_pw += (c.project && c.written) as usize;
        let (ch, sh) = (parse_h(f[2]), parse_h(f[3]));
        n_ties += (f[9] != "0") as usize;
        l0.entry(ch).or_default().push(f[0].to_string());
        l1.entry(sh).or_default().push((f[0].to_string(), ch));
    }
    let pw = |n: &str| {
        let c = Class::of(n, prefixes);
        c.project && c.written
    };
    let written = |n: &str| !is_generated(n);

    // For each project-written theorem: does it duplicate another
    // project-written one, or only a library-written one?
    let stats = |groups: Vec<Vec<&str>>| -> (usize, usize, usize, usize) {
        let (mut g, mut red, mut dup_p, mut dup_l) = (0, 0, 0, 0);
        for names in groups {
            if names.len() < 2 {
                continue;
            }
            g += 1;
            red += names.len() - 1;
            let np = names.iter().filter(|n| pw(n)).count();
            let nl = names.iter().filter(|n| !is_project(n, prefixes) && written(n)).count();
            if np >= 2 {
                dup_p += np;
            } else if np == 1 && nl >= 1 {
                dup_l += 1;
            }
        }
        (g, red, dup_p, dup_l)
    };
    let (g0, x0, p0, q0) = stats(l0.values().map(|v| v.iter().map(|s| s.as_str()).collect()).collect());
    let (g1, x1, p1, q1) = stats(l1.values().map(|v| v.iter().map(|s| s.0.as_str()).collect()).collect());
    say!("theorems                       {:>9}  ({} project-written)", n_thm, n_pw);
    say!("  needing a tie-break          {:>9}", n_ties);
    say!("  L0 content: {} distinct, {} groups, {} redundant", l0.len(), g0, x0);
    say!("    project-written theorems sharing a statement with another project-written one   {:>7}", p0);
    say!("    project-written theorems restating a library-written one                         {:>7}", q0);
    say!("  L1 statement: {} distinct, {} groups, {} redundant ({} more than L0)", l1.len(), g1, x1, x1 - x0);
    say!("    project-written theorems sharing a statement with another project-written one   {:>7}  (+{})", p1, p1 - p0);
    say!("    project-written theorems restating a library-written one                         {:>7}  (+{})", q1, q1 as i64 - q0 as i64);

    let write_groups = |file: &str, groups: Vec<(H, usize, Vec<String>)>| {
        let mut w = BufWriter::new(File::create(dir.join(file)).unwrap());
        writeln!(w, "hash\tsize\tproject_written\tl0_classes\tnames").unwrap();
        let mut rows: Vec<(usize, usize, H, usize, String)> = groups
            .into_iter()
            .filter(|g| g.2.len() > 1)
            .map(|(h, l0c, names)| {
                let (np, t) = tagged(&names, prefixes);
                (np, names.len(), h, l0c, t)
            })
            .collect();
        rows.sort_by(|a, b| (b.0, b.1, a.2).cmp(&(a.0, a.1, b.2)));
        for (np, n, h, l0c, t) in rows {
            writeln!(w, "{:032x}\t{}\t{}\t{}\t{}", h, n, np, l0c, t).unwrap();
        }
    };
    write_groups("l0_groups.tsv", l0.iter().map(|(h, v)| (*h, 1, v.clone())).collect());
    write_groups(
        "l1_groups.tsv",
        l1.iter()
            .map(|(h, v)| {
                let mut c: Vec<H> = v.iter().map(|x| x.1).collect();
                c.sort();
                c.dedup();
                (*h, c.len(), v.iter().map(|x| x.0.clone()).collect())
            })
            .filter(|g| g.1 > 1)
            .collect(),
    );

    // Whole-statement pairs for bridges: every member of an L1 group against
    // its representative (a written name if there is one).
    let mut wp = BufWriter::new(File::create(dir.join("pairs.tsv")).unwrap());
    writeln!(wp, "weaker\tstronger\trelation").unwrap();
    let mut n_pairs_eq = 0usize;
    for v in l1.values().filter(|v| v.len() > 1) {
        let mut ns: Vec<&str> = v.iter().map(|x| x.0.as_str()).collect();
        ns.sort_by_key(|n| (is_generated(n), *n));
        for n in &ns[1..] {
            writeln!(wp, "{}\t{}\teq", n, ns[0]).unwrap();
            n_pairs_eq += 1;
        }
    }
    let mut n_pairs_sub = 0usize;

    // ---- clause subsumption ----
    let mut names: Vec<String> = Vec::new();
    let mut buckets: FxHashMap<H, FxHashMap<Vec<H>, Vec<u32>>> = FxHashMap::default();
    for line in BufReader::new(File::open(dir.join("clauses.tsv")).unwrap()).lines().skip(1) {
        let line = line.unwrap();
        let f: Vec<&str> = line.split('\t').collect();
        let comps: Vec<H> = if f[3].is_empty() { vec![] } else { f[3].split(',').map(parse_h).collect() };
        let id = names.len() as u32;
        names.push(if f[1] == "-" { f[0].to_string() } else { format!("{}#{}", f[0], f[1]) });
        buckets.entry(parse_h(f[2])).or_default().entry(comps).or_default().push(id);
    }
    let base = |s: &str| s.split('#').next().unwrap().to_string();
    let pick = |ids: &[u32], want: &dyn Fn(&str) -> bool| -> Option<u32> { ids.iter().copied().find(|&i| want(&base(&names[i as usize]))) };

    let mut w = BufWriter::new(File::create(dir.join("subsumed.tsv")).unwrap());
    writeln!(w, "weaker\textra_components\tsubsumers\tsubsumer\tweaker_class_size").unwrap();
    let mut wn = BufWriter::new(File::create(dir.join("near.tsv")).unwrap());
    writeln!(wn, "a\tb\tcomponents").unwrap();
    let (mut n_sub, mut n_sub_pw, mut n_sub_pw_by_w, mut n_near, mut n_near_pw) = (0usize, 0usize, 0usize, 0usize, 0usize);
    let mut extra_hist: FxHashMap<usize, usize> = FxHashMap::default();
    for (_, m) in buckets.iter() {
        if m.len() < 2 {
            continue;
        }
        let mut classes: Vec<(&Vec<H>, &Vec<u32>)> = m.iter().collect();
        classes.sort();
        let lists: Vec<Vec<H>> = classes.iter().map(|c| c.0.clone()).collect();
        let preferred: Vec<bool> = classes.iter().map(|c| pick(c.1, &|n| written(n)).is_some()).collect();
        let r = analyze_bucket(&lists, &preferred, 50);
        for (b, g) in r.general.iter().enumerate() {
            let Some(a) = *g else { continue };
            n_sub += 1;
            // Report each project-written weaker clause (or the class
            // representative if there is none).
            let weak = pick(classes[b].1, &|n| pw(n));
            let strong = pick(classes[a].1, &|n| written(n)).unwrap_or(classes[a].1[0]);
            let extra = lists[b].len() - lists[a].len();
            if weak.is_some() {
                n_sub_pw += 1;
                n_sub_pw_by_w += written(&base(&names[strong as usize])) as usize;
                *extra_hist.entry(extra.min(5)).or_default() += 1;
            }
            let wk = weak.unwrap_or(classes[b].1[0]);
            let (_, wt) = tagged(&[base(&names[wk as usize])], prefixes);
            let (_, stt) = tagged(&[base(&names[strong as usize])], prefixes);
            let suffix = |i: u32| names[i as usize].split_once('#').map(|x| format!("#{}", x.1)).unwrap_or_default();
            writeln!(w, "{}{}\t{}\t{}\t{}{}\t{}", wt, suffix(wk), extra, r.n_general[b], stt, suffix(strong), classes[b].1.len()).unwrap();
            // Bridges cover whole statements only (no conjunct splitting).
            let sname = &names[strong as usize];
            if !sname.contains('#') {
                for &i in classes[b].1 {
                    if !names[i as usize].contains('#') {
                        writeln!(wp, "{}\t{}\tsub", names[i as usize], sname).unwrap();
                        n_pairs_sub += 1;
                    }
                }
            }
        }
        for &(a, b) in &r.near {
            n_near += 1;
            let (x, y) = (pick(classes[a].1, &|n| pw(n)), pick(classes[b].1, &|n| pw(n)));
            if let (Some(x), Some(y)) = (x, y) {
                n_near_pw += 1;
                writeln!(wn, "{}\t{}\t{}", names[x as usize], names[y as usize], lists[a].len()).unwrap();
            }
        }
    }
    say!("bridge pairs: {} equal-statement, {} subsumption (pairs.tsv)", n_pairs_eq, n_pairs_sub);
    say!("clauses                        {:>9}", names.len());
    say!("  subsumed clause classes      {:>9}", n_sub);
    say!("    project-written weaker     {:>9}  ({} have a written subsumer)", n_sub_pw, n_sub_pw_by_w);
    let mut h: Vec<_> = extra_hist.into_iter().collect();
    h.sort();
    for (k, v) in h {
        say!("      extra components {}{}     {:>9}", k, if k == 5 { "+" } else { " " }, v);
    }
    say!("  near pairs (one component differs)  {} total, {} between project-written clauses (near.tsv)", n_near, n_near_pw);

    // ---- proof fragments (scan --fragments) ----
    let Ok(ff) = File::open(dir.join("frags.tsv")) else { return };
    let mut wl = BufWriter::new(File::create(dir.join("frag_lemma.tsv")).unwrap());
    writeln!(wl, "decl\tkind\tdepth\tlemma\tlemma_components\tfragment_components").unwrap();
    let (mut n_frag, mut n_frag_pw, mut n_frag_lemma) = (0usize, 0usize, 0usize);
    // key -> (fragments, distinct project-written decls)
    let mut per_key: FxHashMap<H, (usize, Vec<String>)> = FxHashMap::default();
    for line in BufReader::new(ff).lines().skip(1) {
        let line = line.unwrap();
        let f: Vec<&str> = line.split('\t').collect();
        n_frag += 1;
        if !pw(f[0]) {
            continue;
        }
        n_frag_pw += 1;
        let key = parse_h(f[3]);
        let comps: Vec<H> = if f[4].is_empty() { vec![] } else { f[4].split(',').map(parse_h).collect() };
        let e = per_key.entry(key).or_default();
        e.0 += 1;
        if e.1.last().map(|s| s.as_str()) != Some(f[0]) {
            e.1.push(f[0].to_string());
        }
        // Most general written theorem clause proving it from the context.
        let Some(m) = buckets.get(&key) else { continue };
        let mut best: Option<(usize, u32)> = None;
        for (cl, ids) in m.iter().take(5000) {
            if cl.len() <= comps.len() && best.is_none_or(|b| cl.len() < b.0) && subset(cl, &comps) {
                let own = |n: &str| base(n) == f[0] || base(n).starts_with(&format!("{}.", f[0]));
                let cites = |n: &str| f.get(5).is_some_and(|v| *v == base(n));
                if let Some(i) = ids.iter().copied().find(|&i| written(&base(&names[i as usize])) && !own(&names[i as usize]) && !cites(&names[i as usize])) {
                    best = Some((cl.len(), i));
                }
            }
        }
        if let Some((nc, i)) = best {
            n_frag_lemma += 1;
            let (_, lt) = tagged(&[base(&names[i as usize])], prefixes);
            let sfx = names[i as usize].split_once('#').map(|x| format!("#{}", x.1)).unwrap_or_default();
            writeln!(wl, "{}\t{}\t{}\t{}{}\t{}\t{}", f[0], f[1], f[2], lt, sfx, nc, comps.len()).unwrap();
        }
    }
    let mut wr = BufWriter::new(File::create(dir.join("frag_repeated.tsv")).unwrap());
    writeln!(wr, "key\tdecls\tfragments\tlemma_exists\tsample_decls").unwrap();
    let mut rows: Vec<(usize, usize, H, bool, String)> = per_key
        .iter()
        .filter(|(_, v)| v.1.len() >= 2)
        .map(|(k, v)| {
            let mut ds = v.1.clone();
            ds.sort();
            ds.dedup();
            let lemma = buckets.get(k).is_some_and(|m| m.values().flatten().any(|&i| written(&base(&names[i as usize]))));
            (ds.len(), v.0, *k, lemma, ds.iter().take(6).cloned().collect::<Vec<_>>().join(" "))
        })
        .collect();
    rows.sort_by(|a, b| (b.0, b.1, a.2).cmp(&(a.0, a.1, b.2)));
    let n_rep = rows.len();
    let n_rep_nolemma = rows.iter().filter(|r| !r.3).count();
    let n_rep5 = rows.iter().filter(|r| r.0 >= 5 && !r.3).count();
    for (nd, nf, k, lemma, sample) in rows {
        writeln!(wr, "{:032x}\t{}\t{}\t{}\t{}", k, nd, nf, lemma, sample).unwrap();
    }
    say!("proof fragments (have/let claims) {:>9}  ({} in project-written proofs)", n_frag, n_frag_pw);
    say!("  provable directly by an existing written lemma   {:>7}  (frag_lemma.tsv)", n_frag_lemma);
    say!("  claims proved inline in 2+ project-written decls {:>7}  ({} with no lemma of that statement; {} of those in 5+ decls) (frag_repeated.tsv)", n_rep, n_rep_nolemma, n_rep5);
}
