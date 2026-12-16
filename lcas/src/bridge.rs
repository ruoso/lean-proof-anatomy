//! Bridges: for a pair (weaker B, stronger A) whose canonical forms say B
//! follows from A by reordering arguments and ignoring extra hypotheses,
//! build the proof term
//!
//! ```text
//! fun (b₀ : B₀) … (bₙ : Bₙ) => @A b_{σ(0)} … b_{σ(m)}
//! ```
//!
//! as lean4export NDJSON records, so that an independent kernel can check it
//! against the export. Before emitting, each bridge is checked structurally:
//! with A's binders replaced by the mapped B binders, every A binder type and
//! A's conclusion must be syntactically identical to the corresponding B
//! binder type and B's conclusion. Syntactic identity is accepted by any
//! kernel, so a structurally verified bridge is well typed.

use crate::canon::{Canon, Hashing, Role, Tok};
use crate::hash::H;
use crate::parse::{parse_line, DeclKind, Rec_};
use crate::store::Store;
use rustc_hash::FxHashMap;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path;

pub struct Side {
    pub name: u32,
    pub ty: u32,
    pub lps: Vec<u32>,
}

/// Map each binder position of A to a binder position of B, from their
/// canonical roles. Requires equal keys and A's components ⊆ B's.
pub fn map_positions(a: &Canon, b: &Canon) -> Option<Vec<usize>> {
    if a.key != b.key {
        return None;
    }
    // Component correspondence: equal hashes, in sorted order.
    let mut used = vec![false; b.comps.len()];
    let mut cmap = Vec::with_capacity(a.comps.len());
    for &ha in &a.comps {
        let j = (0..b.comps.len()).find(|&j| !used[j] && b.comps[j] == ha)?;
        used[j] = true;
        cmap.push(j as u32);
    }
    let mut at: FxHashMap<Role, usize> = FxHashMap::default();
    for (p, &r) in b.roles.iter().enumerate() {
        at.insert(r, p);
    }
    a.roles
        .iter()
        .map(|&r| {
            let t = match r {
                Role::Num(i) => Role::Num(i),
                Role::Loc { comp, idx } => Role::Loc { comp: cmap[comp as usize], idx },
                Role::Root { comp, rank } => Role::Root { comp: cmap[comp as usize], rank },
            };
            at.get(&t).copied()
        })
        .collect()
}

/// Structural check of a mapping (see module docs).
pub fn verify(st: &Store, h: &mut Hashing, a: &Side, b: &Side, map: &[usize]) -> bool {
    if a.lps.len() != b.lps.len() {
        return false;
    }
    h.set_context_pub(&b.lps);
    let (tb, cb) = h.telescope(st, b.ty);
    let tok_b: Vec<Tok> = (0..tb.len()).map(|p| Tok::Num(p as u32)).collect();
    let hb_types: Vec<H> = (0..tb.len()).map(|p| h.hash_tokens(st, tb[p], p, &tok_b)).collect();
    let hb_concl = h.hash_tokens(st, cb, tb.len(), &tok_b);

    h.set_context_pub(&a.lps);
    let (ta, ca) = h.telescope(st, a.ty);
    if ta.len() != map.len() {
        return false;
    }
    let tok_a: Vec<Tok> = map.iter().map(|&p| Tok::Num(p as u32)).collect();
    for k in 0..ta.len() {
        if h.hash_tokens(st, ta[k], k, &tok_a) != hb_types[map[k]] {
            return false;
        }
    }
    h.hash_tokens(st, ca, ta.len(), &tok_a) == hb_concl
}

/// NDJSON writer for new records, with fresh ids after the export's.
pub struct Emitter<W: Write> {
    pub w: W,
    next_name: u32,
    next_level: u32,
    next_expr: u32,
    root: Option<u32>,
    bvars: FxHashMap<u32, u32>,
    params: FxHashMap<u32, u32>,
}

impl<W: Write> Emitter<W> {
    pub fn new(w: W, st: &Store) -> Emitter<W> {
        Emitter {
            w,
            next_name: st.n_names() as u32,
            next_level: st.levels.len() as u32,
            next_expr: st.n_exprs as u32,
            root: None,
            bvars: FxHashMap::default(),
            params: FxHashMap::default(),
        }
    }
    fn name(&mut self, pre: u32, s: &str) -> u32 {
        let id = self.next_name;
        self.next_name += 1;
        writeln!(self.w, "{{\"in\":{},\"str\":{{\"pre\":{},\"str\":{}}}}}", id, pre, serde_json::to_string(s).unwrap()).unwrap();
        id
    }
    fn param(&mut self, n: u32) -> u32 {
        if let Some(&l) = self.params.get(&n) {
            return l;
        }
        let id = self.next_level;
        self.next_level += 1;
        writeln!(self.w, "{{\"il\":{},\"param\":{}}}", id, n).unwrap();
        self.params.insert(n, id);
        id
    }
    fn expr(&mut self) -> u32 {
        let id = self.next_expr;
        self.next_expr += 1;
        id
    }
    fn bvar(&mut self, j: u32) -> u32 {
        if let Some(&e) = self.bvars.get(&j) {
            return e;
        }
        let e = self.expr();
        writeln!(self.w, "{{\"bvar\":{},\"ie\":{}}}", j, e).unwrap();
        self.bvars.insert(j, e);
        e
    }

    /// Emit `theorem LcasBridge.<label> : B := fun … => @A …` with the given
    /// argument positions (A position k gets B binder `args[k]`).
    pub fn bridge(&mut self, st: &Store, h: &Hashing, label: &str, a: &Side, b: &Side, args: &[usize]) {
        let root = match self.root {
            Some(r) => r,
            None => {
                let r = self.name(0, "LcasBridge");
                self.root = Some(r);
                r
            }
        };
        let nm = self.name(root, label);
        let us: Vec<u32> = b.lps.iter().map(|&p| self.param(p)).collect();
        let c = self.expr();
        let us_s: Vec<String> = us.iter().map(|x| x.to_string()).collect();
        writeln!(self.w, "{{\"const\":{{\"name\":{},\"us\":[{}]}},\"ie\":{}}}", a.name, us_s.join(","), c).unwrap();
        let (tb, _) = h.telescope(st, b.ty);
        let nb = tb.len();
        let mut body = c;
        for &p in args {
            let bv = self.bvar((nb - 1 - p) as u32);
            let e = self.expr();
            writeln!(self.w, "{{\"app\":{{\"arg\":{},\"fn\":{}}},\"ie\":{}}}", bv, body, e).unwrap();
            body = e;
        }
        for p in (0..nb).rev() {
            let e = self.expr();
            writeln!(self.w, "{{\"ie\":{},\"lam\":{{\"binderInfo\":\"default\",\"body\":{},\"name\":0,\"type\":{}}}}}", e, body, tb[p]).unwrap();
            body = e;
        }
        let lps: Vec<String> = b.lps.iter().map(|x| x.to_string()).collect();
        writeln!(
            self.w,
            "{{\"thm\":{{\"all\":[{}],\"levelParams\":[{}],\"name\":{},\"type\":{},\"value\":{}}}}}",
            nm,
            lps.join(","),
            nm,
            b.ty,
            body
        )
        .unwrap();
    }
}

pub fn run(work: &Path, out: &Path, cap: usize) {
    let mut wanted: FxHashMap<String, Option<Side>> = FxHashMap::default();
    let mut pairs: Vec<(String, String, String)> = Vec::new();
    for line in BufReader::new(File::open(out.join("pairs.tsv")).expect("pairs.tsv (run lcas report first)")).lines().skip(1) {
        let line = line.unwrap();
        let f: Vec<&str> = line.split('\t').collect();
        wanted.insert(f[0].to_string(), None);
        wanted.insert(f[1].to_string(), None);
        pairs.push((f[0].to_string(), f[1].to_string(), f[2].to_string()));
    }
    eprintln!("{} pairs over {} theorems", pairs.len(), wanted.len());

    let mut st = Store::new(work, cap);
    let mut h = Hashing::new();
    let stdin = std::io::stdin();
    let mut rd = BufReader::with_capacity(1 << 24, stdin.lock());
    let mut line = Vec::with_capacity(1 << 16);
    loop {
        line.clear();
        if rd.read_until(b'\n', &mut line).unwrap() == 0 {
            break;
        }
        let Rec_::Decl(d) = parse_line(&mut st, &line) else { continue };
        h.declare(&st, &d);
        if d.kind == DeclKind::Thm {
            if let Some(slot) = wanted.get_mut(&st.name(d.name)) {
                *slot = Some(Side { name: d.name, ty: d.ty, lps: d.level_params.clone() });
            }
        }
    }

    let canon_of = |st: &Store, h: &mut Hashing, s: &Side| -> Canon {
        h.set_context_pub(&s.lps);
        let (tel, concl) = h.telescope(st, s.ty);
        h.canon(st, &tel, concl, s.lps.len() as u32)
    };

    let mut em = Emitter::new(BufWriter::new(File::create(out.join("bridges.ndjson")).unwrap()), &st);
    let mut bad = Emitter::new(BufWriter::new(File::create(out.join("bridges_bad.ndjson")).unwrap()), &st);
    let mut rep = BufWriter::new(File::create(out.join("bridges.tsv")).unwrap());
    writeln!(rep, "label\tweaker\tstronger\trelation\tstatus").unwrap();
    let mut counts: FxHashMap<&'static str, usize> = FxHashMap::default();
    let mut have_bad = false;
    for (i, (wk, sg, rel)) in pairs.iter().enumerate() {
        let label = format!("b{}", i);
        let (Some(Some(b)), Some(Some(a))) = (wanted.get(wk), wanted.get(sg)) else {
            *counts.entry("missing").or_default() += 1;
            writeln!(rep, "{}\t{}\t{}\t{}\tmissing", label, wk, sg, rel).unwrap();
            continue;
        };
        let (ca, cb) = (canon_of(&st, &mut h, a), canon_of(&st, &mut h, b));
        let status = match map_positions(&ca, &cb) {
            None => "unmapped",
            Some(m) => {
                if verify(&st, &mut h, a, b, &m) {
                    em.bridge(&st, &h, &label, a, b, &m);
                    // Negative control: swap two arguments that land on
                    // different B binders, keep it if the check now fails.
                    if !have_bad {
                        if let Some(k) = (1..m.len()).find(|&k| m[k] != m[0]) {
                            let mut sw = m.clone();
                            sw.swap(0, k);
                            if !verify(&st, &mut h, a, b, &sw) {
                                bad.bridge(&st, &h, &format!("bad_{}", label), a, b, &sw);
                                have_bad = true;
                            }
                        }
                    }
                    "verified"
                } else {
                    "structural-mismatch"
                }
            }
        };
        *counts.entry(status).or_default() += 1;
        writeln!(rep, "{}\t{}\t{}\t{}\t{}", label, wk, sg, rel, status).unwrap();
    }
    em.w.flush().unwrap();
    bad.w.flush().unwrap();
    let mut cs: Vec<_> = counts.into_iter().collect();
    cs.sort();
    for (k, v) in cs {
        eprintln!("{:>20} {}", k, v);
    }
    eprintln!("negative control written: {}", have_bad);
}
