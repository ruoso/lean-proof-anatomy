//! Content hashes (L0) and canonical statement hashes (L1).
//!
//! L0: a Merkle hash of the kernel term. Bound variables are de Bruijn
//! indices already; binder names and binder info are ignored; universe
//! parameters are hashed by their position in the declaration's parameter
//! list; a constant is hashed by the content hash of its declaration, so
//! names never enter except where Lean itself is name-sensitive (inductive
//! types are generative, opaque constants and axioms are not unfoldable).
//! A theorem's content hash is its statement only (proof irrelevance).
//!
//! L1: a statement hash that does not depend on the order of the leading
//! binders. Variables are numbered by first occurrence in the conclusion,
//! then in the types of numbered variables. Binders left over (hypotheses,
//! and variables occurring only in them) are split into connected
//! components; each component is canonicalised on its own (greedy smallest
//! root first, with component-local numbering), and the statement combines
//! the sorted component hashes. Ties in the greedy step are counted: they can
//! only cause missed matches, never false ones.

use crate::hash::{Hasher, H};
use crate::parse::{Decl, DeclKind};
use crate::store::{Arena, Level, Store, K};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tok {
    None,
    Num(u32),
    Loc(u32),
}

/// Role of one leading binder in the canonical form.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Role {
    /// Numbered from the conclusion: canonical number.
    Num(u32),
    /// Variable local to component `comp` (index in sorted component order).
    Loc { comp: u32, idx: u32 },
    /// Root (unreferenced binder) of component `comp`, rank in the sorted
    /// root-hash order of that component.
    Root { comp: u32, rank: u32 },
}

impl Role {
    pub fn str(&self) -> String {
        match *self {
            Role::Num(i) => format!("N{}", i),
            Role::Loc { comp, idx } => format!("L{}.{}", comp, idx),
            Role::Root { comp, rank } => format!("R{}.{}", comp, rank),
        }
    }
}

pub struct Canon {
    /// Hash of the whole statement, order-independent.
    pub stmt: H,
    /// Conclusion plus numbered-variable types; the bucket for subsumption.
    pub key: H,
    /// Sorted component hashes.
    pub comps: Vec<H>,
    /// One role per leading binder, in the declaration's order.
    pub roles: Vec<Role>,
    pub n_num: u32,
    pub ties: u32,
}

/// One hypothesis of a statement (an instance or a proposition binder),
/// hashed on its own: the binders it mentions are numbered by first
/// occurrence within it, so the hash does not depend on the rest of the
/// statement.
pub struct Hyp {
    /// Position among the leading binders.
    pub idx: u32,
    /// Binder info: 3 = instance implicit. Not part of the hash: `[Fact p]`
    /// and `(h : Fact p)` are the same assumption.
    pub info: u32,
    pub hash: H,
    /// Leading binders it mentions, in the order of their local numbers.
    pub refs: Vec<u32>,
    /// Their names as written (`_` for anonymous and instance binders).
    pub names: Vec<String>,
    /// It has an argument other than variables and instances: a constant or
    /// a literal (`HasEnoughRootsOfUnity E 5040`, `Fact (Nat.Prime p)`).
    pub specific: bool,
    /// A rough rendering, local numbers shown as `#i`.
    pub text: String,
}

/// An intermediate claim found inside a proof.
pub struct Frag {
    /// b'l' for a let, b'h' for a beta-redex (`have`).
    pub kind: u8,
    /// Size of the local context.
    pub depth: u32,
    pub canon: Canon,
    /// Head constant of the claim's proof (under lambdas and applications),
    /// or u32::MAX.
    pub via: u32,
}

/// Head constant of a proof term, looking through lambdas and applications.
pub fn head_const(st: &Store, mut e: u32) -> u32 {
    let mut args = Vec::new();
    loop {
        e = st.strip(e);
        match st.kind(e) {
            K::Lam => e = st.b(e),
            K::App => {
                args.clear();
                e = st.app_spine(e, &mut args);
                if st.kind(st.strip(e)) != K::Lam {
                    let h = st.strip(e);
                    return if st.kind(h) == K::Const { st.a(h) } else { u32::MAX };
                }
                return u32::MAX;
            }
            K::Const => return st.a(e),
            _ => return u32::MAX,
        }
    }
}

/// What every declaration's hashing needs from the declarations before it.
/// One writer (the thread that declares); forks on other threads read it.
#[derive(Default)]
pub struct Shared {
    /// Content hash per name id (0 = not declared yet).
    pub content: Arena<H>,
    /// Per name id: the declaration's type ends in `Prop`.
    pub prop: Arena<bool>,
    /// Name id of `And`, once declared (u32::MAX before).
    pub and_name: AtomicU32,
}

pub struct Hashing {
    pub sh: Arc<Shared>,
    /// Names of the inductive block being hashed (self references).
    self_names: FxHashSet<u32>,
    lps: Vec<u32>,
    l0_memo: FxHashMap<u32, H>,
    lvl_memo: FxHashMap<u32, H>,
    /// Hash every universe level the same (hypothesis hashing).
    erase_levels: bool,
    pub unknown_refs: u64,
}

impl Hashing {
    pub fn new() -> Hashing {
        Hashing {
            sh: Arc::new(Shared { and_name: AtomicU32::new(u32::MAX), ..Default::default() }),
            self_names: FxHashSet::default(),
            lps: Vec::new(),
            l0_memo: FxHashMap::default(),
            lvl_memo: FxHashMap::default(),
            erase_levels: false,
            unknown_refs: 0,
        }
    }

    pub fn and_name(&self) -> u32 {
        self.sh.and_name.load(Ordering::Relaxed)
    }
    pub fn set_and_name(&self, n: u32) {
        self.sh.and_name.store(n, Ordering::Relaxed);
    }

    /// A worker's view: the declared content hashes and `Prop` flags so far
    /// (shared, not copied) and its own memo tables. Canonical statements and
    /// fragments of declarations already declared can be computed on forks in
    /// parallel; drop the forks before declaring more.
    pub fn fork(&self) -> Hashing {
        Hashing {
            sh: Arc::clone(&self.sh),
            self_names: FxHashSet::default(),
            lps: Vec::new(),
            l0_memo: FxHashMap::default(),
            lvl_memo: FxHashMap::default(),
            erase_levels: false,
            unknown_refs: 0,
        }
    }

    fn set_context(&mut self, lps: &[u32]) {
        self.lps = lps.to_vec();
        self.l0_memo.clear();
        self.lvl_memo.clear();
    }

    pub fn set_context_pub(&mut self, lps: &[u32]) {
        self.set_context(lps);
    }

    pub fn refs_of_pub(&self, st: &Store, e: u32, ctx_len: usize) -> Vec<usize> {
        self.refs_of(st, e, ctx_len)
    }

    /// Hash of `e` (in a context of `ctx_len` telescope binders) with every
    /// telescope reference replaced by the given token.
    pub fn hash_tokens(&mut self, st: &Store, e: u32, ctx_len: usize, toks: &[Tok]) -> H {
        self.th_final(st, e, ctx_len, toks)
    }

    pub fn content_of(&mut self, st: &Store, name: u32) -> H {
        let i = name as usize;
        let c = self.sh.content.get(i);
        if c != 0 {
            return c;
        }
        if self.self_names.contains(&name) {
            return Hasher::new(b"self").bytes(st.name(name).as_bytes()).done();
        }
        self.unknown_refs += 1;
        Hasher::new(b"unknown").bytes(st.name(name).as_bytes()).done()
    }

    fn set_content(&mut self, name: u32, h: H) {
        self.sh.content.set(name as usize, h);
    }

    pub fn level(&mut self, st: &Store, l: u32) -> H {
        if self.erase_levels {
            return Hasher::new(b"l*").done();
        }
        if let Some(&h) = self.lvl_memo.get(&l) {
            return h;
        }
        let h = match st.level(l) {
            Level::Zero => Hasher::new(b"l0").done(),
            Level::Succ(x) => {
                let hx = self.level(st, x);
                Hasher::new(b"ls").h(hx).done()
            }
            Level::Max(x, y) => {
                let (hx, hy) = (self.level(st, x), self.level(st, y));
                Hasher::new(b"lm").h(hx).h(hy).done()
            }
            Level::IMax(x, y) => {
                let (hx, hy) = (self.level(st, x), self.level(st, y));
                Hasher::new(b"li").h(hx).h(hy).done()
            }
            Level::Param(n) => match self.lps.iter().position(|&p| p == n) {
                Some(p) => Hasher::new(b"lp").u32(p as u32).done(),
                None => Hasher::new(b"lpn").bytes(st.name(n).as_bytes()).done(),
            },
        };
        self.lvl_memo.insert(l, h);
        h
    }

    /// L0 hash of an expression in the current declaration context.
    pub fn l0(&mut self, st: &Store, e: u32) -> H {
        if let Some(&h) = self.l0_memo.get(&e) {
            return h;
        }
                let h = match st.kind(e) {
            K::BVar => Hasher::new(b"bv").u32(st.a(e)).done(),
            K::Sort => {
                let l = self.level(st, st.a(e));
                Hasher::new(b"so").h(l).done()
            }
            K::Const => {
                let c = self.content_of(st, st.a(e));
                let ls: Vec<H> = st.const_levels(e).into_iter().map(|l| self.level(st, l)).collect();
                Hasher::new(b"co").h(c).hs(&ls).done()
            }
            K::App => {
                let (f, a) = (self.l0(st, st.a(e)), self.l0(st, st.b(e)));
                Hasher::new(b"ap").h(f).h(a).done()
            }
            K::Lam | K::Pi => {
                let (t, b) = (self.l0(st, st.a(e)), self.l0(st, st.b(e)));
                Hasher::new(if st.kind(e) == K::Lam { b"la" } else { b"pi" }).h(t).h(b).done()
            }
            K::Let => {
                let (t, v, b) = (self.l0(st, st.a(e)), self.l0(st, st.b(e)), self.l0(st, st.c(e)));
                Hasher::new(b"le").h(t).h(v).h(b).done()
            }
            K::NatLit | K::StrLit => st.lit(st.a(e)),
            K::Proj => {
                let tn = self.content_of(st, st.a(e));
                let s = self.l0(st, st.c(e));
                Hasher::new(b"pj").h(tn).u32(st.b(e)).h(s).done()
            }
            K::MData => self.l0(st, st.a(e)),
            K::Undef => panic!("expression {} undefined", e),
        };
        self.l0_memo.insert(e, h);
        h
    }

    /// Register a declaration's content hash(es). Returns the content hash
    /// of its primary name.
    pub fn declare(&mut self, st: &Store, d: &Decl) -> H {
        let nlps = d.level_params.len() as u32;
        if d.kind == DeclKind::Inductive {
            for t in &d.types {
                let p = self.ends_in_prop(st, t.ty);
                self.set_prop(t.name, p);
            }
        } else {
            let p = self.ends_in_prop(st, d.ty);
            self.set_prop(d.name, p);
        }
        match d.kind {
            DeclKind::Thm => {
                self.set_context(&d.level_params);
                let t = self.l0(st, d.ty);
                let h = Hasher::new(b"thm").u32(nlps).h(t).done();
                self.set_content(d.name, h);
                h
            }
            DeclKind::Def => {
                self.set_context(&d.level_params);
                let t = self.l0(st, d.ty);
                let v = self.l0(st, d.value.unwrap());
                let h = Hasher::new(b"def").u32(nlps).bytes(d.extra.as_bytes()).h(t).h(v).done();
                self.set_content(d.name, h);
                h
            }
            DeclKind::Opaque | DeclKind::Axiom => {
                self.set_context(&d.level_params);
                let t = self.l0(st, d.ty);
                let tag: &[u8] = if d.kind == DeclKind::Opaque { b"opq" } else { b"ax" };
                let h = Hasher::new(tag).bytes(st.name(d.name).as_bytes()).u32(nlps).bytes(d.extra.as_bytes()).h(t).done();
                self.set_content(d.name, h);
                h
            }
            DeclKind::Quot => {
                let h = Hasher::new(b"quot").bytes(st.name(d.name).as_bytes()).bytes(d.extra.as_bytes()).done();
                self.set_content(d.name, h);
                h
            }
            DeclKind::Inductive => {
                self.self_names = d.all_names().into_iter().collect();
                self.set_context(&d.level_params);
                let mut hh = Hasher::new(b"ind");
                hh.u32(nlps).bytes(d.extra.as_bytes());
                for t in &d.types {
                    let ty = self.l0(st, t.ty);
                    hh.bytes(st.name(t.name).as_bytes()).u32(t.nparams).u32(t.nindices).h(ty);
                }
                for c in &d.ctors {
                    let ty = self.l0(st, c.ty);
                    hh.bytes(st.name(c.name).as_bytes()).u32(c.cidx).u32(c.nparams).u32(c.nfields).h(ty);
                }
                for r in &d.recs {
                    self.set_context(&r.level_params);
                    let ty = self.l0(st, r.ty);
                    hh.bytes(st.name(r.name).as_bytes()).h(ty);
                    for &(c, nf, rhs) in &r.rules {
                        let rh = self.l0(st, rhs);
                        hh.bytes(st.name(c).as_bytes()).u32(nf).h(rh);
                    }
                }
                let block = hh.done();
                for n in d.all_names() {
                    let h = Hasher::new(b"indm").h(block).bytes(st.name(n).as_bytes()).done();
                    self.set_content(n, h);
                }
                self.self_names.clear();
                if st.name(d.name) == "And" {
                    self.set_and_name(d.name);
                }
                self.sh.content.get(d.name as usize)
            }
        }
    }

    // ------------------------------------------------------------------
    // L1: canonical statements.

    /// Leading binder types and the conclusion of a type.
    pub fn telescope(&self, st: &Store, ty: u32) -> (Vec<u32>, u32) {
                let mut tel = Vec::new();
        let mut e = st.strip(ty);
        while st.kind(e) == K::Pi {
            tel.push(st.a(e));
            e = st.strip(st.b(e));
        }
        (tel, e)
    }

    /// Split a conclusion into conjuncts (`And a b`).
    pub fn conjuncts(&self, st: &Store, e: u32, out: &mut Vec<u32>) {
                let mut args = Vec::new();
        let head = st.app_spine(e, &mut args);
        let and = self.and_name();
        if and != u32::MAX && st.kind(head) == K::Const && st.a(head) == and && args.len() == 2 {
            let (x, y) = (args[0], args[1]);
            self.conjuncts(st, x, out);
            self.conjuncts(st, y, out);
        } else {
            out.push(e);
        }
    }

    /// Telescope binders referenced by `e` (in a context of `ctx_len`
    /// binders, `d` binders entered inside `e`), in first-occurrence order of
    /// a fixed traversal (function before argument, binder type before body).
    fn refs(&self, st: &Store, e: u32, d: u32, ctx_len: usize, out: &mut Vec<usize>, seen: &mut FxHashSet<(u32, u32)>) {
                if st.loose(e) <= d || !seen.insert((e, d)) {
            return;
        }
        match st.kind(e) {
            K::BVar => {
                let j = st.a(e);
                let k = ctx_len - 1 - (j - d) as usize;
                if !out.contains(&k) {
                    out.push(k);
                }
            }
            K::App => {
                self.refs(st, st.a(e), d, ctx_len, out, seen);
                self.refs(st, st.b(e), d, ctx_len, out, seen);
            }
            K::Lam | K::Pi => {
                self.refs(st, st.a(e), d, ctx_len, out, seen);
                self.refs(st, st.b(e), d + 1, ctx_len, out, seen);
            }
            K::Let => {
                self.refs(st, st.a(e), d, ctx_len, out, seen);
                self.refs(st, st.b(e), d, ctx_len, out, seen);
                self.refs(st, st.c(e), d + 1, ctx_len, out, seen);
            }
            K::Proj => self.refs(st, st.c(e), d, ctx_len, out, seen),
            K::MData => self.refs(st, st.a(e), d, ctx_len, out, seen),
            _ => {}
        }
    }

    fn refs_of(&self, st: &Store, e: u32, ctx_len: usize) -> Vec<usize> {
        let mut out = Vec::new();
        let mut seen = FxHashSet::default();
        self.refs(st, e, 0, ctx_len, &mut out, &mut seen);
        out
    }

    /// Hash of `e` with telescope references replaced by tokens. Unassigned
    /// references get provisional numbers in first-occurrence order when
    /// `prov` is given.
    fn th(&mut self, st: &Store, e: u32, d: u32, ctx_len: usize, toks: &[Tok], prov: &mut Option<Vec<usize>>, memo: &mut FxHashMap<(u32, u32), H>) -> H {
                if st.loose(e) <= d {
            return self.l0(st, e);
        }
        if let Some(&h) = memo.get(&(e, d)) {
            return h;
        }
        let h = match st.kind(e) {
            K::BVar => {
                let j = st.a(e);
                let k = ctx_len - 1 - (j - d) as usize;
                match toks[k] {
                    Tok::Num(i) => Hasher::new(b"vn").u32(i).done(),
                    Tok::Loc(i) => Hasher::new(b"vl").u32(i).done(),
                    Tok::None => {
                        let p = prov.as_mut().expect("unassigned variable outside provisional hashing");
                        let i = match p.iter().position(|&x| x == k) {
                            Some(i) => i,
                            None => {
                                p.push(k);
                                p.len() - 1
                            }
                        };
                        Hasher::new(b"vp").u32(i as u32).done()
                    }
                }
            }
            K::App => {
                let f = self.th(st, st.a(e), d, ctx_len, toks, prov, memo);
                let a = self.th(st, st.b(e), d, ctx_len, toks, prov, memo);
                Hasher::new(b"ap").h(f).h(a).done()
            }
            K::Lam | K::Pi => {
                let t = self.th(st, st.a(e), d, ctx_len, toks, prov, memo);
                let b = self.th(st, st.b(e), d + 1, ctx_len, toks, prov, memo);
                Hasher::new(if st.kind(e) == K::Lam { b"la" } else { b"pi" }).h(t).h(b).done()
            }
            K::Let => {
                let t = self.th(st, st.a(e), d, ctx_len, toks, prov, memo);
                let v = self.th(st, st.b(e), d, ctx_len, toks, prov, memo);
                let b = self.th(st, st.c(e), d + 1, ctx_len, toks, prov, memo);
                Hasher::new(b"le").h(t).h(v).h(b).done()
            }
            K::Proj => {
                let tn = self.content_of(st, st.a(e));
                let s = self.th(st, st.c(e), d, ctx_len, toks, prov, memo);
                Hasher::new(b"pj").h(tn).u32(st.b(e)).h(s).done()
            }
            K::MData => self.th(st, st.a(e), d, ctx_len, toks, prov, memo),
            _ => unreachable!("closed kinds are handled by l0"),
        };
        memo.insert((e, d), h);
        h
    }

    fn th_final(&mut self, st: &Store, e: u32, ctx_len: usize, toks: &[Tok]) -> H {
        let mut memo = FxHashMap::default();
        self.th(st, e, 0, ctx_len, toks, &mut None, &mut memo)
    }

    /// Canonical form of `∀ tel, concl`. The declaration context (level
    /// parameters) must already be set.
    pub fn canon(&mut self, st: &Store, tel: &[u32], concl: u32, nlps: u32) -> Canon {
        let n = tel.len();
        let mut toks = vec![Tok::None; n];
        let mut num_order: Vec<usize> = Vec::new();

        // 1. Number from the conclusion, then close over binder types.
        for k in self.refs_of(st, concl, n) {
            if toks[k] == Tok::None {
                toks[k] = Tok::Num(num_order.len() as u32);
                num_order.push(k);
            }
        }
        let mut qi = 0;
        while qi < num_order.len() {
            let k = num_order[qi];
            qi += 1;
            for r in self.refs_of(st, tel[k], k) {
                if toks[r] == Tok::None {
                    toks[r] = Tok::Num(num_order.len() as u32);
                    num_order.push(r);
                }
            }
        }

        // 2. Leftover binders and their connected components.
        let left: Vec<usize> = (0..n).filter(|&k| toks[k] == Tok::None).collect();
        let mut uf: Vec<usize> = (0..n).collect();
        fn find(uf: &mut Vec<usize>, x: usize) -> usize {
            let mut r = x;
            while uf[r] != r {
                r = uf[r];
            }
            let mut y = x;
            while uf[y] != r {
                let nx = uf[y];
                uf[y] = r;
                y = nx;
            }
            r
        }
        let mut referenced = vec![false; n];
        let mut left_refs: Vec<Vec<usize>> = vec![Vec::new(); n];
        for &k in &left {
            let rs: Vec<usize> = self.refs_of(st, tel[k], k).into_iter().filter(|&r| toks[r] == Tok::None).collect();
            for &r in &rs {
                referenced[r] = true;
                let (a, b) = (find(&mut uf, k), find(&mut uf, r));
                uf[a] = b;
            }
            left_refs[k] = rs;
        }
        let mut groups: FxHashMap<usize, Vec<usize>> = FxHashMap::default();
        for &k in &left {
            let r = find(&mut uf, k);
            groups.entry(r).or_default().push(k);
        }
        let mut groups: Vec<Vec<usize>> = groups.into_values().collect();
        groups.sort_by_key(|g| g[0]);

        // 3. Canonicalise each component.
        let mut ties = 0u32;
        struct Comp {
            hash: H,
            roots: Vec<(H, usize)>, // sorted
            locs: Vec<usize>,       // by local index
        }
        let mut comps: Vec<Comp> = Vec::new();
        for members in groups {
            let mut remaining: Vec<usize> = members.iter().copied().filter(|&k| !referenced[k]).collect();
            let roots_all = remaining.clone();
            let mut locs: Vec<usize> = Vec::new();
            while !remaining.is_empty() {
                // Provisional hash of each remaining root.
                let mut cands: Vec<(H, bool, usize)> = Vec::with_capacity(remaining.len());
                for &r in &remaining {
                    let mut prov = Some(Vec::new());
                    let mut memo = FxHashMap::default();
                    let h = self.th(st, tel[r], 0, r, &toks, &mut prov, &mut memo);
                    cands.push((h, !prov.unwrap().is_empty(), r));
                }
                cands.sort();
                let (h0, has_prov, r0) = cands[0];
                if cands.len() > 1 && cands[1].0 == h0 && (has_prov || cands[1].1) {
                    ties += 1;
                }
                // Number r0's unassigned variables, then close over types.
                let start = locs.len();
                for k in self.refs_of(st, tel[r0], r0) {
                    if toks[k] == Tok::None {
                        toks[k] = Tok::Loc(locs.len() as u32);
                        locs.push(k);
                    }
                }
                let mut qi = start;
                while qi < locs.len() {
                    let k = locs[qi];
                    qi += 1;
                    for &r in &left_refs[k].clone() {
                        if toks[r] == Tok::None {
                            toks[r] = Tok::Loc(locs.len() as u32);
                            locs.push(r);
                        }
                    }
                }
                remaining.retain(|&r| r != r0);
            }
            let mut roots: Vec<(H, usize)> = roots_all.iter().map(|&r| (self.th_final(st, tel[r], r, &toks), r)).collect();
            roots.sort();
            let loc_types: Vec<H> = locs.iter().map(|&k| self.th_final(st, tel[k], k, &toks)).collect();
            let rh: Vec<H> = roots.iter().map(|x| x.0).collect();
            let hash = Hasher::new(b"cmp").hs(&rh).hs(&loc_types).done();
            comps.push(Comp { hash, roots, locs });
        }
        comps.sort_by_key(|c| (c.hash, c.roots.first().map(|x| x.1)));

        // 4. Assemble.
        let concl_h = self.th_final(st, concl, n, &toks);
        let num_types: Vec<H> = num_order.iter().map(|&k| self.th_final(st, tel[k], k, &toks)).collect();
        let comp_h: Vec<H> = comps.iter().map(|c| c.hash).collect();
        let key = Hasher::new(b"key").u32(nlps).h(concl_h).hs(&num_types).done();
        let stmt = Hasher::new(b"stmt").h(key).hs(&comp_h).done();

        let mut roles = vec![Role::Num(0); n];
        for (i, &k) in num_order.iter().enumerate() {
            roles[k] = Role::Num(i as u32);
        }
        for (ci, c) in comps.iter().enumerate() {
            for (rank, &(_, r)) in c.roots.iter().enumerate() {
                roles[r] = Role::Root { comp: ci as u32, rank: rank as u32 };
            }
            for (idx, &k) in c.locs.iter().enumerate() {
                roles[k] = Role::Loc { comp: ci as u32, idx: idx as u32 };
            }
        }
        Canon { stmt, key, comps: comp_h, roles, n_num: num_order.len() as u32, ties }
    }

    fn set_prop(&mut self, name: u32, p: bool) {
        self.sh.prop.set(name as usize, p);
    }

    /// Does a declaration type `∀ xs, Sort u` have `u = 0`?
    fn ends_in_prop(&self, st: &Store, ty: u32) -> bool {
        let (_, c) = self.telescope(st, ty);
        st.kind(c) == K::Sort && matches!(st.level(st.a(c)), Level::Zero)
    }

    /// Is `t` (a claim's type) a proposition? Its head constant, under any
    /// leading ∀s, must be a declaration whose type ends in `Prop`.
    pub fn is_prop_claim(&self, st: &Store, t: u32) -> bool {
        let (_, c) = self.telescope(st, t);
        let mut args = Vec::new();
        let head = st.app_spine(c, &mut args);
        st.kind(head) == K::Const && self.sh.prop.get(st.a(head) as usize)
    }

    /// Intermediate claims inside a proof term: the type of every `let` and
    /// every beta-redex `(fun (h : T) => …) v`, canonicalised with the local
    /// context as the telescope (so its components are what is available).
    pub fn fragments(&mut self, st: &Store, d: &Decl, max_ctx: usize, out: &mut Vec<Frag>) -> usize {
        self.set_context(&d.level_params);
        let nlps = d.level_params.len() as u32;
        let mut ctx: Vec<u32> = Vec::new();
        let mut seen: FxHashSet<(u32, u32)> = FxHashSet::default();
        let mut skipped = 0;
        if let Some(v) = d.value {
            self.frag_walk(st, v, &mut ctx, nlps, max_ctx, &mut seen, out, &mut skipped);
        }
        skipped
    }

    #[allow(clippy::too_many_arguments)]
    fn frag_walk(&mut self, st: &Store, e: u32, ctx: &mut Vec<u32>, nlps: u32, max_ctx: usize, seen: &mut FxHashSet<(u32, u32)>, out: &mut Vec<Frag>, skipped: &mut usize) {
        if !seen.insert((e, ctx.len() as u32)) {
            return;
        }
        let mut claim = |this: &mut Self, ctx: &Vec<u32>, t: u32, pf: u32, kind: u8, out: &mut Vec<Frag>| {
            if !this.is_prop_claim(st, t) {
                return;
            }
            if ctx.len() > max_ctx {
                *skipped += 1;
                return;
            }
            let c = this.canon(st, ctx, t, nlps);
            out.push(Frag { kind, depth: ctx.len() as u32, canon: c, via: head_const(st, pf) });
        };
        match st.kind(e) {
            K::Lam | K::Pi => {
                self.frag_walk(st, st.a(e), ctx, nlps, max_ctx, seen, out, skipped);
                ctx.push(st.a(e));
                self.frag_walk(st, st.b(e), ctx, nlps, max_ctx, seen, out, skipped);
                ctx.pop();
            }
            K::Let => {
                claim(self, ctx, st.a(e), st.b(e), b'l', out);
                self.frag_walk(st, st.a(e), ctx, nlps, max_ctx, seen, out, skipped);
                self.frag_walk(st, st.b(e), ctx, nlps, max_ctx, seen, out, skipped);
                ctx.push(st.a(e));
                self.frag_walk(st, st.c(e), ctx, nlps, max_ctx, seen, out, skipped);
                ctx.pop();
            }
            K::App => {
                let f = st.strip(st.a(e));
                if st.kind(f) == K::Lam {
                    claim(self, ctx, st.a(f), st.b(e), b'h', out);
                }
                self.frag_walk(st, st.a(e), ctx, nlps, max_ctx, seen, out, skipped);
                self.frag_walk(st, st.b(e), ctx, nlps, max_ctx, seen, out, skipped);
            }
            K::Proj => self.frag_walk(st, st.c(e), ctx, nlps, max_ctx, seen, out, skipped),
            K::MData => self.frag_walk(st, st.a(e), ctx, nlps, max_ctx, seen, out, skipped),
            _ => {}
        }
    }

    /// The hypotheses of a declaration type: leading binders that are
    /// instance implicit or whose type is a proposition. The declaration
    /// context must already be set (`statement` does it).
    pub fn hypotheses(&mut self, st: &Store, ty: u32) -> Vec<Hyp> {
        let mut out = Vec::new();
        // Universe levels are erased, so the memo of level-sensitive hashes
        // is set aside and restored.
        let saved = std::mem::take(&mut self.l0_memo);
        self.erase_levels = true;
        let mut e = st.strip(ty);
        let mut k = 0usize;
        let mut binders: Vec<u32> = Vec::new();
        while st.kind(e) == K::Pi {
            let (t, info) = (st.a(e), st.c(e));
            binders.push(e);
            if info == 3 || self.is_prop_claim(st, t) {
                let (hash, refs) = self.hyp_hash(st, t, k);
                let names = refs.iter().map(|&r| binder_label(st, binders[r as usize])).collect();
                let mut text = String::new();
                show(st, t, 0, k, &refs, &mut text, 0);
                out.push(Hyp { idx: k as u32, info, hash, refs, names, specific: specific(st, t, true), text });
            }
            k += 1;
            e = st.strip(st.b(e));
        }
        self.erase_levels = false;
        self.l0_memo = saved;
        out
    }

    /// Hash of a binder type `t` at telescope position `k`, as a hypothesis:
    /// binders it mentions numbered by first occurrence. Levels must be
    /// erased by the caller.
    fn hyp_hash(&mut self, st: &Store, t: u32, k: usize) -> (H, Vec<u32>) {
        let toks = vec![Tok::None; k];
        let mut prov = Some(Vec::new());
        let mut memo = FxHashMap::default();
        let h = Hasher::new(b"hy").h(self.th(st, t, 0, k, &toks, &mut prov, &mut memo)).done();
        (h, prov.unwrap().into_iter().map(|x| x as u32).collect())
    }

    /// The fields of a structure, hashed as hypotheses over its parameters:
    /// the hash of every binder of the constructor type after the
    /// parameters. A set of hypotheses inside this set is something the
    /// structure already bundles.
    pub fn field_hashes(&mut self, st: &Store, lps: &[u32], ctor_ty: u32, nparams: u32) -> Vec<H> {
        self.set_context(lps);
        self.erase_levels = true;
        let mut out = Vec::new();
        let mut e = st.strip(ctor_ty);
        let mut k = 0usize;
        while st.kind(e) == K::Pi {
            if k >= nparams as usize {
                out.push(self.hyp_hash(st, st.a(e), k).0);
            }
            k += 1;
            e = st.strip(st.b(e));
        }
        self.erase_levels = false;
        self.l0_memo.clear();
        out
    }

    /// Canonical statement and clauses of a theorem's type.
    pub fn statement(&mut self, st: &Store, d: &Decl) -> (Canon, Vec<Canon>) {
        self.set_context(&d.level_params);
        let nlps = d.level_params.len() as u32;
        let (tel, concl) = self.telescope(st, d.ty);
        let whole = self.canon(st, &tel, concl, nlps);
        let mut atoms = Vec::new();
        self.conjuncts(st, concl, &mut atoms);
        let clauses = if atoms.len() > 1 {
            atoms.iter().map(|&a| self.canon(st, &tel, a, nlps)).collect()
        } else {
            Vec::new()
        };
        (whole, clauses)
    }
}

/// Last component of a constant name, keeping the namespace when the last
/// component alone would be uninformative (`Foo.mk`, `Bar.1`).
fn short_name(full: &str) -> String {
    let parts: Vec<&str> = full.split('.').collect();
    let n = parts.len();
    if n >= 2 && (parts[n - 1].len() <= 3 || parts[n - 1].chars().all(|c| c.is_ascii_digit())) {
        format!("{}.{}", parts[n - 2], parts[n - 1])
    } else {
        parts[n - 1].to_string()
    }
}

const SHOW_MAX: usize = 160;

/// A rough rendering of `e` for reports: applications in prefix form,
/// instance and type arguments dropped (`@HAdd.hAdd ℝ ℝ ℝ inst a b` shows as
/// `hAdd a b`), telescope references as `#i` in the order of `refs`, inner
/// binders as `x0`, `x1`, … (by depth). Truncated.
#[allow(clippy::too_many_arguments)]
fn show(st: &Store, e: u32, d: u32, ctx_len: usize, refs: &[u32], out: &mut String, depth: u32) {
    if out.len() > SHOW_MAX {
        return;
    }
    match st.kind(e) {
        K::BVar => {
            let j = st.a(e);
            if j < d {
                out.push_str(&format!("x{}", d - 1 - j));
            } else {
                let k = (ctx_len - 1 - (j - d) as usize) as u32;
                match refs.iter().position(|&r| r == k) {
                    Some(i) => out.push_str(&format!("#{}", i)),
                    None => out.push('?'),
                }
            }
        }
        K::Sort => out.push_str("Sort"),
        K::Const => out.push_str(&short_name(&st.name(st.a(e)))),
        K::NatLit => match st.lit_nat(st.a(e)) {
            Some(v) => out.push_str(&v.to_string()),
            None => out.push_str("<nat>"),
        },
        K::StrLit => out.push_str("<str>"),
        K::App => {
            let mut args = Vec::new();
            let head = st.app_spine(e, &mut args);
            // OfNat.ofNat T n inst shows as n.
            if st.kind(head) == K::Const && args.len() == 3 && st.name(st.a(head)) == "OfNat.ofNat" {
                show(st, args[1], d, ctx_len, refs, out, depth);
                return;
            }
            // Instance and type arguments are left out when closed; when
            // they mention variables they show as the variables, ‹#1›, so
            // that different instance paths stay visible.
            let shown: Vec<u32> = args.iter().copied().filter(|&a| !is_noise(st, a) || st.loose(a) > 0).collect();
            let paren = depth > 0 && !shown.is_empty();
            if paren {
                out.push('(');
            }
            show(st, head, d, ctx_len, refs, out, depth + 1);
            for a in shown {
                out.push(' ');
                if is_noise(st, a) {
                    let mut vs = Vec::new();
                    var_labels(st, a, d, ctx_len, refs, &mut vs);
                    out.push_str(&format!("‹{}›", vs.join(",")));
                } else {
                    show(st, a, d, ctx_len, refs, out, depth + 1);
                }
            }
            if paren {
                out.push(')');
            }
        }
        K::Lam | K::Pi => {
            out.push_str(if st.kind(e) == K::Lam { "(fun x" } else { "(∀ x" });
            out.push_str(&d.to_string());
            out.push_str(" : ");
            show(st, st.a(e), d, ctx_len, refs, out, 0);
            out.push_str(", ");
            show(st, st.b(e), d + 1, ctx_len, refs, out, 0);
            out.push(')');
        }
        K::Let => show(st, st.c(e), d + 1, ctx_len, refs, out, depth),
        K::Proj => {
            show(st, st.c(e), d, ctx_len, refs, out, depth + 1);
            out.push_str(&format!(".{}", st.b(e) + 1));
        }
        K::MData => show(st, st.a(e), d, ctx_len, refs, out, depth),
        K::Undef => out.push('?'),
    }
    if out.len() > SHOW_MAX && !out.ends_with('…') {
        out.truncate(out.char_indices().take_while(|&(i, _)| i < SHOW_MAX).last().map_or(0, |(i, c)| i + c.len_utf8()));
        out.push('…');
    }
}

/// Arguments not worth showing: types (constants like `ℝ`, sorts) and
/// instance terms (constants whose name starts with `inst`, parent
/// projections like `toCommRing`, or applications of them).
fn is_noise(st: &Store, a: u32) -> bool {
    let mut args = Vec::new();
    let h = st.app_spine(a, &mut args);
    match st.kind(h) {
        K::Sort => true,
        K::Const => {
            let n = st.name(st.a(h));
            let last = n.rsplit('.').next().unwrap_or("");
            let parent = last.len() > 2 && last.starts_with("to") && last[2..].starts_with(|c: char| c.is_ascii_uppercase() || c == '_');
            last.starts_with("inst") || parent || (args.is_empty() && is_type_name(&n))
        }
        _ => false,
    }
}

fn is_type_name(n: &str) -> bool {
    matches!(n, "Nat" | "Int" | "Real" | "Complex" | "Rat" | "Bool" | "Prop" | "ENNReal" | "NNReal" | "EReal" | "ZMod" | "Fin")
}

/// Labels of the variables `e` mentions, in first-occurrence order:
/// telescope references as `#i`, inner binders as `xN`.
fn var_labels(st: &Store, e: u32, d: u32, ctx_len: usize, refs: &[u32], out: &mut Vec<String>) {
    if st.loose(e) == 0 {
        return;
    }
    match st.kind(e) {
        K::BVar => {
            let j = st.a(e);
            let l = if j < d {
                format!("x{}", d - 1 - j)
            } else {
                let k = (ctx_len - 1 - (j - d) as usize) as u32;
                refs.iter().position(|&r| r == k).map_or("?".to_string(), |i| format!("#{}", i))
            };
            if !out.contains(&l) {
                out.push(l);
            }
        }
        K::App => {
            var_labels(st, st.a(e), d, ctx_len, refs, out);
            var_labels(st, st.b(e), d, ctx_len, refs, out);
        }
        K::Lam | K::Pi => {
            var_labels(st, st.a(e), d, ctx_len, refs, out);
            var_labels(st, st.b(e), d + 1, ctx_len, refs, out);
        }
        K::Let => {
            var_labels(st, st.a(e), d, ctx_len, refs, out);
            var_labels(st, st.b(e), d, ctx_len, refs, out);
            var_labels(st, st.c(e), d + 1, ctx_len, refs, out);
        }
        K::Proj => var_labels(st, st.c(e), d, ctx_len, refs, out),
        K::MData => var_labels(st, st.a(e), d, ctx_len, refs, out),
        _ => {}
    }
}

/// Does `e` have an argument that is a constant or a literal, outside
/// instance and type arguments? The head of the whole term (`top`) doesn't
/// count.
fn specific(st: &Store, e: u32, top: bool) -> bool {
    match st.kind(e) {
        K::NatLit | K::StrLit => true,
        K::Const => !top && !is_type_name(&st.name(st.a(e))),
        K::App => {
            let mut args = Vec::new();
            let head = st.app_spine(e, &mut args);
            specific(st, head, top) || args.iter().any(|&a| !is_noise(st, a) && specific(st, a, false))
        }
        // The body of a ∀ is a statement of its own: its head doesn't count.
        K::Lam | K::Pi => specific(st, st.a(e), false) || specific(st, st.b(e), true),
        K::Proj => specific(st, st.c(e), false),
        K::MData => specific(st, st.a(e), top),
        _ => false,
    }
}

/// A binder's name for display: `_` for anonymous, instance (`inst…`) and
/// hygienic names.
fn binder_label(st: &Store, pi: u32) -> String {
    let n = st.binder_name(pi);
    if n == 0 {
        return "_".into();
    }
    let s = st.name(n);
    if s.is_empty() || s.starts_with("inst") || s.contains("_@") || s.contains("_hyg") {
        "_".into()
    } else {
        s
    }
}
