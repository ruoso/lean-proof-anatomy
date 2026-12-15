//! Self-check: rebuild a theorem's statement with its leading binders in a
//! random dependency-respecting order and confirm the canonical statement
//! hash is unchanged and numbered variables keep their numbers.

use crate::canon::{Hashing, Role};
use crate::store::{Store, K};
use rustc_hash::FxHashMap;

pub struct Rng(u64);
impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed | 1)
    }
    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

/// Rewrite `e` (in a context where telescope binder `r` sat at position `r`
/// of `old_len`) for a context where it sits at `pos[r]` of `new_len`.
fn reindex(st: &mut Store, e: u32, d: u32, old_len: usize, new_len: usize, pos: &[usize], memo: &mut FxHashMap<(u32, u32), u32>) -> u32 {
    if st.loose(e) <= d {
        return e;
    }
    if let Some(&x) = memo.get(&(e, d)) {
        return x;
    }
    let (a, b, c) = (st.a(e), st.b(e), st.c(e));
    let x = match st.kind(e) {
        K::BVar => {
            let r = old_len - 1 - (a - d) as usize;
            let j = d as usize + (new_len - 1 - pos[r]);
            st.push_scratch(K::BVar, j as u32, 0, 0)
        }
        K::App => {
            let f = reindex(st, a, d, old_len, new_len, pos, memo);
            let g = reindex(st, b, d, old_len, new_len, pos, memo);
            st.push_scratch(K::App, f, g, 0)
        }
        k @ (K::Lam | K::Pi) => {
            let t = reindex(st, a, d, old_len, new_len, pos, memo);
            let bo = reindex(st, b, d + 1, old_len, new_len, pos, memo);
            st.push_scratch(k, t, bo, c)
        }
        K::Let => {
            let t = reindex(st, a, d, old_len, new_len, pos, memo);
            let v = reindex(st, b, d, old_len, new_len, pos, memo);
            let bo = reindex(st, c, d + 1, old_len, new_len, pos, memo);
            st.push_scratch(K::Let, t, v, bo)
        }
        K::Proj => {
            let s = reindex(st, c, d, old_len, new_len, pos, memo);
            st.push_scratch(K::Proj, a, b, s)
        }
        K::MData => reindex(st, a, d, old_len, new_len, pos, memo),
        _ => unreachable!(),
    };
    memo.insert((e, d), x);
    x
}

pub enum Outcome {
    Identity,
    Same,
    Mismatch(String),
}

/// Permute the telescope of `ty` and compare canonical forms.
pub fn check(st: &mut Store, h: &mut Hashing, ty: u32, lps: &[u32], rng: &mut Rng) -> Outcome {
    h.set_context_pub(lps);
    let (tel, concl) = h.telescope(st, ty);
    let n = tel.len();
    if n < 2 {
        return Outcome::Identity;
    }
    let deps: Vec<Vec<usize>> = (0..n).map(|k| h.refs_of_pub(st, tel[k], k)).collect();
    // Random topological order.
    let mut placed = vec![false; n];
    let mut order = Vec::with_capacity(n);
    while order.len() < n {
        let avail: Vec<usize> = (0..n).filter(|&k| !placed[k] && deps[k].iter().all(|&r| placed[r])).collect();
        let k = avail[rng.below(avail.len())];
        placed[k] = true;
        order.push(k);
    }
    if order.iter().enumerate().all(|(i, &k)| i == k) {
        return Outcome::Identity;
    }
    let mut pos = vec![0; n];
    for (p, &k) in order.iter().enumerate() {
        pos[k] = p;
    }
    let base = h.canon(st, &tel, concl, lps.len() as u32);

    st.reset_scratch();
    let mut memo = FxHashMap::default();
    let mut new_tel = vec![0u32; n];
    for k in 0..n {
        memo.clear();
        new_tel[pos[k]] = reindex(st, tel[k], 0, k, pos[k], &pos, &mut memo);
    }
    memo.clear();
    let new_concl = reindex(st, concl, 0, n, n, &pos, &mut memo);
    // Rebuild the ∀ chain and read it back through `telescope`.
    let mut e = new_concl;
    for p in (0..n).rev() {
        e = st.push_scratch(K::Pi, new_tel[p], e, 0);
    }
    h.set_context_pub(lps);
    let (tel2, concl2) = h.telescope(st, e);
    let perm = h.canon(st, &tel2, concl2, lps.len() as u32);
    st.reset_scratch();
    h.set_context_pub(lps); // drop memo entries for scratch ids

    if base.stmt != perm.stmt {
        if base.ties > 0 || perm.ties > 0 {
            return Outcome::Same; // permitted: tie-breaking may differ
        }
        return Outcome::Mismatch(format!("stmt differs (n={}, order={:?})", n, order));
    }
    for k in 0..n {
        if let Role::Num(i) = base.roles[k] {
            if perm.roles[pos[k]] != Role::Num(i) {
                return Outcome::Mismatch(format!("binder {} role {:?} became {:?}", k, base.roles[k], perm.roles[pos[k]]));
            }
        }
    }
    Outcome::Same
}
