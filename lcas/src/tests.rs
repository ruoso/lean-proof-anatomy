//! Tests, one section per level: L0 content hashes, L1 canonical statements,
//! components, clauses, the subsumption index, and the permutation
//! self-check. Terms are written with named variables and converted to
//! de Bruijn indices by `Tc::build`.

use crate::canon::{Canon, Hashing, Role};
use crate::hash::H;
use crate::parse::{Decl, DeclKind, IndType};
use crate::permute;
use crate::report::{analyze_bucket, is_generated, is_project, subset, unprivate};
use crate::store::{Level, Store, K};
use std::collections::HashMap;

#[derive(Clone)]
enum T {
    V(&'static str),
    C(&'static str),
    A(Box<T>, Vec<T>),
    Pi(&'static str, Box<T>, Box<T>),
    Lam(&'static str, Box<T>, Box<T>),
    Sort(u32),
    Nat(u64),
}
use T::*;

fn v(x: &'static str) -> T {
    V(x)
}
fn c(x: &'static str) -> T {
    C(x)
}
fn ap(f: T, args: Vec<T>) -> T {
    A(Box::new(f), args)
}
fn app(f: &'static str, args: Vec<T>) -> T {
    ap(C(f), args)
}
fn pi(x: &'static str, t: T, b: T) -> T {
    Pi(x, Box::new(t), Box::new(b))
}
fn lam(x: &'static str, t: T, b: T) -> T {
    Lam(x, Box::new(t), Box::new(b))
}
fn nat() -> T {
    c("Nat")
}

struct Tc {
    st: Store,
    h: Hashing,
    names: HashMap<String, u32>,
    _dir: std::path::PathBuf,
}

impl Tc {
    fn new() -> Tc {
        static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "lcas-test-{}-{}",
            std::process::id(),
            N.fetch_add(1, std::sync::atomic::Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let st = Store::new(&dir, 1 << 16);
        Tc { st, h: Hashing::new(), names: HashMap::new(), _dir: dir }
    }

    fn name(&mut self, s: &str) -> u32 {
        if let Some(&n) = self.names.get(s) {
            return n;
        }
        // Dotted names become a chain of components.
        let mut pre = 0;
        for part in s.split('.') {
            pre = self.st.push_name(pre, part);
        }
        self.names.insert(s.to_string(), pre);
        pre
    }

    fn build(&mut self, t: &T, ctx: &mut Vec<&'static str>) -> u32 {
        match t {
            V(x) => {
                let p = ctx.iter().rposition(|y| y == x).unwrap_or_else(|| panic!("unbound {}", x));
                self.st.push(K::BVar, (ctx.len() - 1 - p) as u32, 0, 0)
            }
            C(x) => {
                let n = self.name(x);
                self.st.push(K::Const, n, 0, 0)
            }
            A(f, args) => {
                let mut e = self.build(f, ctx);
                for a in args {
                    let ea = self.build(a, ctx);
                    e = self.st.push(K::App, e, ea, 0);
                }
                e
            }
            Pi(x, ty, b) | Lam(x, ty, b) => {
                let et = self.build(ty, ctx);
                ctx.push(x);
                let eb = self.build(b, ctx);
                ctx.pop();
                let k = if matches!(t, Pi(..)) { K::Pi } else { K::Lam };
                self.st.push(k, et, eb, 0)
            }
            Sort(l) => self.st.push(K::Sort, *l, 0, 0),
            Nat(n) => {
                let li = self.st.push_lit(crate::hash::Hasher::new(b"nat").bytes(n.to_string().as_bytes()).done());
                self.st.push(K::NatLit, li, 0, 0)
            }
        }
    }

    /// `∀ binders, concl`
    fn stmt(&mut self, binders: &[(&'static str, T)], concl: T) -> u32 {
        let mut t = concl;
        for (x, ty) in binders.iter().rev() {
            t = pi(x, ty.clone(), t);
        }
        self.build(&t, &mut Vec::new())
    }

    fn thm_decl(&mut self, name: &str, ty: u32, lps: Vec<u32>) -> Decl {
        let n = self.name(name);
        let val = self.st.push(K::Sort, 0, 0, 0);
        Decl { kind: DeclKind::Thm, name: n, level_params: lps, ty, value: Some(val), extra: String::new(), types: vec![], ctors: vec![], recs: vec![] }
    }

    fn thm(&mut self, name: &str, binders: &[(&'static str, T)], concl: T) -> (H, Canon, Vec<Canon>) {
        let ty = self.stmt(binders, concl);
        let d = self.thm_decl(name, ty, vec![]);
        let content = self.h.declare(&self.st, &d);
        let (whole, clauses) = self.h.statement(&self.st, &d);
        (content, whole, clauses)
    }
}

// ---------------------------------------------------------------- L0

#[test]
fn l0_ignores_binder_names_and_info() {
    let mut t = Tc::new();
    let a = t.stmt(&[("x", nat())], app("P", vec![v("x")]));
    let b = t.stmt(&[("y", nat())], app("P", vec![v("y")]));
    // Same shape with implicit binder info.
    let ib = t.st.a(b);
    let bb = t.st.b(b);
    let b2 = t.st.push(K::Pi, ib, bb, 1);
    t.h.set_context_pub(&[]);
    let (ha, hb, hb2) = (t.h.l0(&t.st, a), t.h.l0(&t.st, b), t.h.l0(&t.st, b2));
    assert_eq!(ha, hb);
    assert_eq!(ha, hb2);
}

#[test]
fn l0_distinguishes_structure() {
    let mut t = Tc::new();
    let a = t.stmt(&[("x", nat()), ("y", nat())], app("R", vec![v("x"), v("y")]));
    let b = t.stmt(&[("x", nat()), ("y", nat())], app("R", vec![v("y"), v("x")]));
    t.h.set_context_pub(&[]);
    assert_ne!(t.h.l0(&t.st, a), t.h.l0(&t.st, b));
}

#[test]
fn l0_theorems_are_their_statement() {
    let mut t = Tc::new();
    let (ha, _, _) = t.thm("foo", &[("x", nat())], app("P", vec![v("x")]));
    let (hb, _, _) = t.thm("bar", &[("y", nat())], app("P", vec![v("y")]));
    assert_eq!(ha, hb, "renamed theorem with the same statement must share content");
    // A term mentioning foo hashes like the same term mentioning bar.
    let ea = t.build(&app("Q", vec![c("foo")]), &mut vec![]);
    let eb = t.build(&app("Q", vec![c("bar")]), &mut vec![]);
    t.h.set_context_pub(&[]);
    assert_eq!(t.h.l0(&t.st, ea), t.h.l0(&t.st, eb));
}

#[test]
fn l0_universe_parameters_are_positional() {
    let mut t = Tc::new();
    let (u, w) = (t.name("u"), t.name("w"));
    t.st.set_level(1, Level::Param(u));
    t.st.set_level(2, Level::Param(w));
    let a = t.stmt(&[("α", Sort(1))], app("P", vec![v("α")]));
    let b = t.stmt(&[("β", Sort(2))], app("P", vec![v("β")]));
    let da = t.thm_decl("a", a, vec![u]);
    let db = t.thm_decl("b", b, vec![w]);
    assert_eq!(t.h.declare(&t.st, &da), t.h.declare(&t.st, &db));
}

#[test]
fn l0_inductives_are_generative() {
    let mut t = Tc::new();
    let mk = |t: &mut Tc, name: &str| -> H {
        let ty = t.build(&Sort(0), &mut vec![]);
        let n = t.name(name);
        let d = Decl {
            kind: DeclKind::Inductive,
            name: n,
            level_params: vec![],
            ty,
            value: None,
            extra: String::new(),
            types: vec![IndType { name: n, nparams: 0, nindices: 0, ty }],
            ctors: vec![],
            recs: vec![],
        };
        t.h.declare(&t.st, &d)
    };
    let (a, b) = (mk(&mut t, "Empty1"), mk(&mut t, "Empty2"));
    assert_ne!(a, b, "structurally identical inductive types with different names are different types");
}

#[test]
fn l0_definitions_merge_by_content() {
    let mut t = Tc::new();
    let mk = |t: &mut Tc, name: &str| -> H {
        let ty = t.build(&pi("x", nat(), nat()), &mut vec![]);
        let val = t.build(&lam("x", nat(), app("Nat.succ", vec![v("x")])), &mut vec![]);
        let n = t.name(name);
        let d = Decl { kind: DeclKind::Def, name: n, level_params: vec![], ty, value: Some(val), extra: "\"safe\"".into(), types: vec![], ctors: vec![], recs: vec![] };
        t.h.declare(&t.st, &d)
    };
    let (a, b) = (mk(&mut t, "f"), mk(&mut t, "g"));
    assert_eq!(a, b);
}

// ---------------------------------------------------------------- L1

fn le(a: T, b: T) -> T {
    app("LE.le", vec![a, b])
}
fn eq(a: T, b: T) -> T {
    app("Eq", vec![a, b])
}

#[test]
fn l1_binder_permutation_is_invisible() {
    let mut t = Tc::new();
    let (c1, a, _) = t.thm(
        "antisymm",
        &[("a", nat()), ("b", nat()), ("h1", le(v("a"), v("b"))), ("h2", le(v("b"), v("a")))],
        eq(v("a"), v("b")),
    );
    // Same lemma with the binders reordered: b first, hypotheses swapped.
    let (c2, b, _) = t.thm(
        "antisymm'",
        &[("b", nat()), ("a", nat()), ("h2", le(v("b"), v("a"))), ("h1", le(v("a"), v("b")))],
        eq(v("a"), v("b")),
    );
    assert_ne!(c1, c2, "L0 sees the reordering");
    assert_eq!(a.stmt, b.stmt, "L1 does not");
    // a is v0 and b is v1 in both, wherever they sit.
    assert_eq!(a.roles[0], Role::Num(0));
    assert_eq!(a.roles[1], Role::Num(1));
    assert_eq!(b.roles[0], Role::Num(1));
    assert_eq!(b.roles[1], Role::Num(0));
}

#[test]
fn l1_does_not_merge_different_statements() {
    let mut t = Tc::new();
    let (_, a, _) = t.thm("antisymm", &[("a", nat()), ("b", nat()), ("h1", le(v("a"), v("b"))), ("h2", le(v("b"), v("a")))], eq(v("a"), v("b")));
    let (_, b, _) = t.thm("refl2", &[("a", nat()), ("b", nat()), ("h1", le(v("a"), v("a"))), ("h2", le(v("b"), v("b")))], eq(v("a"), v("b")));
    assert_ne!(a.stmt, b.stmt);
    assert_eq!(a.key, b.key, "same conclusion and variable types");
    assert_ne!(a.comps, b.comps);
}

#[test]
fn l1_numbering_closes_over_binder_types() {
    let mut t = Tc::new();
    // ∀ (n : Nat) (x : Fin n), Q x  — n is reached through x's type.
    let (_, a, _) = t.thm("fin", &[("n", nat()), ("x", app("Fin", vec![v("n")]))], app("Q", vec![v("x")]));
    assert_eq!(a.roles, vec![Role::Num(1), Role::Num(0)]);
    assert!(a.comps.is_empty());
}

#[test]
fn l1_symmetric_statements_are_alpha_equivalent() {
    let mut t = Tc::new();
    let add = |x: T, y: T| app("HAdd.hAdd", vec![x, y]);
    let (_, a, _) = t.thm("c1", &[("a", nat()), ("b", nat())], eq(add(v("a"), v("b")), add(v("b"), v("a"))));
    let (_, b, _) = t.thm("c2", &[("a", nat()), ("b", nat())], eq(add(v("b"), v("a")), add(v("a"), v("b"))));
    assert_eq!(a.stmt, b.stmt);
}

#[test]
fn l1_nested_binders_in_the_conclusion() {
    let mut t = Tc::new();
    // ∀ a, ∃ y, R a y   vs   the same with the outer binder renamed.
    let ex = |x: &'static str, body: T| app("Exists", vec![lam(x, nat(), body)]);
    let (_, a, _) = t.thm("e1", &[("a", nat())], ex("y", app("R", vec![v("a"), v("y")])));
    let (_, b, _) = t.thm("e2", &[("z", nat())], ex("w", app("R", vec![v("z"), v("w")])));
    let (_, c_, _) = t.thm("e3", &[("a", nat())], ex("y", app("R", vec![v("y"), v("a")])));
    assert_eq!(a.stmt, b.stmt);
    assert_ne!(a.stmt, c_.stmt);
}

// ---------------------------------------------------------- components

#[test]
fn components_extra_hypothesis_anywhere_is_a_superset() {
    let mut t = Tc::new();
    let d = |x: T| app("D", vec![x]);
    let p = |x: T| app("P", vec![x]);
    let r = |x: T, y: T| app("R", vec![x, y]);
    let (_, foo, _) = t.thm("foo", &[("a", nat()), ("b", nat()), ("h1", le(v("a"), v("b"))), ("h2", p(v("b")))], r(v("a"), v("b")));
    let (_, alt, _) = t.thm(
        "foo_alt",
        &[("a", nat()), ("hD", d(v("a"))), ("b", nat()), ("h1", le(v("a"), v("b"))), ("h2", p(v("b")))],
        r(v("a"), v("b")),
    );
    assert_eq!(foo.key, alt.key);
    assert_eq!(alt.comps.len(), foo.comps.len() + 1);
    assert!(subset(&foo.comps, &alt.comps));
}

#[test]
fn components_unrelated_hypothesis_only_variable_does_not_disturb() {
    let mut t = Tc::new();
    let lt = |x: T, y: T| app("LT.lt", vec![x, y]);
    let p = |x: T| app("P", vec![x]);
    let q = |x: T| app("Q", vec![x]);
    let dvd = |x: T, y: T| app("Dvd.dvd", vec![x, y]);
    let (_, foo, _) = t.thm("foo", &[("a", nat()), ("m", nat()), ("hm", lt(v("a"), v("m"))), ("hp", p(v("m")))], q(v("a")));
    let (_, alt, _) = t.thm(
        "foo_alt",
        &[("a", nat()), ("k", nat()), ("hk", dvd(v("k"), v("a"))), ("m", nat()), ("hm", lt(v("a"), v("m"))), ("hp", p(v("m")))],
        q(v("a")),
    );
    assert_eq!(foo.key, alt.key);
    assert_eq!(foo.comps.len(), 1, "m with its two hypotheses is one component");
    assert_eq!(alt.comps.len(), 2);
    assert!(subset(&foo.comps, &alt.comps));
    // The m-component itself is independent of binder order.
    let (_, perm, _) = t.thm("foo_perm", &[("m", nat()), ("hp", p(v("m"))), ("a", nat()), ("hm", lt(v("a"), v("m")))], q(v("a")));
    assert_eq!(foo.stmt, perm.stmt);
}

#[test]
fn components_constraint_on_existing_variable_changes_it() {
    let mut t = Tc::new();
    let lt = |x: T, y: T| app("LT.lt", vec![x, y]);
    let p = |x: T| app("P", vec![x]);
    let q = |x: T| app("Q", vec![x]);
    let ne0 = |x: T| app("Ne", vec![x, Nat(0)]);
    let (_, foo, _) = t.thm("foo", &[("a", nat()), ("m", nat()), ("hm", lt(v("a"), v("m"))), ("hp", p(v("m")))], q(v("a")));
    let (_, alt, _) =
        t.thm("foo_alt", &[("a", nat()), ("m", nat()), ("hm", lt(v("a"), v("m"))), ("hp", p(v("m"))), ("h0", ne0(v("m")))], q(v("a")));
    assert_eq!(foo.key, alt.key);
    assert!(!subset(&foo.comps, &alt.comps), "documented limitation: needs component embedding");
}

#[test]
fn components_ties_are_counted() {
    let mut t = Tc::new();
    let p = |x: T| app("P", vec![x]);
    let q = |x: T| app("Q", vec![x]);
    let r = |x: T, y: T| app("R", vec![x, y]);
    // m1, m2 occur only in hypotheses with identical provisional shapes.
    let (_, a, _) = t.thm(
        "tie",
        &[("a", nat()), ("m1", nat()), ("m2", nat()), ("h1", p(v("m1"))), ("h2", p(v("m2"))), ("h3", r(v("m1"), v("m2")))],
        q(v("a")),
    );
    assert!(a.ties > 0);
}

// -------------------------------------------------------------- clauses

#[test]
fn clauses_split_conjunctions() {
    let mut t = Tc::new();
    let and = t.name("And");
    t.h.set_and_name(and);
    let p = |x: T| app("P", vec![x]);
    let q = |x: T| app("Q", vec![x]);
    let (_, both, clauses) = t.thm("both", &[("a", nat())], app("And", vec![p(v("a")), q(v("a"))]));
    let (_, onlyp, none) = t.thm("onlyp", &[("a", nat())], p(v("a")));
    assert!(none.is_empty(), "no split without a conjunction");
    assert_eq!(clauses.len(), 2);
    assert_ne!(both.key, onlyp.key);
    assert_eq!(clauses[0].key, onlyp.key, "the first conjunct is the same clause as onlyp");
    assert_eq!(clauses[0].comps, onlyp.comps);
}

#[test]
fn clauses_binders_of_sibling_conjuncts_become_components() {
    let mut t = Tc::new();
    let and = t.name("And");
    t.h.set_and_name(and);
    let p = |x: T| app("P", vec![x]);
    let (_, _, clauses) = t.thm("pair", &[("a", nat()), ("b", nat())], app("And", vec![p(v("a")), p(v("b"))]));
    // Each clause numbers its own variable; the other is a dead component.
    assert_eq!(clauses[0].key, clauses[1].key);
    assert_eq!(clauses[0].comps.len(), 1);
}

// ---------------------------------------------------------- subsumption

#[test]
fn subsumption_multiset_inclusion() {
    assert!(subset(&[], &[1, 2]));
    assert!(subset(&[1, 2], &[1, 2, 3]));
    assert!(subset(&[2, 2], &[1, 2, 2]));
    assert!(!subset(&[2, 2], &[1, 2, 3]));
    assert!(!subset(&[4], &[1, 2, 3]));
}

#[test]
fn subsumption_bucket_relations() {
    // classes: {}, {1}, {1,2}, {1,3}, {1,2,3}
    let classes: Vec<Vec<H>> = vec![vec![], vec![1], vec![1, 2], vec![1, 3], vec![1, 2, 3]];
    let r = analyze_bucket(&classes, &vec![false; classes.len()], 50);
    assert_eq!(r.general[0], None);
    assert_eq!(r.general[1], Some(0));
    assert_eq!(r.general[4], Some(0), "most general subsumer is the empty class");
    assert_eq!(r.n_general[4], 4);
    assert!(r.near.contains(&(2, 3)), "{{1,2}} and {{1,3}} differ in one component");
    assert!(!r.near.contains(&(1, 2)), "different sizes are not near pairs");
}

#[test]
fn subsumption_inverted_index_agrees_with_brute_force() {
    // Force the inverted-index path with > 4000 classes and compare.
    let mut rng = permute::Rng::new(7);
    let mut classes: Vec<Vec<H>> = (0..9000)
        .map(|_| {
            let n = rng.below(6);
            let mut c: Vec<H> = (0..n).map(|_| rng.below(40) as H).collect();
            c.sort();
            c
        })
        .collect();
    classes.sort();
    classes.dedup();
    assert!(classes.len() > 4000, "must exercise the inverted-index path, got {}", classes.len());
    let small = classes;
    let r = analyze_bucket(&small, &vec![false; small.len()], 50);
    for (b, cb) in small.iter().enumerate() {
        let n = small.iter().enumerate().filter(|&(a, ca)| a != b && ca.len() < cb.len() && subset(ca, cb)).count();
        assert_eq!(r.n_general[b] as usize, n, "class {:?}", cb);
    }
}

#[test]
fn subsumption_prefers_written_subsumers() {
    // {} is generated-only, {1} is written: the written one is preferred
    // even though {} is more general.
    let classes: Vec<Vec<H>> = vec![vec![], vec![1], vec![1, 2]];
    let r = analyze_bucket(&classes, &[false, true, false], 50);
    assert_eq!(r.general[2], Some(1));
    assert_eq!(r.n_general[2], 2);
}

#[test]
fn report_name_classes() {
    assert!(is_generated("_private.Mathlib.Foo.0.Commute.mul_pow._simp_1_3"));
    assert!(is_generated("LinearMap.mk₂._proof_1"));
    assert!(is_generated("Nat.add.match_1"));
    assert!(is_generated("foo.eq_1"));
    assert!(is_generated("foo.eq_def"));
    assert!(is_generated("LinearMap.definition._proof_2._@.Mathlib.X.3313153336._hygCtx._hyg.2"));
    assert!(is_generated("New.diagonal_blocks_mul_radical._abel_1_1"));
    assert!(!is_generated("_private.Lib.X.0.New.star_inequality"), "privacy is not generation");
    assert!(!is_generated("New.star_inequality"));
    assert!(!is_generated("Nat.eq_zero_of_le_zero"), "eq_ followed by words is a real name");
    assert!(!is_generated("proof_irrel_heq"));
    assert_eq!(unprivate("_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.exists_rep"), "New.GaloisRep.exists_rep");
    let p = vec!["New.".to_string()];
    assert!(is_project("_private.Lib.X.0.New.foo", &p));
    assert!(is_project("New.foo", &p));
    assert!(!is_project("Newton.foo", &p));
    assert!(!is_project("_private.Mathlib.X.0.foo", &p));
}

// ----------------------------------------------------------- self-check

#[test]
fn selfcheck_random_permutations() {
    let mut t = Tc::new();
    let lt = |x: T, y: T| app("LT.lt", vec![x, y]);
    let p = |x: T| app("P", vec![x]);
    let ty = t.stmt(
        &[
            ("n", nat()),
            ("m", nat()),
            ("x", app("Fin", vec![v("n")])),
            ("h1", lt(v("n"), v("m"))),
            ("k", nat()),
            ("h2", p(v("k"))),
            ("h3", lt(v("k"), v("m"))),
        ],
        app("Q", vec![v("x"), v("m")]),
    );
    let mut rng = permute::Rng::new(42);
    let mut same = 0;
    for _ in 0..200 {
        match permute::check(&mut t.st, &mut t.h, ty, &[], &mut rng) {
            permute::Outcome::Same => same += 1,
            permute::Outcome::Identity => {}
            permute::Outcome::Mismatch(m) => panic!("{}", m),
        }
    }
    assert!(same > 100);
}

// -------------------------------------------------------------- bridges

mod bridges {
    use super::*;
    use crate::bridge::{map_positions, verify, Emitter, Side};
    use crate::parse::{parse_line, Rec_};

    fn side(t: &mut Tc, name: &str, binders: &[(&'static str, T)], concl: T) -> (Side, Canon) {
        let ty = t.stmt(binders, concl);
        let d = t.thm_decl(name, ty, vec![]);
        t.h.declare(&t.st, &d);
        let (whole, _) = t.h.statement(&t.st, &d);
        (Side { name: d.name, ty, lps: vec![] }, whole)
    }

    #[test]
    fn permuted_statement_bridges() {
        let mut t = Tc::new();
        let (a, ca) = side(&mut t, "A", &[("a", nat()), ("b", nat()), ("h1", le(v("a"), v("b"))), ("h2", le(v("b"), v("a")))], eq(v("a"), v("b")));
        let (b, cb) = side(&mut t, "B", &[("b", nat()), ("a", nat()), ("h2", le(v("b"), v("a"))), ("h1", le(v("a"), v("b")))], eq(v("a"), v("b")));
        let m = map_positions(&ca, &cb).expect("maps");
        assert_eq!(m, vec![1, 0, 3, 2]);
        assert!(verify(&t.st, &mut t.h, &a, &b, &m));
        let mut sw = m.clone();
        sw.swap(0, 1);
        assert!(!verify(&t.st, &mut t.h, &a, &b, &sw), "a swapped mapping must fail the structural check");
    }

    #[test]
    fn subsumption_bridges_and_ignores_extra_binders() {
        let mut t = Tc::new();
        let d = |x: T| app("D", vec![x]);
        let p = |x: T| app("P", vec![x]);
        let r = |x: T, y: T| app("R", vec![x, y]);
        let (a, ca) = side(&mut t, "foo", &[("a", nat()), ("b", nat()), ("h1", le(v("a"), v("b"))), ("h2", p(v("b")))], r(v("a"), v("b")));
        let (b, cb) = side(
            &mut t,
            "foo_alt",
            &[("a", nat()), ("hD", d(v("a"))), ("b", nat()), ("h1", le(v("a"), v("b"))), ("h2", p(v("b")))],
            r(v("a"), v("b")),
        );
        let m = map_positions(&ca, &cb).expect("maps");
        assert_eq!(m, vec![0, 2, 3, 4], "hD (position 1) is not used");
        assert!(verify(&t.st, &mut t.h, &a, &b, &m));
        // The other direction is not a subsumption.
        assert!(map_positions(&cb, &ca).is_none());
    }

    #[test]
    fn different_conclusions_do_not_map() {
        let mut t = Tc::new();
        let p = |x: T| app("P", vec![x]);
        let q = |x: T| app("Q", vec![x]);
        let (_, ca) = side(&mut t, "A", &[("a", nat())], p(v("a")));
        let (_, cb) = side(&mut t, "B", &[("a", nat())], q(v("a")));
        assert!(map_positions(&ca, &cb).is_none());
    }

    #[test]
    fn emitted_records_parse_back() {
        let mut t = Tc::new();
        let (a, ca) = side(&mut t, "A", &[("a", nat()), ("b", nat()), ("h1", le(v("a"), v("b")))], le(v("a"), v("b")));
        let (b, cb) = side(&mut t, "B", &[("b", nat()), ("a", nat()), ("h1", le(v("a"), v("b")))], le(v("a"), v("b")));
        let m = map_positions(&ca, &cb).unwrap();
        let mut buf = Vec::new();
        {
            let mut em = Emitter::new(&mut buf, &t.st);
            em.bridge(&t.st, &t.h, "b0", &a, &b, &m);
        }
        let text = String::from_utf8(buf).unwrap();
        let mut decls = Vec::new();
        for line in text.lines() {
            if let Rec_::Decl(d) = parse_line(&mut t.st, line.as_bytes()) {
                decls.push(d);
            }
        }
        assert_eq!(decls.len(), 1);
        let d = &decls[0];
        assert_eq!(t.st.name(d.name), "LcasBridge.b0");
        assert_eq!(d.ty, b.ty, "the bridge proves B's statement");
        // value = fun _ _ _ => A (bvar for a) (bvar for b) (bvar for h1)
        let mut e = d.value.unwrap();
        for _ in 0..3 {
            assert_eq!(t.st.kind(e), K::Lam);
            e = t.st.b(e);
        }
        let mut args = Vec::new();
        let head = t.st.app_spine(e, &mut args);
        assert_eq!(t.st.kind(head), K::Const);
        assert_eq!(t.st.a(head), a.name);
        let idx: Vec<u32> = args.iter().map(|&x| t.st.a(x)).collect();
        // B binders: b=0, a=1, h1=2 under 3 lambdas: a -> bvar 1, b -> bvar 2, h1 -> bvar 0.
        assert_eq!(idx, vec![1, 2, 0]);
    }
}

// ------------------------------------------------------------ fragments

mod fragments {
    use super::*;

    fn mark_prop(t: &mut Tc, names: &[&str]) {
        for n in names {
            let id = t.name(n) as usize;
            t.h.sh.prop.set(id, true);
        }
    }

    fn proof_decl(t: &mut Tc, name: &str, value: &T) -> Decl {
        let ty = t.build(&Sort(0), &mut vec![]);
        let val = t.build(value, &mut vec![]);
        let n = t.name(name);
        Decl { kind: DeclKind::Thm, name: n, level_params: vec![], ty, value: Some(val), extra: String::new(), types: vec![], ctors: vec![], recs: vec![] }
    }

    #[test]
    fn have_is_found_with_its_context_and_matches_a_lemma() {
        let mut t = Tc::new();
        mark_prop(&mut t, &["P", "Q"]);
        let p = |x: T| app("P", vec![x]);
        let q = |x: T| app("Q", vec![x]);
        // fun (a : Nat) (h : P a) => (fun (h2 : Q a) => h2) (pf a h)
        let value = lam("a", nat(), lam("h", p(v("a")), ap(lam("h2", q(v("a")), v("h2")), vec![app("pf", vec![v("a"), v("h")])])));
        let d = proof_decl(&mut t, "user", &value);
        let mut out = Vec::new();
        t.h.fragments(&t.st, &d, 256, &mut out);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].kind, b'h');
        assert_eq!(out[0].depth, 2);
        assert_eq!(out[0].canon.comps.len(), 1, "h : P a is available context");
        assert_eq!(t.st.name(out[0].via), "pf", "the have is proved by applying pf");
        // The lemma ∀ a, Q a has the same key and no components: it proves the have.
        let (_, lemma, _) = t.thm("lemma", &[("a", nat())], q(v("a")));
        assert_eq!(lemma.key, out[0].canon.key);
        assert!(subset(&lemma.comps, &out[0].canon.comps));
    }

    #[test]
    fn data_lets_are_not_claims() {
        let mut t = Tc::new();
        mark_prop(&mut t, &["P"]);
        // fun (a : Nat) => let x : Nat := a; (fun (h : P x) => h) (pf x)
        // The DSL has no let, so the Let node is assembled by hand.
        let a_ty = t.build(&nat(), &mut vec![]);
        let let_ty = t.build(&nat(), &mut vec!["a"]);
        let let_val = t.build(&v("a"), &mut vec!["a"]);
        let body = t.build(&ap(lam("h", app("P", vec![v("x")]), v("h")), vec![app("pf", vec![v("x")])]), &mut vec!["a", "x"]);
        let le_ = t.st.push(K::Let, let_ty, let_val, body);
        let val = t.st.push(K::Lam, a_ty, le_, 0);
        let ty = t.build(&Sort(0), &mut vec![]);
        let n = t.name("user2");
        let d = Decl { kind: DeclKind::Thm, name: n, level_params: vec![], ty, value: Some(val), extra: String::new(), types: vec![], ctors: vec![], recs: vec![] };
        let mut out = Vec::new();
        t.h.fragments(&t.st, &d, 256, &mut out);
        assert_eq!(out.len(), 1, "only the propositional have, not the data let");
        assert_eq!(out[0].kind, b'h');
        assert_eq!(out[0].depth, 2, "context is a and the let-bound x");
    }

    #[test]
    fn large_contexts_are_skipped_and_counted() {
        let mut t = Tc::new();
        mark_prop(&mut t, &["P"]);
        let value = lam("a", nat(), lam("b", nat(), ap(lam("h", app("P", vec![v("a")]), v("h")), vec![app("pf", vec![v("a")])])));
        let d = proof_decl(&mut t, "user3", &value);
        let mut out = Vec::new();
        let skipped = t.h.fragments(&t.st, &d, 1, &mut out);
        assert_eq!((out.len(), skipped), (0, 1));
    }
}

#[test]
fn library_file_overrides_prefixes() {
    // Thread-local, so other tests keep the prefix behaviour.
    use crate::report::{is_project, set_library};
    let lib: rustc_hash::FxHashSet<String> = ["Nat.succ_le", "Real.pi"].iter().map(|s| s.to_string()).collect();
    set_library(lib);
    let none: Vec<String> = vec![];
    assert!(!is_project("Nat.succ_le", &none));
    assert!(is_project("Nat.my_new_lemma", &none), "project lemmas in library namespaces");
    assert!(is_project("GlobalTheory.foo", &none));
    assert!(!is_project("_private.Mathlib.X.0.Real.pi", &none));
}

// ---------------------------------------------------------------- graph

mod content_nodes {
    use crate::dom::NONE;
    use crate::graph::{analyse, DeclRow};
    use crate::nodes::{Labels, Nodes};

    /// Rows in export order: (name, key). Keys starting with 's' are
    /// theorem statements, anything else definition contents.
    fn rows(spec: &[(&str, &str)]) -> Vec<DeclRow> {
        let h = |k: &str| k.bytes().fold(7u128, |a, b| a.wrapping_mul(131).wrapping_add(b as u128));
        spec.iter()
            .map(|(n, k)| DeclRow { name: n.to_string(), kind: if k.starts_with('s') { "thm" } else { "def" }.into(), key: (k.starts_with('s'), h(k)) })
            .collect()
    }
    fn idx(d: &[DeclRow], n: &str) -> u32 {
        d.iter().position(|r| r.name == n).unwrap() as u32
    }
    fn e(d: &[DeclRow], pairs: &[(&str, &str)]) -> Vec<(u32, u32)> {
        pairs.iter().map(|(a, b)| (idx(d, a), idx(d, b))).collect()
    }
    fn node(d: &[DeclRow], g: &Nodes, n: &str) -> u32 {
        g.of_decl[idx(d, n) as usize]
    }
    fn idom_of(d: &[DeclRow], g: &Nodes, of: &str) -> u32 {
        let a = analyse(g.n, &g.edges, node(d, g, "root"));
        let p = a.tree.idom[node(d, g, of) as usize];
        assert!(p != NONE);
        p
    }

    #[test]
    fn same_content_is_one_node_whatever_the_name() {
        let d = rows(&[("A", "sA"), ("A2", "sA"), ("f", "cF"), ("f2", "cF"), ("g", "cG"), ("root", "sR")]);
        let g = Nodes::build(&d, &[]);
        assert_eq!(g.n, 4);
        assert_eq!(node(&d, &g, "A"), node(&d, &g, "A2"));
        assert_eq!(node(&d, &g, "f"), node(&d, &g, "f2"));
        assert_eq!(g.members(node(&d, &g, "A")), &[0, 1], "members in export order, representative first");
        assert_eq!(g.rep[node(&d, &g, "f") as usize], idx(&d, "f"));
    }

    #[test]
    fn a_theorem_and_a_definition_never_merge() {
        // Same hash value, but one is a statement and the other a content.
        let mut d = rows(&[("t", "sX"), ("c", "cY")]);
        d[1].key.1 = d[0].key.1;
        assert_eq!(Nodes::build(&d, &[]).n, 2);
    }

    /// The shape found in the original proof: copy 1 of P proves Q, and Q
    /// proves copy 2 of P. Merging by name-level edges gives P -> Q -> P;
    /// with the representative's edges only, P is copy 1 and has no edge to Q.
    #[test]
    fn copies_proved_from_each_other_do_not_make_a_cycle() {
        let d = rows(&[("P1", "sP"), ("Q", "sQ"), ("P2", "sP"), ("root", "sR")]);
        let g = Nodes::build(&d, &e(&d, &[("Q", "P1"), ("P2", "Q"), ("root", "P2")]));
        let (p, q, r) = (node(&d, &g, "P1"), node(&d, &g, "Q"), node(&d, &g, "root"));
        assert_eq!(g.edges, vec![(q, p), (r, p)]);
    }

    #[test]
    fn only_the_representatives_proof_counts() {
        // P2 restates P1 with a different proof (via Y); Y is not needed.
        let d = rows(&[("X", "sX"), ("Y", "sY"), ("P1", "sP"), ("P2", "sP"), ("root", "sR")]);
        let g = Nodes::build(&d, &e(&d, &[("P1", "X"), ("P2", "Y"), ("root", "P2")]));
        let a = analyse(g.n, &g.edges, node(&d, &g, "root"));
        assert!(a.tree.subtree[node(&d, &g, "X") as usize] > 0);
        assert_eq!(a.tree.subtree[node(&d, &g, "Y") as usize], 0, "Y only served a redundant proof");
    }

    /// root uses u1 and u2; u1 needs A, u2 needs A2, a copy of A; A uses L.
    /// As content, there is one A, and L is its private support.
    #[test]
    fn duplicates_give_ownership_back() {
        let d = rows(&[("L", "sL"), ("A", "sA"), ("A2", "sA"), ("u1", "s1"), ("u2", "s2"), ("root", "sR")]);
        let g = Nodes::build(&d, &e(&d, &[("root", "u1"), ("root", "u2"), ("u1", "A"), ("u2", "A2"), ("A", "L"), ("A2", "L")]));
        assert_eq!(idom_of(&d, &g, "L"), node(&d, &g, "A"));
        let a = analyse(g.n, &g.edges, node(&d, &g, "root"));
        assert_eq!(a.tree.subtree[node(&d, &g, "A") as usize], 2, "A (both names) and L");
    }

    /// A wrapper restating what it wraps is the same node: no spine steps.
    #[test]
    fn wrapper_chains_collapse() {
        let d = rows(&[("core", "sC"), ("core_alt", "sC"), ("core_alt_alt", "sC"), ("root", "sR")]);
        let g = Nodes::build(&d, &e(&d, &[("root", "core_alt_alt"), ("core_alt_alt", "core_alt"), ("core_alt", "core")]));
        assert_eq!(g.n, 2);
        let a = analyse(g.n, &g.edges, node(&d, &g, "root"));
        assert_eq!(a.tree.depth[node(&d, &g, "core") as usize], 1);
    }

    /// A copy used directly by the root makes the statement reachable
    /// without M: M no longer dominates it.
    #[test]
    fn merging_can_remove_unnecessary_dominators() {
        let d = rows(&[("X", "sX"), ("B", "sB"), ("B2", "sB"), ("M", "sM"), ("root", "sR")]);
        let g = Nodes::build(&d, &e(&d, &[("root", "M"), ("M", "B"), ("B", "X"), ("root", "B2"), ("B2", "X")]));
        assert_eq!(idom_of(&d, &g, "B"), node(&d, &g, "root"));
    }

    /// Generated helpers are content like anything else: two definitions'
    /// `_proof_1` with the same statement are one node, used by both.
    #[test]
    fn generated_helpers_are_shared_content() {
        let d = rows(&[("foo._proof_1", "sP"), ("foo", "cF"), ("bar._proof_1", "sP"), ("bar", "cB")]);
        let g = Nodes::build(&d, &e(&d, &[("foo", "foo._proof_1"), ("bar", "bar._proof_1")]));
        let p = node(&d, &g, "foo._proof_1");
        assert_eq!(p, node(&d, &g, "bar._proof_1"));
        assert_eq!(g.edges, vec![(node(&d, &g, "foo"), p), (node(&d, &g, "bar"), p)]);
    }

    #[test]
    fn labels_prefer_a_written_name_and_follow_the_representative() {
        let d = rows(&[("Lib.foo._simp_1", "sF"), ("Lib.foo", "sF"), ("Proj.foo'", "sF"), ("Proj.g._proof_1", "sG")]);
        let g = Nodes::build(&d, &[]);
        let l = Labels::new(&g, &d, |n| n.starts_with("Proj."));
        let f = node(&d, &g, "Lib.foo") as usize;
        assert_eq!(d[l.name[f] as usize].name, "Lib.foo", "first hand-written member");
        assert!(!l.project[f], "a project restatement of a library fact is the library fact");
        let p = node(&d, &g, "Proj.g._proof_1") as usize;
        assert!(l.project[p] && !l.written[p]);
        // The upstream name wins even when the project's copy came first.
        let d = rows(&[("Proj.rhOfAll", "sR"), ("Proj.rh._proof_1", "sR"), ("riemannHypothesis", "sR")]);
        let g = Nodes::build(&d, &[]);
        let l = Labels::new(&g, &d, |n| n.starts_with("Proj."));
        assert_eq!(d[l.name[0] as usize].name, "riemannHypothesis");
        assert!(l.project[0], "the proof used is the project's");
    }

    /// Random graphs with random duplicate keys: the node graph is acyclic,
    /// every edge goes to an earlier node, members partition the
    /// declarations, and node edges are exactly the representatives' edges.
    #[test]
    fn random_graphs_give_acyclic_content_graphs() {
        let mut seed = 0x2545F4914F6CDD1Du64;
        let mut rnd = |m: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % m
        };
        for _ in 0..40 {
            let n = 30 + rnd(60) as usize;
            let keys = 5 + rnd(n as u64) as usize;
            let d: Vec<DeclRow> = (0..n)
                .map(|i| {
                    let k = rnd(keys as u64);
                    DeclRow { name: format!("d{}", i), kind: String::new(), key: (k % 2 == 0, k as u128) }
                })
                .collect();
            let mut ed = Vec::new();
            for s in 1..n as u32 {
                for _ in 0..rnd(4) {
                    ed.push((s, rnd(s as u64) as u32));
                }
            }
            let g = Nodes::build(&d, &ed);
            assert!(g.edges.iter().all(|&(a, b)| a > b));
            let mut seen = vec![false; n];
            for v in 0..g.n as u32 {
                let m = g.members(v);
                assert_eq!(m[0], g.rep[v as usize]);
                for &i in m {
                    assert!(!seen[i as usize]);
                    seen[i as usize] = true;
                    assert_eq!(d[i as usize].key, d[m[0] as usize].key);
                }
            }
            assert!(seen.iter().all(|&x| x));
            let mut want: Vec<(u32, u32)> = ed
                .iter()
                .filter(|&&(s, _)| g.rep[g.of_decl[s as usize] as usize] == s)
                .map(|&(s, t)| (g.of_decl[s as usize], g.of_decl[t as usize]))
                .filter(|(a, b)| a != b)
                .collect();
            want.sort_unstable();
            want.dedup();
            assert_eq!(g.edges, want);
        }
    }
}

#[test]
fn refs_collect_distinct_declarations() {
    let mut t = Tc::new();
    let (p, q, nat_) = (t.name("P"), t.name("Q"), t.name("Nat"));
    let mut refs = crate::graph::Refs::new(&t._dir, &t._dir, 1 << 16);
    refs.declare(&[nat_], 0);
    refs.declare(&[p], 1);
    refs.declare(&[q], 2);
    // ∀ a : Nat, P a → P a ∧ Q a   (P mentioned three times)
    let e = t.stmt(&[("a", nat()), ("h", app("P", vec![v("a")]))], app("And", vec![app("P", vec![v("a")]), app("Q", vec![v("a")])]));
    let mut out = Vec::new();
    refs.collect(&t.st, &[e], 3, &mut out);
    assert_eq!(out, vec![0, 1, 2], "And is undeclared and dropped; P once");
    // A declaration's own index is never an edge, and a second walk works
    // (the visited marks are per walk).
    refs.collect(&t.st, &[e], 1, &mut out);
    assert_eq!(out, vec![0, 2]);
}

// --------------------------------------------------------------- fanout

mod fanout {
    use crate::dom::Csr;
    use crate::fanout::{scc, Dag};
    use crate::permute::Rng;
    use std::collections::HashSet;

    fn ident(n: usize) -> Vec<u32> {
        (0..n as u32).collect()
    }

    fn dag(n: usize, e: &[(u32, u32)]) -> (Dag, Vec<u32>) {
        Dag::new(n, e, vec![1; n], vec![1; n])
    }

    #[test]
    fn child_depending_on_sibling_makes_shared() {
        // v -> a, v -> b, a -> b, b -> x, a -> y
        let (mut d, c) = dag(5, &[(0, 1), (0, 2), (1, 2), (2, 3), (1, 4)]);
        let f = d.fanout(c[0], &ident(d.n), 4);
        let get = |node: usize| f.children.iter().find(|s| s.node == c[node]).unwrap().clone();
        let (a, b) = (get(1), get(2));
        assert_eq!((a.closure, a.exclusive), (4, 2), "a reaches a,b,x,y; only a,y are its own");
        assert_eq!((b.closure, b.exclusive), (2, 0), "b and x are also reached through a");
        assert_eq!(f.total, 4);
    }

    #[test]
    fn cycles_are_collapsed() {
        // 0 -> 1 <-> 2 -> 3, 0 -> 4
        let g = Csr::from_edges(5, &[(0, 1), (1, 2), (2, 1), (2, 3), (0, 4)]);
        let (comp, n) = scc(5, &g);
        assert_eq!(n, 4);
        assert_eq!(comp[1], comp[2]);
        // every edge goes to an equal or lower component
        for &(a, b) in &[(0u32, 1u32), (1, 2), (2, 1), (2, 3), (0, 4)] {
            assert!(comp[a as usize] >= comp[b as usize]);
        }
        let (mut d, c) = dag(5, &[(0, 1), (1, 2), (2, 1), (2, 3), (0, 4)]);
        let f = d.fanout(c[0], &ident(d.n), 4);
        let s = f.children.iter().find(|s| s.node == c[1]).unwrap();
        assert_eq!((s.closure, s.exclusive), (3, 3), "{{1,2}} weighs 2, plus 3");
    }

    /// Masks against one BFS per child, on random graphs with cycles and
    /// with more than 64 children.
    #[test]
    fn matches_per_child_search() {
        let mut rng = Rng::new(42);
        for round in 0..30 {
            let n = 60 + rng.below(200);
            let mut e = Vec::new();
            let k = if round % 3 == 0 { 70 + rng.below(60) } else { 1 + rng.below(20) };
            for i in 1..=k.min(n - 1) {
                e.push((0u32, i as u32));
            }
            for _ in 0..n * 3 {
                let a = 1 + rng.below(n - 1);
                let b = 1 + rng.below(n - 1);
                // mostly forward edges, some backward ones for cycles
                if a < b || rng.below(10) == 0 {
                    e.push((a as u32, b as u32));
                }
            }
            e.sort_unstable();
            e.dedup();
            e.retain(|(a, b)| a != b);
            let g = Csr::from_edges(n, &e);
            let reach = |s: u32| {
                let mut seen = HashSet::from([s]);
                let mut st = vec![s];
                while let Some(x) = st.pop() {
                    for &y in g.neighbours(x) {
                        if seen.insert(y) {
                            st.push(y);
                        }
                    }
                }
                seen
            };
            let (mut d, comp) = dag(n, &e);
            let root = comp[0];
            let f = d.fanout(root, &ident(d.n), 12);
            // node-level truth, mapped to components (0 is never in a cycle:
            // nothing points to it)
            let kids: Vec<u32> = g.neighbours(0).to_vec();
            let sets: Vec<HashSet<u32>> = kids.iter().map(|&c| reach(c)).collect();
            for s in &f.children {
                // children of the component of 0 are components; find the
                // node-level children in that component
                let members: Vec<usize> = (0..kids.len()).filter(|&i| comp[kids[i] as usize] == s.node).collect();
                assert!(!members.is_empty());
                let mine: HashSet<u32> = sets[members[0]].clone();
                let others: HashSet<u32> = (0..kids.len())
                    .filter(|&j| comp[kids[j] as usize] != s.node)
                    .flat_map(|j| sets[j].iter().copied())
                    .collect();
                assert_eq!(s.closure, mine.len() as u64, "round {} closure", round);
                assert_eq!(s.exclusive, mine.difference(&others).count() as u64, "round {} exclusive", round);
            }
        }
    }
}

#[test]
fn fanout_groups_auxiliaries_with_their_owner() {
    use crate::fanout::Dag;
    // Name-level DAG (indices as in an export: dependencies first).
    // 0 x, 1 y, 2 z, 3 foo._proof_1 -> x, 4 foo -> {3, y}, 5 bar -> z,
    // 6 foo._proof_2 -> y (used by v directly, not by foo), 7 v -> {4, 5, 6}
    let e = [(3, 0), (4, 3), (4, 1), (5, 2), (6, 1), (7, 4), (7, 5), (7, 6)];
    let (mut d, comp) = Dag::new(8, &e, vec![1; 8], vec![1; 8]);
    assert_eq!(d.n, 8, "name level is acyclic");
    // group by component id: aux 3 and 6 are shown as foo (4)
    let mut group = vec![0u32; 8];
    for i in 0..8 {
        group[comp[i] as usize] = comp[i];
    }
    group[comp[3] as usize] = comp[4];
    group[comp[6] as usize] = comp[4];
    let f = d.fanout(comp[7], &group, 8);
    assert_eq!(f.children.len(), 2, "foo (with its aux) and bar");
    let foo = f.children.iter().find(|c| c.node == comp[4]).unwrap();
    // foo row = union of closure(foo) = {foo, aux1, x, y} and closure(aux2) = {aux2, y}
    assert_eq!((foo.closure, foo.exclusive), (5, 5));
    // Expanding foo: its own part is foo and aux1 (reachable through the
    // group); aux2 is not reachable from foo, so it is not part of it.
    let f = d.fanout(comp[4], &group, 8);
    assert_eq!((f.own, f.total), (2, 2), "own foo+aux1; children x and y");
}

/// The exhaustive bitset pass agrees with the per-node fan-out, with groups.
mod closure_counts {
    use crate::closure::{balances, closure_counts, Params};
    use crate::dom::Csr;
    use crate::fanout::Dag;
    use crate::permute::Rng;

    fn work() -> std::path::PathBuf {
        static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        std::env::temp_dir().join(format!("lcas-closure-{}-{}", std::process::id(), N.fetch_add(1, std::sync::atomic::Ordering::SeqCst)))
    }

    fn graph(rng: &mut Rng, n: usize, fan: usize) -> (Vec<(u32, u32)>, Vec<bool>) {
        let mut e = Vec::new();
        for s in 1..n {
            for _ in 0..rng.below(fan) {
                // mostly near, sometimes far, like a real export
                let d = if rng.below(3) == 0 { rng.below(s) } else { s - 1 - rng.below(s.min(20)) };
                e.push((s as u32, d as u32));
            }
        }
        e.sort_unstable();
        e.dedup();
        (e, (0..n).map(|_| rng.below(3) > 0).collect())
    }

    fn brute(n: usize, succ: &Csr, is_proj: &[bool]) -> (Vec<u32>, Vec<u32>) {
        let (mut all, mut proj) = (vec![0; n], vec![0; n]);
        for v in 0..n {
            let mut seen = vec![false; n];
            let mut st = vec![v as u32];
            seen[v] = true;
            while let Some(x) = st.pop() {
                all[v] += 1;
                proj[v] += is_proj[x as usize] as u32;
                for &y in succ.neighbours(x) {
                    if !seen[y as usize] {
                        seen[y as usize] = true;
                        st.push(y);
                    }
                }
            }
        }
        (all, proj)
    }

    #[test]
    fn any_block_size_and_thread_count_gives_exact_counts() {
        let mut rng = Rng::new(11);
        for round in 0..12 {
            let n = 1 + rng.below(400);
            let (e, is_proj) = graph(&mut rng, n, 1 + round % 6);
            let succ = Csr::from_edges(n, &e);
            let want = brute(n, &succ, &is_proj);
            for (bits, threads) in [(64, 1), (64, 3), (128, 2), (1000, 4), (1 << 16, 1)] {
                let w = work();
                let c = closure_counts(&succ, &is_proj, &w, &Params { block_bits: bits, threads }, None, &|_, _| {});
                assert_eq!((&c.all, &c.proj), (&want.0, &want.1), "n {} bits {} threads {}", n, bits, threads);
                assert!(std::fs::read_dir(&w).unwrap().next().is_none(), "row files are removed");
                std::fs::remove_dir(&w).unwrap();
            }
        }
    }

    #[test]
    fn empty_graph() {
        let w = work();
        let c = closure_counts(&Csr::from_edges(0, &[]), &[], &w, &Params::default(), None, &|_, _| {});
        assert!(c.all.is_empty());
        std::fs::remove_dir_all(&w).ok();
    }

    #[test]
    fn balances_match_fanout() {
        let mut rng = Rng::new(7);
        for _ in 0..25 {
            let n = 40 + rng.below(160);
            let (e, is_proj) = graph(&mut rng, n, 5);
            let succ = Csr::from_edges(n, &e);
            let w = work();
            let c = closure_counts(&succ, &is_proj, &w, &Params { block_bits: 64, threads: 2 }, None, &|_, _| {});
            std::fs::remove_dir_all(&w).ok();
            let b = balances(&succ, &is_proj, &c.proj, &is_proj);
            let wp: Vec<u64> = is_proj.iter().map(|&p| p as u64).collect();
            let (mut d, comp) = Dag::new(n, &e, vec![1; n], wp);
            assert_eq!(d.n, n);
            let ident: Vec<u32> = (0..n as u32).collect();
            for x in &b {
                let f = d.fanout(comp[x.node as usize], &ident, 0);
                let big = f.children.iter().map(|c| c.closure_proj).max().unwrap_or(0);
                assert_eq!((x.total, x.biggest, x.children as usize), (f.total_proj, big, f.children.len()), "node {}", x.node);
                if x.biggest_group != u32::MAX {
                    assert_eq!(c.proj[x.biggest_group as usize] as u64, x.biggest);
                }
            }
        }
    }

    /// The index holds every closure exactly, whatever the block size, and
    /// its split equals the traversal's.
    #[test]
    fn index_holds_every_closure_and_splits_like_the_traversal() {
        use crate::closure::{proj_mask, Index};
        let mut rng = Rng::new(23);
        for round in 0..11 {
            // the last round is large enough for several sub-regions per region
            let n = if round == 10 { 9000 } else { 1 + rng.below(500) };
            let (e, is_proj) = graph(&mut rng, n, if round == 10 { 3 } else { 1 + round % 7 });
            let succ = Csr::from_edges(n, &e);
            let pm = proj_mask(&is_proj);
            let configs: &[(usize, usize)] = if round == 10 { &[(16384, 2), (4096 + 64, 3)] } else { &[(64, 2), (192, 3), (4096, 1), (8192 + 128, 2)] };
            for &(bits, threads) in configs {
                let w = work();
                let ix_dir = w.join("idx");
                let c = closure_counts(&succ, &is_proj, &w, &Params { block_bits: bits, threads }, Some(&ix_dir), &|_, _| {});
                let ix = Index::open(&ix_dir, n, e.len()).expect("index");
                assert!(Index::open(&ix_dir, n, e.len() + 1).is_none(), "stale index is refused");
                for v in 0..n as u32 {
                    let mut want = vec![v];
                    let mut seen = vec![false; n];
                    seen[v as usize] = true;
                    let mut i = 0;
                    while i < want.len() {
                        for &y in succ.neighbours(want[i]) {
                            if !seen[y as usize] {
                                seen[y as usize] = true;
                                want.push(y);
                            }
                        }
                        i += 1;
                    }
                    want.sort_unstable();
                    assert_eq!(ix.members(v), want, "closure of {} (n {} bits {})", v, n, bits);
                    assert_eq!(c.all[v as usize] as usize, want.len());
                }
                let wp: Vec<u64> = is_proj.iter().map(|&p| p as u64).collect();
                let (mut d, comp) = Dag::new(n, &e, vec![1; n], wp);
                let ident: Vec<u32> = (0..n as u32).collect();
                let mut node_of = vec![0u32; n];
                for (x, &cx) in comp.iter().enumerate() {
                    node_of[cx as usize] = x as u32;
                }
                for v in (0..n as u32).filter(|v| n < 1000 || v % 37 == 0) {
                    let a = ix.fanout(v, &succ, &pm, 6);
                    let b = d.fanout(comp[v as usize], &ident, 6);
                    assert_eq!((a.total, a.total_proj, a.own, a.own_proj), (b.total, b.total_proj, b.own, b.own_proj), "node {}", v);
                    assert_eq!(a.hist, b.hist, "node {}", v);
                    let key = |c: &crate::fanout::ChildStat, map: &dyn Fn(u32) -> u32| (map(c.node), c.closure, c.closure_proj, c.exclusive, c.exclusive_proj);
                    let mut ca: Vec<_> = a.children.iter().map(|c| key(c, &|x| x)).collect();
                    let mut cb: Vec<_> = b.children.iter().map(|c| key(c, &|x| node_of[x as usize])).collect();
                    ca.sort_unstable();
                    cb.sort_unstable();
                    assert_eq!(ca, cb, "children of {}", v);
                    // Pairs: the same overlaps for the same pairs of nodes
                    // (ties in size may pick different children).
                    let pairs = |f: &crate::fanout::Fanout, map: &dyn Fn(u32) -> u32| {
                        let t = f.top.len();
                        let mut out = Vec::new();
                        for x in 0..t {
                            for y in x + 1..t {
                                let (p, q) = (map(f.top[x]), map(f.top[y]));
                                out.push((p.min(q), p.max(q), f.pair[x * t + y]));
                            }
                        }
                        out.sort_unstable();
                        out
                    };
                    let (pa, pb) = (pairs(&a, &|x| x), pairs(&b, &|x| node_of[x as usize]));
                    for p in &pa {
                        if let Some(q) = pb.iter().find(|q| (q.0, q.1) == (p.0, p.1)) {
                            assert_eq!(p.2, q.2, "pair {:?} of {}", (p.0, p.1), v);
                        }
                    }
                    assert_eq!(a.top.len(), b.top.len());
                }
                std::fs::remove_dir_all(&w).ok();
            }
        }
    }

    #[test]
    fn saved_counts_load_only_for_the_same_graph() {
        let w = work();
        std::fs::create_dir_all(&w).unwrap();
        let c = crate::closure::Counts { all: vec![1, 2, 5], proj: vec![0, 1, 3] };
        let p = w.join("closure.bin");
        crate::closure::save(&p, &c, 4);
        let l = crate::closure::load(&p, 3, 4).unwrap();
        assert_eq!((l.all, l.proj), (c.all, c.proj));
        assert!(crate::closure::load(&p, 3, 5).is_none());
        assert!(crate::closure::load(&p, 4, 4).is_none());
        std::fs::remove_dir_all(&w).ok();
    }
}

mod partition {
    use crate::closure::{closure_counts, proj_mask, Index, Params};
    use crate::dom::Csr;
    use crate::fanout::{PartKind, PartParams, Partition};
    use crate::flow::partition;
    use crate::permute::Rng;

    fn params(theta: f64, collapse: f64) -> PartParams {
        PartParams { theta, collapse, max_cols: 12, min_abs: 0.0, max_nodes: 1000, proj: false }
    }

    /// A graph given with dependents first (0 is the root, edges go to higher
    /// numbers), stored the other way round as the index needs: node x is
    /// `id(x) = n - 1 - x`.
    struct G {
        n: usize,
        succ: Csr,
        ix: Index,
        size: Vec<f64>,
        all: Vec<u64>,
        _w: std::path::PathBuf,
    }

    impl G {
        fn new(n: usize, e: &[(u32, u32)]) -> G {
            G::with_proj(n, e, None)
        }
        /// With a project mask (original numbering), sizes are project
        /// closures without the node itself, as in the viewer: they tie.
        fn with_proj(n: usize, e: &[(u32, u32)], proj: Option<&[bool]>) -> G {
            let id = |x: u32| n as u32 - 1 - x;
            let mut es: Vec<(u32, u32)> = e.iter().map(|&(a, b)| (id(a), id(b))).collect();
            es.sort_unstable();
            es.dedup();
            let succ = Csr::from_edges(n, &es);
            static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let w = std::env::temp_dir().join(format!("lcas-flow-{}-{}", std::process::id(), N.fetch_add(1, std::sync::atomic::Ordering::SeqCst)));
            let all_proj: Vec<bool> = match proj {
                None => vec![true; n],
                Some(p) => (0..n).map(|v| p[n - 1 - v]).collect(),
            };
            let c = closure_counts(&succ, &all_proj, &w, &Params { block_bits: 128, threads: 2 }, Some(&w.join("idx")), &|_, _| {});
            let ix = Index::open(&w.join("idx"), n, es.len()).unwrap();
            let size = match proj {
                None => c.all.iter().map(|&x| x as f64).collect(),
                Some(_) => (0..n).map(|v| (c.proj[v] - all_proj[v] as u32) as f64).collect(),
            };
            G { n, succ, ix, size, all: proj_mask(&all_proj), _w: w }
        }
        fn id(&self, x: u32) -> u32 {
            self.n as u32 - 1 - x
        }
        fn part(&self, pp: &PartParams) -> Partition {
            partition(&self.ix, &self.succ, &self.all, self.id(0), &|v| self.size[v as usize], pp)
        }
        fn node(&self, p: &Partition, x: u32) -> usize {
            let v = self.id(x);
            p.nodes.iter().position(|n| matches!(&n.kind, PartKind::Branch(ch) if ch.contains(&v))).unwrap()
        }
    }

    impl Drop for G {
        fn drop(&mut self) {
            std::fs::remove_dir_all(&self._w).ok();
        }
    }

    #[test]
    fn shared_nodes_take_bands_from_their_users() {
        // 0 root; 1 a, 2 b; 3 x (used by a and b), 4 y (a), 5 z (b), 6 w (under x)
        let g = G::new(7, &[(0, 1), (0, 2), (1, 3), (2, 3), (1, 4), (2, 5), (3, 6)]);
        let p = g.part(&params(0.0, 2.0));
        assert_eq!(p.nodes[0].value.0, 7.0, "the focus holds its closure");
        let x = g.node(&p, 3);
        let inb: Vec<f64> = p.bands.iter().filter(|b| b.1 == x).map(|b| b.2).collect();
        assert_eq!(inb, vec![1.0, 1.0], "x and w, half from a and half from b");
        assert_eq!(p.nodes[x].value.0, 2.0);
        assert_eq!(p.nodes[x].users, 2);
        assert_eq!(p.nodes[x].col, 2);
        assert_eq!(p.nodes[g.node(&p, 1)].value.0, 3.0, "a, y and half of x's");
    }

    #[test]
    fn single_large_children_collapse_into_a_chain() {
        // 0 -> 1 -> {2, 3}; 2 -> 4, 3 -> 4
        let g = G::new(5, &[(0, 1), (1, 2), (1, 3), (2, 4), (3, 4)]);
        let p = g.part(&params(0.0, 0.75));
        assert!(matches!(&p.nodes[0].kind, PartKind::Branch(c) if c == &vec![g.id(0), g.id(1)]));
        let kids: Vec<f64> = p.bands.iter().filter(|b| b.0 == 0).map(|b| b.2).collect();
        assert_eq!(kids, vec![1.5, 1.5], "2 and 3, each with half of 4");
    }

    /// The shared x is used by a1 (under a) and by b: it sits after a1, and
    /// its bands come from a1 and b.
    #[test]
    fn shared_nodes_sit_after_their_deepest_user() {
        let g = G::new(11, &[(0, 1), (0, 2), (1, 3), (1, 4), (3, 9), (2, 9), (4, 5), (9, 10)]);
        let p = g.part(&params(0.0, 2.0));
        let x = g.node(&p, 9);
        let mut srcs: Vec<(usize, f64)> = p.bands.iter().filter(|b| b.1 == x).map(|b| (b.0, b.2)).collect();
        srcs.sort_by_key(|s| s.0);
        let mut want = vec![(g.node(&p, 3), 1.0), (g.node(&p, 2), 1.0)];
        want.sort_by_key(|s| s.0);
        assert_eq!(srcs, want);
        assert_eq!(p.nodes[x].col, p.nodes[g.node(&p, 3)].col + 1);
        assert_eq!(p.nodes[g.node(&p, 1)].value.0, 5.0);
    }

    /// u -> c -> x, and u also mentions x directly. x is c's: the shortcut
    /// edge adds neither a share of x to u nor a band from u to c's level.
    #[test]
    fn a_shortcut_edge_does_not_change_ownership() {
        // 0 root -> 1 u; 1 -> 2 c, 1 -> 5 (u's own); 2 -> 3 x -> 4; and 1 -> 3
        let e = [(0, 1), (1, 2), (1, 5), (2, 3), (3, 4)];
        let mut pp = params(0.0, 2.0);
        pp.max_nodes = 3; // root, u, c visible; x, 4, 5 hidden
        let plain = G::new(6, &e);
        let mut e2 = e.to_vec();
        e2.push((1, 3));
        let short = G::new(6, &e2);
        let (p, q) = (plain.part(&pp), short.part(&pp));
        let c = plain.node(&p, 2);
        assert_eq!(p.nodes[c].value.0, 3.0, "c, x and 4");
        let key = |g: &G, p: &Partition| {
            let mut v: Vec<(Vec<u32>, usize, i64, usize)> =
                p.nodes.iter().map(|n| (match &n.kind { PartKind::Branch(ch) => ch.clone() }, n.col, (n.value.0 * 1e6) as i64, n.users)).collect();
            v.sort();
            let _ = g;
            v
        };
        assert_eq!(key(&plain, &p), key(&short, &q));
        assert_eq!(p.bands.len(), q.bands.len());
    }

    fn random(rng: &mut Rng, n: usize) -> Vec<(u32, u32)> {
        let mut e = Vec::new();
        for s in 1..n {
            for _ in 0..rng.below(4) {
                e.push((rng.below(s) as u32, s as u32));
            }
        }
        for s in 1..n.min(9) {
            e.push((0, s as u32));
        }
        e.sort_unstable();
        e.dedup();
        e
    }

    fn closures(n: usize, e: &[(u32, u32)]) -> Vec<Vec<bool>> {
        (0..n)
            .map(|v| {
                let mut seen = vec![false; n];
                let mut st = vec![v as u32];
                seen[v] = true;
                while let Some(x) = st.pop() {
                    for &(a, b) in e {
                        if a == x && !seen[b as usize] {
                            seen[b as usize] = true;
                            st.push(b);
                        }
                    }
                }
                seen
            })
            .collect()
    }

    /// Inflow equals value, outflow never exceeds it, the focus holds its
    /// whole closure, and every hidden node is split among exactly its
    /// lowest visible ancestors (checked from explicit closures).
    #[test]
    fn conserves_and_gives_hidden_nodes_to_their_lowest_visible_ancestors() {
        let mut rng = Rng::new(11);
        for round in 0..30 {
            let n = 30 + rng.below(150);
            let e = random(&mut rng, n);
            let g = G::new(n, &e);
            let theta = [0.0, 0.05, 0.2][round % 3];
            let mut pp = params(theta, [2.0, 0.75, 0.6][round % 3]);
            pp.max_cols = 3 + round % 5;
            pp.max_nodes = 5 + rng.below(60);
            let p = g.part(&pp);
            assert!((p.nodes[0].value.0 - g.size[g.id(0) as usize]).abs() < 1e-9, "focus {} vs closure {}", p.nodes[0].value.0, g.size[g.id(0) as usize]);
            for (i, node) in p.nodes.iter().enumerate() {
                let inn: f64 = p.bands.iter().filter(|b| b.1 == i).map(|b| b.2).sum();
                let out: f64 = p.bands.iter().filter(|b| b.0 == i).map(|b| b.2).sum();
                if i > 0 {
                    assert!((inn - node.value.0).abs() < 1e-9, "inflow {} != value {}", inn, node.value.0);
                }
                assert!(out <= node.value.0 + 1e-9);
                assert!(node.col < pp.max_cols);
                for b in p.bands.iter().filter(|b| b.1 == i) {
                    assert!(p.nodes[b.0].col < node.col, "bands go right");
                }
            }
            // Own parts (value minus outflow) from explicit closures.
            let cl = closures(n, &e); // in the original numbering
            let units: Vec<Vec<u32>> = p.nodes.iter().map(|nd| match &nd.kind { PartKind::Branch(ch) => ch.iter().map(|&v| g.id(v)).collect() }).collect();
            let reaches = |u: usize, x: usize| units[u].iter().any(|&a| cl[a as usize][x]);
            let visible: Vec<bool> = (0..n).map(|x| units.iter().any(|u| u.contains(&(x as u32)))).collect();
            let mut own = vec![0f64; units.len()];
            for (u, us) in units.iter().enumerate() {
                own[u] += us.len() as f64;
            }
            for x in 0..n {
                if visible[x] || !cl[0][x] {
                    continue;
                }
                let s: Vec<usize> = (0..units.len()).filter(|&u| reaches(u, x)).collect();
                let low: Vec<usize> = s.iter().copied().filter(|&u| !s.iter().any(|&w| w != u && units[w].iter().any(|&m| reaches(u, m as usize)))).collect();
                for &u in &low {
                    own[u] += 1.0 / low.len() as f64;
                }
            }
            for (i, node) in p.nodes.iter().enumerate() {
                let out: f64 = p.bands.iter().filter(|b| b.0 == i).map(|b| b.2).sum();
                assert!((node.value.0 - out - own[i]).abs() < 1e-9, "own part of node {}: {} vs {}", i, node.value.0 - out, own[i]);
            }
        }
    }

    /// Adding edges implied by existing paths changes nothing.
    #[test]
    fn shortcut_edges_change_nothing() {
        let mut rng = Rng::new(5);
        for round in 0..20 {
            let n = 30 + rng.below(120);
            let e = random(&mut rng, n);
            let cl = closures(n, &e);
            let mut e2 = e.clone();
            for _ in 0..n {
                let a = rng.below(n);
                let bs: Vec<usize> = (a + 1..n).filter(|&b| cl[a][b]).collect();
                if !bs.is_empty() {
                    e2.push((a as u32, bs[rng.below(bs.len())] as u32));
                }
            }
            // Project sizes tie (non-project nodes add nothing), which is
            // where direct successors would change the choice.
            let proj: Vec<bool> = (0..n).map(|_| rng.below(3) > 0).collect();
            let (g, h) = (G::with_proj(n, &e, Some(&proj)), G::with_proj(n, &e2, Some(&proj)));
            let mut pp = params([0.0, 0.05, 0.2][round % 3], [2.0, 0.75][round % 2]);
            pp.max_nodes = 5 + rng.below(40);
            pp.max_cols = 4 + round % 4;
            let canon = |g: &G, p: &Partition| {
                let name = |i: usize| match &p.nodes[i].kind {
                    PartKind::Branch(ch) => ch.clone(),
                };
                let mut nodes: Vec<_> = (0..p.nodes.len()).map(|i| (name(i), p.nodes[i].col, (p.nodes[i].value.0 * 1e6).round() as i64, p.nodes[i].users)).collect();
                nodes.sort();
                let mut bands: Vec<_> = p.bands.iter().map(|b| (name(b.0), name(b.1), (b.2 * 1e6).round() as i64)).collect();
                bands.sort();
                let _ = g;
                (nodes, bands)
            };
            let (p, q) = (g.part(&pp), h.part(&pp));
            assert_eq!(canon(&g, &p), canon(&h, &q), "round {}", round);
            assert!(e2.len() > e.len());
        }
    }
}

#[test]
fn classify_rules() {
    use crate::classify::{classify, LIBRARY_MODULES};
    let names = [
        "Nat.add_comm",                          // 0 known library name
        "_private.Mathlib.Algebra.X.0.Foo.bar",  // 1 private, library module
        "_private.Proof.Main.0.Upper.lemma1",    // 2 private, project module: Upper is a project namespace
        "Upper.lemma2",                          // 3 project namespace
        "Nat.helper",                            // 4 Nat: a library namespace, so undecided; uses 3 -> project
        "loose",                                 // 5 undecided; uses only 0 -> library
        "_private.Proof.Main.0.Nat.extra",       // 6 private in a project module, but Nat is library: no namespace evidence
    ];
    let edges = [(4, 3), (5, 0)];
    let known: rustc_hash::FxHashSet<String> = ["Nat.add_comm".to_string()].into_iter().collect();
    let modules: Vec<String> = LIBRARY_MODULES.iter().map(|s| s.to_string()).collect();
    let o = classify(&names, &edges, &known, &modules);
    assert_eq!(o.project, vec![false, false, true, true, true, false, true]);
    assert_eq!(o.project_namespaces, vec![("Upper".to_string(), 1)]);
}

// ---------------------------------------------------------------- hypotheses and concepts

mod hypotheses {
    use super::*;
    use crate::canon::Hyp;

    /// Declare `name : Nat → Prop` so that its applications are propositions.
    fn pred(t: &mut Tc, name: &str) {
        let ty = t.build(&pi("x", nat(), Sort(0)), &mut vec![]);
        let n = t.name(name);
        let d = Decl { kind: DeclKind::Axiom, name: n, level_params: vec![], ty, value: None, extra: String::new(), types: vec![], ctors: vec![], recs: vec![] };
        t.h.declare(&t.st, &d);
    }

    fn hyps(t: &mut Tc, binders: &[(&'static str, T)], concl: T) -> Vec<Hyp> {
        let ty = t.stmt(binders, concl);
        let d = t.thm_decl("thm", ty, vec![]);
        t.h.statement(&t.st, &d);
        t.h.hypotheses(&t.st, ty)
    }

    #[test]
    fn hash_ignores_position_and_conclusion() {
        let mut t = Tc::new();
        pred(&mut t, "Prime");
        pred(&mut t, "Odd");
        let a = hyps(&mut t, &[("n", nat()), ("p", nat()), ("hp", app("Prime", vec![v("p")])), ("ho", app("Odd", vec![v("p")]))], le(v("p"), v("n")));
        let b = hyps(&mut t, &[("q", nat()), ("hq", app("Prime", vec![v("q")]))], eq(v("q"), v("q")));
        assert_eq!(a.len(), 2, "data binders are not hypotheses");
        assert_eq!(b.len(), 1);
        assert_eq!(a[0].hash, b[0].hash, "Prime p hashes the same anywhere");
        assert_ne!(a[0].hash, a[1].hash);
        assert_eq!((a[0].idx, a[0].refs.clone()), (2, vec![1]));
        assert_eq!(a[1].refs, vec![1]);
        assert_eq!(a[0].text, "Prime #0");
        assert!(!a[0].specific, "only variables as arguments");
    }

    #[test]
    fn variables_are_numbered_locally() {
        // R a b and R b a: the same hypothesis up to which variables it is
        // about. R is not a declared predicate, so the binder is made an
        // instance argument.
        let r = |x, y| app("R", vec![v(x), v(y)]);
        let mut t = Tc::new();
        let ty_a = t.stmt(&[("a", nat()), ("b", nat()), ("h", r("a", "b"))], le(v("a"), v("b")));
        let ty_b = t.stmt(&[("a", nat()), ("b", nat()), ("h", r("b", "a"))], le(v("a"), v("b")));
        let inst = |t: &mut Tc, ty: u32| {
            // Rebuild the third binder with instance-implicit info.
            let (p0, p1) = (ty, t.st.b(ty));
            let p2 = t.st.b(p1);
            let p2i = t.st.push(K::Pi, t.st.a(p2), t.st.b(p2), 3);
            let p1i = t.st.push(K::Pi, t.st.a(p1), p2i, 0);
            t.st.push(K::Pi, t.st.a(p0), p1i, 0)
        };
        let (ia, ib) = (inst(&mut t, ty_a), inst(&mut t, ty_b));
        let ha = t.h.hypotheses(&t.st, ia);
        let hb = t.h.hypotheses(&t.st, ib);
        assert_eq!(ha[0].hash, hb[0].hash, "R #0 #1 either way");
        assert_eq!(ha[0].refs, vec![0, 1]);
        assert_eq!(hb[0].refs, vec![1, 0]);
        assert_eq!(ha[0].info, 3);
    }

    #[test]
    fn universe_levels_are_erased() {
        let mut t = Tc::new();
        let u = t.name("u");
        t.st.set_level(1, Level::Param(u));
        t.st.set_level(2, Level::Succ(0));
        let mk = |t: &mut Tc, lvl: u32| {
            let n = t.name("Fintype");
            let off = t.st.push_levels(&[lvl]);
            let f = t.st.push(K::Const, n, off, 1);
            let x = t.st.push(K::BVar, 0, 0, 0);
            let h = t.st.push(K::App, f, x, 0);
            let concl = t.build(&Sort(0), &mut vec![]);
            let body = t.st.push(K::Pi, h, concl, 3);
            let s = t.st.push(K::Sort, lvl, 0, 0);
            t.st.push(K::Pi, s, body, 0)
        };
        let (a, b) = (mk(&mut t, 1), mk(&mut t, 2));
        t.h.set_context_pub(&[u]);
        let ha = t.h.hypotheses(&t.st, a);
        let hb = t.h.hypotheses(&t.st, b);
        assert_eq!(ha[0].hash, hb[0].hash);
    }

    #[test]
    fn closed_sets_and_names() {
        use crate::concepts::{closed_sets, with_names};
        let tx = vec![vec![0, 1, 2], vec![0, 1, 2], vec![0, 1], vec![1, 3], vec![3]];
        let mut got: Vec<(Vec<u32>, Vec<u32>)> = closed_sets(&tx, 4, 2).into_iter().map(|c| (c.items, c.tids)).collect();
        got.sort();
        assert_eq!(got, vec![(vec![0, 1], vec![0, 1, 2]), (vec![0, 1, 2], vec![0, 1])], "{{1,3}} has support 1; singletons are not reported");
        let n = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert_eq!(with_names("R #1 #0 #2", &n(&["a", "b"])), "R b a #2");
        assert_eq!(with_names("C #0 #1 ‹#0,#1› (f #1)", &n(&["E", "_"])), "C E ‹E› (f)", "anonymous binders are dropped");
    }

    #[test]
    fn concepts_writes_every_use() {
        use crate::concepts::{run, Opts};
        let dir = std::env::temp_dir().join(format!("lcas-concepts-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (a, b, f) = ("0".repeat(31) + "a", "0".repeat(31) + "b", "0".repeat(31) + "f");
        // P.x: binders 0 = α, 1 = [A α], 2 = [B α]; P.y the other way round,
        // with an extra variable; P.z only has A; P.w has [F α] needed by [A α].
        // Columns: name idx info hash refs names specific origin text.
        let rows = [
            format!("P.x\t1\t3\t{a}\t0\tα\t-\t-\tA #0"),
            format!("P.x\t2\t3\t{b}\t0\tα\t-\t-\tB #0"),
            format!("P.y\t2\t3\t{b}\t1\tβ\t-\t-\tB #0"),
            format!("P.y\t3\t3\t{a}\t1\tβ\t-\t-\tA #0"),
            format!("P.z\t1\t3\t{a}\t0\tα\t-\t-\tA #0"),
            format!("P.w\t1\t3\t{f}\t0\tα\t-\t-\tF #0"),
            format!("P.w\t2\t3\t{a}\t0,1\tα,_\t-\t-\tA #0 #1"),
            // A structure field and a generated instance: left out.
            format!("P.S.fld\t1\t3\t{a}\t0\tα\t-\tf\tA #0"),
            format!("P.S.fld\t2\t3\t{b}\t0\tα\t-\tf\tB #0"),
            format!("P.instFoo\t1\t3\t{a}\t0\tα\t-\ti\tA #0"),
            format!("P.instFoo\t2\t3\t{b}\t0\tα\t-\ti\tB #0"),
            format!("Lib.q\t1\t3\t{a}\t0\tα\t-\t-\tA #0"),
        ];
        std::fs::write(dir.join("hyps.tsv"), format!("name\tidx\tinfo\thash\trefs\tnames\tspecific\torigin\ttext\n{}\n", rows.join("\n"))).unwrap();
        std::fs::write(dir.join("locations.tsv"), "name\tfile\tline\tend\nP.x\tP/X.lean\t3\t4\nP.y\tP/Y.lean\t7\t9\n").unwrap();
        std::fs::write(dir.join("structs.tsv"), format!("name\tfields\thashes\nP.AB\t3\t{a},{b},{f}\nP.A\t1\t{a}\n")).unwrap();
        run(&dir, &Opts { prefixes: vec!["P.".into()], min_theorems: 2, library_common: 1, top: 5, include_library: false });
        let concepts = std::fs::read_to_string(dir.join("concepts.tsv")).unwrap();
        let lines: Vec<&str> = concepts.lines().collect();
        assert_eq!(lines.len(), 2, "one candidate: {{A, B}} (P.w's F is a prerequisite and its A is another item)");
        let cols: Vec<&str> = lines[1].split('\t').collect();
        // fingerprint family files top_file theorems size implied library_common variants variable hypotheses named_by sample
        assert_eq!(cols[0], cols[1], "its own family");
        assert_eq!((cols[2], cols[3], cols[4], cols[5], cols[6], cols[7], cols[8]), ("2", "0.50", "2", "2", "1.00", "1", "1"), "fields and instances don't count");
        assert_eq!((cols[9], cols[10], cols[11]), ("α", "A α [lib] ; B α", "P.AB"), "named after the first use; P.AB bundles A and B");
        let uses = std::fs::read_to_string(dir.join("concept_uses.tsv")).unwrap();
        let mut u: Vec<String> = uses.lines().skip(1).map(|l| l.split('\t').skip(1).collect::<Vec<_>>().join(" ")).collect();
        u.sort();
        assert_eq!(u, vec!["P.x P/X.lean:3 0 1,2", "P.y P/Y.lean:7 1 3,2"], "binders in the order of the hypotheses column");
        // Library-only sets are left out unless asked for.
        run(&dir, &Opts { prefixes: vec!["P.".into()], min_theorems: 2, library_common: 0, top: 5, include_library: false });
        assert_eq!(std::fs::read_to_string(dir.join("concepts.tsv")).unwrap().lines().count(), 1);
        run(&dir, &Opts { prefixes: vec!["P.".into()], min_theorems: 2, library_common: 0, top: 5, include_library: true });
        assert_eq!(std::fs::read_to_string(dir.join("concepts.tsv")).unwrap().lines().count(), 2);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn duplicate_uses_are_one_row_and_singles_are_reported() {
        use crate::concepts::{run, Opts};
        let dir = std::env::temp_dir().join(format!("lcas-concepts-dup-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (r, s, k) = ("0".repeat(31) + "1", "0".repeat(31) + "2", "0".repeat(31) + "3");
        // R x y and S x y: the same two hypotheses reached through x and
        // through y, in three theorems; K x 5 has a literal, in three files.
        let mut rows = Vec::new();
        for t in ["P.a", "P.b", "P.c"] {
            rows.push(format!("{t}\t2\t0\t{r}\t0,1\tx,y\t-\t-\tR #0 #1"));
            rows.push(format!("{t}\t3\t0\t{s}\t0,1\tx,y\t-\t-\tS #0 #1"));
            rows.push(format!("{t}\t4\t0\t{k}\t0\tx\ts\t-\tK #0 5"));
        }
        std::fs::write(dir.join("hyps.tsv"), format!("name\tidx\tinfo\thash\trefs\tnames\tspecific\torigin\ttext\n{}\n", rows.join("\n"))).unwrap();
        std::fs::write(dir.join("locations.tsv"), "name\tfile\tline\tend\nP.a\tA.lean\t1\t1\nP.b\tB.lean\t1\t1\nP.c\tC.lean\t1\t1\n").unwrap();
        run(&dir, &Opts { prefixes: vec!["P.".into()], min_theorems: 3, library_common: 100, top: 5, include_library: false });
        let concepts = std::fs::read_to_string(dir.join("concepts.tsv")).unwrap();
        let rows: Vec<Vec<&str>> = concepts.lines().skip(1).map(|l| l.split('\t').collect()).collect();
        // About x: {R, S, K}; about y: {R, S}. Nested, so one family.
        let families: std::collections::HashSet<&str> = rows.iter().map(|r| r[1]).collect();
        assert_eq!(families.len(), 1, "nested sets share a family: {:?}", rows);
        let recurring = std::fs::read_to_string(dir.join("recurring.tsv")).unwrap();
        let rec: Vec<&str> = recurring.lines().skip(1).collect();
        assert_eq!(rec.len(), 1);
        assert!(rec[0].contains("\t3\t3\tK x 5\t"), "{}", rec[0]);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn same_uses_through_two_variables_are_one_row() {
        use crate::concepts::{run, Opts};
        let dir = std::env::temp_dir().join(format!("lcas-concepts-same-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (r, s) = ("0".repeat(31) + "1", "0".repeat(31) + "2");
        let mut rows = Vec::new();
        for t in ["P.a", "P.b"] {
            rows.push(format!("{t}\t2\t0\t{r}\t0,1\tx,y\t-\t-\tR #0 #1"));
            rows.push(format!("{t}\t3\t0\t{s}\t0,1\tx,y\t-\t-\tS #0 #1"));
        }
        std::fs::write(dir.join("hyps.tsv"), format!("name\tidx\tinfo\thash\trefs\tnames\tspecific\torigin\ttext\n{}\n", rows.join("\n"))).unwrap();
        run(&dir, &Opts { prefixes: vec!["P.".into()], min_theorems: 2, library_common: 100, top: 5, include_library: false });
        let concepts = std::fs::read_to_string(dir.join("concepts.tsv")).unwrap();
        let rows: Vec<Vec<&str>> = concepts.lines().skip(1).map(|l| l.split('\t').collect()).collect();
        assert_eq!(rows.len(), 1, "{{R, S}} about x and about y have the same uses: {:?}", rows);
        assert_eq!(rows[0][8], "2", "two variants merged");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn structure_fields_hash_like_hypotheses() {
        let mut t = Tc::new();
        pred(&mut t, "Prime");
        pred(&mut t, "Odd");
        // ctor: ∀ (p : Nat), Prime p → Odd p → S p
        let ctor = t.build(&pi("p", nat(), pi("hp", app("Prime", vec![v("p")]), pi("ho", app("Odd", vec![v("p")]), app("S", vec![v("p")])))), &mut vec![]);
        let fields = t.h.field_hashes(&t.st, &[], ctor, 1);
        let hs = hyps(&mut t, &[("q", nat()), ("hq", app("Odd", vec![v("q")])), ("h2", app("Prime", vec![v("q")]))], eq(v("q"), v("q")));
        assert_eq!(fields.len(), 2);
        assert!(hs.iter().all(|h| fields.contains(&h.hash)), "a theorem's hypotheses match the structure's fields");
    }

    #[test]
    fn locate_reads_ilean_decls() {
        let dir = std::env::temp_dir().join(format!("lcas-locate-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("lib/P")).unwrap();
        std::fs::write(dir.join("lib/P/M.ilean"), r#"{"version":6,"module":"P.M","decls":{"P.foo":[9,0,12,5,10,6,10,9]},"directImports":[],"references":[]}"#).unwrap();
        crate::locate::run(&[dir.join("lib")], &dir);
        let m = crate::locate::load(&dir).unwrap();
        assert_eq!(m.get("P.foo").map(|s| s.as_str()), Some("P/M.lean:11"), "the name's line, from 1");
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
