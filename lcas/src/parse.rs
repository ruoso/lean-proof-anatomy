//! Reader for lean4export 3.x NDJSON. Name, level and expression records are
//! parsed by hand (there are ~1e9 of them); declaration records, which are
//! few and nested, go through serde_json.

use crate::hash::Hasher;
use crate::store::{Level, Store, K};
use serde_json::Value;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeclKind {
    Thm,
    Def,
    Opaque,
    Axiom,
    Quot,
    Inductive,
}

impl DeclKind {
    pub fn str(self) -> &'static str {
        match self {
            DeclKind::Thm => "thm",
            DeclKind::Def => "def",
            DeclKind::Opaque => "opaque",
            DeclKind::Axiom => "axiom",
            DeclKind::Quot => "quot",
            DeclKind::Inductive => "inductive",
        }
    }
}

pub struct IndType {
    pub name: u32,
    pub nparams: u32,
    pub nindices: u32,
    pub ty: u32,
}
pub struct Ctor {
    pub name: u32,
    pub cidx: u32,
    pub nparams: u32,
    pub nfields: u32,
    pub ty: u32,
}
pub struct Rec {
    pub name: u32,
    pub ty: u32,
    pub level_params: Vec<u32>,
    pub rules: Vec<(u32, u32, u32)>, // ctor name, nfields, rhs
}

pub struct Decl {
    pub kind: DeclKind,
    pub name: u32,
    pub level_params: Vec<u32>,
    pub ty: u32,
    pub value: Option<u32>,
    pub extra: String, // safety / quot kind / unsafe flags, folded into the hash
    pub types: Vec<IndType>,
    pub ctors: Vec<Ctor>,
    pub recs: Vec<Rec>,
}

pub enum Rec_ {
    Other,
    Decl(Decl),
}

fn num_after(s: &[u8], key: &[u8]) -> u32 {
    let p = find(s, key).unwrap_or_else(|| {
        panic!("missing {} in {}", String::from_utf8_lossy(key), String::from_utf8_lossy(s))
    });
    let mut v: u64 = 0;
    for &c in &s[p + key.len()..] {
        if !c.is_ascii_digit() {
            break;
        }
        v = v * 10 + (c - b'0') as u64;
    }
    assert!(v < u32::MAX as u64, "id overflow");
    v as u32
}

fn find(s: &[u8], key: &[u8]) -> Option<usize> {
    s.windows(key.len()).position(|w| w == key)
}

fn binder_info(s: &[u8]) -> u32 {
    if find(s, b"\"instImplicit\"").is_some() {
        3
    } else if find(s, b"\"strictImplicit\"").is_some() {
        2
    } else if find(s, b"\"implicit\"").is_some() {
        1
    } else {
        0
    }
}

/// JSON string literal starting at `p` (just after the opening quote),
/// unescaped.
fn json_str(s: &[u8], p: usize) -> Vec<u8> {
    let mut end = p;
    while end < s.len() && !(s[end] == b'"' && s[end - 1] != b'\\') {
        end += 1;
    }
    // Let serde handle the escapes.
    let raw = &s[p - 1..=end];
    match serde_json::from_slice::<String>(raw) {
        Ok(st) => st.into_bytes(),
        Err(_) => raw.to_vec(),
    }
}

pub fn parse_line(st: &Store, s: &[u8]) -> Rec_ {
    let s = s.strip_suffix(b"\n").unwrap_or(s);
    if s.len() < 3 || s[0] != b'{' || s[1] != b'"' {
        panic!("bad line: {}", String::from_utf8_lossy(&s[..s.len().min(200)]));
    }
    let k = &s[2..];
    if k.starts_with(b"ie\":") {
        let id = num_after(s, b"\"ie\":");
        let rest = &s[find(&s[1..], b",\"").map(|p| p + 3).unwrap_or(0)..];
        if rest.starts_with(b"lam\"") {
            st.set_expr(id, K::Lam, num_after(s, b"\"type\":"), num_after(s, b"\"body\":"), binder_info(s));
        } else if rest.starts_with(b"letE\"") {
            st.set_expr(id, K::Let, num_after(s, b"\"type\":"), num_after(s, b"\"value\":"), num_after(s, b"\"body\":"));
        } else if rest.starts_with(b"proj\"") {
            st.set_expr(id, K::Proj, num_after(s, b"\"typeName\":"), num_after(s, b"\"idx\":"), num_after(s, b"\"struct\":"));
        } else if rest.starts_with(b"sort\"") {
            st.set_expr(id, K::Sort, num_after(s, b"\"sort\":"), 0, 0);
        } else if rest.starts_with(b"natVal\"") || rest.starts_with(b"strVal\"") {
            let nat = rest.starts_with(b"natVal\"");
            let key: &[u8] = if nat { b"\"natVal\":\"" } else { b"\"strVal\":\"" };
            let p = find(s, key).unwrap() + key.len();
            let v = json_str(s, p);
            let h = Hasher::new(if nat { b"nat" } else { b"str" }).bytes(&v).done();
            let small = if nat { std::str::from_utf8(&v).ok().and_then(|t| t.parse::<u64>().ok()).filter(|&x| x < 1 << 63) } else { None };
            let li = st.push_lit_nat(h, small);
            st.set_expr(id, if nat { K::NatLit } else { K::StrLit }, li, 0, 0);
        } else if rest.starts_with(b"mdata\"") {
            // The wrapped expression is the last "expr": key on the line.
            let mut p = None;
            let mut from = 0;
            while let Some(q) = find(&s[from..], b"\"expr\":") {
                p = Some(from + q);
                from += q + 7;
            }
            let p = p.expect("mdata without expr");
            st.set_expr(id, K::MData, num_after(&s[p..], b"\"expr\":"), 0, 0);
        } else {
            panic!("unknown expr: {}", String::from_utf8_lossy(&s[..s.len().min(200)]));
        }
        Rec_::Other
    } else if k.starts_with(b"app\":") {
        st.set_expr(num_after(s, b"\"ie\":"), K::App, num_after(s, b"\"fn\":"), num_after(s, b"\"arg\":"), 0);
        Rec_::Other
    } else if k.starts_with(b"forallE\":") {
        let ie = find(s, b"},\"ie\":").expect("forallE ie");
        let id = num_after(&s[ie..], b"\"ie\":");
        st.set_expr(id, K::Pi, num_after(s, b"\"type\":"), num_after(s, b"\"body\":"), binder_info(s));
        st.set_binder_name(id, num_after(s, b"\"name\":"));
        Rec_::Other
    } else if k.starts_with(b"const\":") {
        let id = num_after(s, b"\"ie\":");
        let name = num_after(s, b"\"name\":");
        let us_at = find(s, b"\"us\":[").expect("const us") + 6;
        let mut ls = Vec::new();
        let mut v: u32 = 0;
        let mut any = false;
        for &c in &s[us_at..] {
            if c.is_ascii_digit() {
                v = v * 10 + (c - b'0') as u32;
                any = true;
            } else {
                if any {
                    ls.push(v);
                }
                v = 0;
                any = false;
                if c == b']' {
                    break;
                }
            }
        }
        let o = st.push_levels(&ls);
        st.set_expr(id, K::Const, name, o, ls.len() as u32);
        Rec_::Other
    } else if k.starts_with(b"bvar\":") {
        st.set_expr(num_after(s, b"\"ie\":"), K::BVar, num_after(s, b"\"bvar\":"), 0, 0);
        Rec_::Other
    } else if k.starts_with(b"in\":") {
        let id = num_after(s, b"\"in\":");
        if find(s, b",\"num\":").is_some() {
            st.set_name_num(id, num_after(s, b"\"pre\":"), num_after(s, b"\"i\":"));
        } else {
            let p = find(s, b"\"str\":\"").expect("name str") + 7;
            let v = json_str(s, p);
            st.set_name_str(id, num_after(s, b"\"pre\":"), &v);
        }
        Rec_::Other
    } else if k.starts_with(b"il\":") {
        let id = num_after(s, b"\"il\":");
        let l = if find(s, b"\"succ\":").is_some() {
            Level::Succ(num_after(s, b"\"succ\":"))
        } else if find(s, b"\"imax\":").is_some() {
            let p = find(s, b"\"imax\":[").unwrap() + 8;
            let (x, y) = two_nums(&s[p..]);
            Level::IMax(x, y)
        } else if find(s, b"\"max\":").is_some() {
            let p = find(s, b"\"max\":[").unwrap() + 7;
            let (x, y) = two_nums(&s[p..]);
            Level::Max(x, y)
        } else if find(s, b"\"param\":").is_some() {
            Level::Param(num_after(s, b"\"param\":"))
        } else {
            panic!("unknown level: {}", String::from_utf8_lossy(s));
        };
        st.set_level(id, l);
        Rec_::Other
    } else if k.starts_with(b"meta\":") {
        Rec_::Other
    } else {
        Rec_::Decl(parse_decl(s))
    }
}

fn two_nums(s: &[u8]) -> (u32, u32) {
    let txt = std::str::from_utf8(s).unwrap();
    let end = txt.find(']').unwrap();
    let mut it = txt[..end].split(',').map(|x| x.trim().parse::<u32>().unwrap());
    (it.next().unwrap(), it.next().unwrap())
}

fn u(v: &Value, k: &str) -> u32 {
    v.get(k).and_then(|x| x.as_u64()).unwrap_or_else(|| panic!("missing {} in {}", k, v)) as u32
}
fn lps(v: &Value) -> Vec<u32> {
    v["levelParams"].as_array().map(|a| a.iter().map(|x| x.as_u64().unwrap() as u32).collect()).unwrap_or_default()
}

fn parse_decl(s: &[u8]) -> Decl {
    let v: Value = serde_json::from_slice(s).expect("decl json");
    let (tag, body) = v.as_object().unwrap().iter().next().unwrap();
    let mut d = Decl {
        kind: DeclKind::Thm,
        name: 0,
        level_params: lps(body),
        ty: 0,
        value: None,
        extra: String::new(),
        types: vec![],
        ctors: vec![],
        recs: vec![],
    };
    match tag.as_str() {
        "thm" | "def" | "opaque" => {
            d.kind = match tag.as_str() {
                "thm" => DeclKind::Thm,
                "def" => DeclKind::Def,
                _ => DeclKind::Opaque,
            };
            d.name = u(body, "name");
            d.ty = u(body, "type");
            d.value = Some(u(body, "value"));
            if let Some(sf) = body.get("safety") {
                d.extra = sf.to_string();
            }
            if let Some(us) = body.get("isUnsafe") {
                d.extra = us.to_string();
            }
        }
        "axiom" => {
            d.kind = DeclKind::Axiom;
            d.name = u(body, "name");
            d.ty = u(body, "type");
            d.extra = body.get("isUnsafe").map(|x| x.to_string()).unwrap_or_default();
        }
        "quot" => {
            d.kind = DeclKind::Quot;
            d.name = u(body, "name");
            d.ty = u(body, "type");
            d.extra = body["kind"].to_string();
        }
        "inductive" => {
            d.kind = DeclKind::Inductive;
            for t in body["types"].as_array().unwrap() {
                d.types.push(IndType { name: u(t, "name"), nparams: u(t, "numParams"), nindices: u(t, "numIndices"), ty: u(t, "type") });
                if d.level_params.is_empty() {
                    d.level_params = lps(t);
                }
                d.extra.push_str(&t["isUnsafe"].to_string());
            }
            for c in body["ctors"].as_array().unwrap() {
                d.ctors.push(Ctor { name: u(c, "name"), cidx: u(c, "cidx"), nparams: u(c, "numParams"), nfields: u(c, "numFields"), ty: u(c, "type") });
            }
            for r in body["recs"].as_array().unwrap() {
                let rules = r["rules"].as_array().unwrap().iter().map(|x| (u(x, "ctor"), u(x, "nfields"), u(x, "rhs"))).collect();
                d.recs.push(Rec { name: u(r, "name"), ty: u(r, "type"), level_params: lps(r), rules });
            }
            d.name = d.types[0].name;
            d.ty = d.types[0].ty;
        }
        other => panic!("unknown declaration kind {}", other),
    }
    d
}

impl Decl {
    /// Every name this declaration block introduces.
    pub fn all_names(&self) -> Vec<u32> {
        if self.kind != DeclKind::Inductive {
            return vec![self.name];
        }
        let mut v: Vec<u32> = self.types.iter().map(|t| t.name).collect();
        v.extend(self.ctors.iter().map(|c| c.name));
        v.extend(self.recs.iter().map(|r| r.name));
        v
    }
}
