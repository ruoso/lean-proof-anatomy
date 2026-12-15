//! Append-only arena for a lean4export stream: names, universe levels and
//! expressions. Expression columns are file-backed shared mappings of sparse
//! files, so the kernel can evict pages instead of needing RAM (this machine
//! has no swap, and the original proof has ~1.07e9 expression nodes).

use memmap2::MmapMut;
use std::fs::OpenOptions;
use std::path::Path;

/// A fixed-capacity array of `Copy` values backed by a sparse file.
pub struct Col<T: Copy> {
    map: MmapMut,
    cap: usize,
    _t: std::marker::PhantomData<T>,
}

impl<T: Copy> Col<T> {
    pub fn new(dir: &Path, name: &str, cap: usize) -> Col<T> {
        let path = dir.join(name);
        let f = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(true)
            .open(&path)
            .unwrap_or_else(|e| panic!("{}: {}", path.display(), e));
        f.set_len((cap * std::mem::size_of::<T>()) as u64).expect("set_len");
        let map = unsafe { MmapMut::map_mut(&f) }.expect("mmap");
        Col { map, cap, _t: std::marker::PhantomData }
    }
    #[inline]
    pub fn get(&self, i: usize) -> T {
        assert!(i < self.cap, "index {} over capacity {}", i, self.cap);
        unsafe { *(self.map.as_ptr() as *const T).add(i) }
    }
    #[inline]
    pub fn set(&mut self, i: usize, v: T) {
        assert!(i < self.cap, "index {} over capacity {}", i, self.cap);
        unsafe { *(self.map.as_mut_ptr() as *mut T).add(i) = v }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum K {
    Undef = 0,
    BVar,   // a = de Bruijn index
    Sort,   // a = level id
    Const,  // a = name id, b = offset into level pool, c = number of levels
    App,    // a = fn, b = arg
    Lam,    // a = binder type, b = body, c = binder info
    Pi,     // a = binder type, b = body, c = binder info
    Let,    // a = type, b = value, c = body
    NatLit, // a = index into literal hashes
    StrLit, // a = index into literal hashes
    Proj,   // a = structure type name, b = field index, c = struct expr
    MData,  // a = inner expr
}

impl K {
    fn from_u8(x: u8) -> K {
        use K::*;
        [Undef, BVar, Sort, Const, App, Lam, Pi, Let, NatLit, StrLit, Proj, MData][x as usize]
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Level {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32), // name id
}

pub struct Store {
    kind: Col<u8>,
    a: Col<u32>,
    b: Col<u32>,
    c: Col<u32>,
    /// One more than the largest loose de Bruijn index (0 = closed term).
    loose: Col<u32>,
    pub n_exprs: usize,
    scratch_next: usize,

    pub levels: Vec<Level>,
    pub level_pool: Vec<u32>,
    pub lit_hash: Vec<u128>,

    // Names: prefix id and either a string (offset+1 into strbuf) or a number.
    pub name_pre: Vec<u32>,
    name_str: Vec<u64>,
    name_num: Vec<u32>,
    strbuf: Vec<u8>,
}

impl Store {
    pub fn new(dir: &Path, expr_cap: usize) -> Store {
        Store {
            kind: Col::new(dir, "kind.map", expr_cap),
            a: Col::new(dir, "a.map", expr_cap),
            b: Col::new(dir, "b.map", expr_cap),
            c: Col::new(dir, "c.map", expr_cap),
            loose: Col::new(dir, "loose.map", expr_cap),
            n_exprs: 0,
            scratch_next: 0,
            levels: vec![Level::Zero],
            level_pool: Vec::new(),
            lit_hash: Vec::new(),
            name_pre: vec![0],
            name_str: vec![0],
            name_num: vec![0],
            strbuf: Vec::new(),
        }
    }

    // ---- expressions ----

    #[inline]
    pub fn kind(&self, e: u32) -> K {
        K::from_u8(self.kind.get(e as usize))
    }
    #[inline]
    pub fn a(&self, e: u32) -> u32 {
        self.a.get(e as usize)
    }
    #[inline]
    pub fn b(&self, e: u32) -> u32 {
        self.b.get(e as usize)
    }
    #[inline]
    pub fn c(&self, e: u32) -> u32 {
        self.c.get(e as usize)
    }
    #[inline]
    pub fn loose(&self, e: u32) -> u32 {
        self.loose.get(e as usize)
    }

    /// Store expression `e`. Children must already exist (the export emits
    /// them first), which lets the loose-bvar range be computed here.
    pub fn set_expr(&mut self, e: u32, k: K, a: u32, b: u32, c: u32) {
        let lo = match k {
            K::BVar => a + 1,
            K::App => self.loose(a).max(self.loose(b)),
            K::Lam | K::Pi => self.loose(a).max(self.loose(b).saturating_sub(1)),
            K::Let => self.loose(a).max(self.loose(b)).max(self.loose(c).saturating_sub(1)),
            K::Proj => self.loose(c),
            K::MData => self.loose(a),
            _ => 0,
        };
        let i = e as usize;
        self.kind.set(i, k as u8);
        self.a.set(i, a);
        self.b.set(i, b);
        self.c.set(i, c);
        self.loose.set(i, lo);
        if i + 1 > self.n_exprs {
            self.n_exprs = i + 1;
        }
    }

    /// Append a fresh expression after the highest id seen. Only safe once
    /// the export has been read completely (tests, post-processing).
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn push(&mut self, k: K, a: u32, b: u32, c: u32) -> u32 {
        let e = self.n_exprs as u32;
        self.set_expr(e, k, a, b, c);
        e
    }

    /// Allocate a transient synthetic expression from the top of the
    /// capacity downwards, so it cannot collide with ids the export has yet
    /// to define. Release them all with `reset_scratch`.
    pub fn push_scratch(&mut self, k: K, a: u32, b: u32, c: u32) -> u32 {
        if self.scratch_next == 0 {
            self.scratch_next = self.kind.cap - 1;
        }
        let e = self.scratch_next;
        assert!(e > self.n_exprs, "scratch area exhausted");
        self.scratch_next -= 1;
        let saved = self.n_exprs;
        self.set_expr(e as u32, k, a, b, c);
        self.n_exprs = saved;
        e as u32
    }
    pub fn reset_scratch(&mut self) {
        self.scratch_next = 0;
    }

    pub fn const_levels(&self, e: u32) -> &[u32] {
        let (o, n) = (self.b(e) as usize, self.c(e) as usize);
        &self.level_pool[o..o + n]
    }

    pub fn push_levels(&mut self, ls: &[u32]) -> u32 {
        let o = self.level_pool.len() as u32;
        self.level_pool.extend_from_slice(ls);
        o
    }

    /// Skip metadata wrappers.
    #[inline]
    pub fn strip(&self, mut e: u32) -> u32 {
        while self.kind(e) == K::MData {
            e = self.a(e);
        }
        e
    }

    /// Head constant of an application spine and its arguments, if any.
    pub fn app_spine(&self, e: u32, args: &mut Vec<u32>) -> u32 {
        args.clear();
        let mut f = self.strip(e);
        while self.kind(f) == K::App {
            args.push(self.b(f));
            f = self.strip(self.a(f));
        }
        args.reverse();
        f
    }

    // ---- levels ----

    pub fn set_level(&mut self, id: u32, l: Level) {
        let i = id as usize;
        if i >= self.levels.len() {
            self.levels.resize(i + 1, Level::Zero);
        }
        self.levels[i] = l;
    }

    // ---- names ----

    fn grow_names(&mut self, id: usize) {
        if id >= self.name_pre.len() {
            self.name_pre.resize(id + 1, 0);
            self.name_str.resize(id + 1, 0);
            self.name_num.resize(id + 1, 0);
        }
    }
    pub fn set_name_str(&mut self, id: u32, pre: u32, s: &[u8]) {
        let i = id as usize;
        self.grow_names(i);
        self.name_pre[i] = pre;
        self.name_str[i] = self.strbuf.len() as u64 + 1;
        self.strbuf.extend_from_slice(s);
        self.strbuf.push(0);
    }
    pub fn set_name_num(&mut self, id: u32, pre: u32, n: u32) {
        let i = id as usize;
        self.grow_names(i);
        self.name_pre[i] = pre;
        self.name_str[i] = 0;
        self.name_num[i] = n;
    }
    /// Append a fresh string name component (for synthetic declarations).
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn push_name(&mut self, pre: u32, s: &str) -> u32 {
        let id = self.name_pre.len() as u32;
        self.set_name_str(id, pre, s.as_bytes());
        id
    }
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn n_names(&self) -> usize {
        self.name_pre.len()
    }

    pub fn name(&self, id: u32) -> String {
        let mut parts = Vec::new();
        let mut i = id;
        while i != 0 && parts.len() < 512 {
            let s = self.name_str[i as usize];
            if s != 0 {
                let st = (s - 1) as usize;
                let en = st + self.strbuf[st..].iter().position(|&c| c == 0).unwrap();
                parts.push(String::from_utf8_lossy(&self.strbuf[st..en]).into_owned());
            } else {
                parts.push(self.name_num[i as usize].to_string());
            }
            i = self.name_pre[i as usize];
        }
        parts.reverse();
        parts.join(".")
    }
}
