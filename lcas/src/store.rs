//! Append-only arena for a lean4export stream: names, universe levels and
//! expressions. Expression columns are file-backed shared mappings of sparse
//! files, so the kernel can evict pages instead of needing RAM (this machine
//! has no swap, and the original proof has ~1.07e9 expression nodes).
//!
//! The store has **one writer and any number of readers**. Every mutator
//! takes `&self`, and nothing ever moves once written: expression columns are
//! fixed mappings and the other tables are [`Arena`]s of chunks that are
//! never reallocated. So the parser can keep appending while workers read
//! what was already written. The caller must make sure a reader only reads
//! entries written before something that synchronises with it (in `scan`,
//! the channel that hands a declaration to a worker), and that only one
//! thread writes.

use memmap2::MmapMut;
use std::fs::OpenOptions;
use std::path::Path;
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

/// A fixed-capacity array of `Copy` values backed by a sparse file.
pub struct Col<T: Copy> {
    _map: MmapMut,
    ptr: *mut T,
    cap: usize,
}

// One writer, readers of other indices: see the module documentation.
unsafe impl<T: Copy + Send> Send for Col<T> {}
unsafe impl<T: Copy + Sync> Sync for Col<T> {}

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
        let mut map = unsafe { MmapMut::map_mut(&f) }.expect("mmap");
        let ptr = map.as_mut_ptr() as *mut T;
        Col { _map: map, ptr, cap }
    }
    #[inline]
    pub fn get(&self, i: usize) -> T {
        assert!(i < self.cap, "index {} over capacity {}", i, self.cap);
        unsafe { self.ptr.add(i).read() }
    }
    #[inline]
    pub fn set(&self, i: usize, v: T) {
        assert!(i < self.cap, "index {} over capacity {}", i, self.cap);
        unsafe { self.ptr.add(i).write(v) }
    }
}

const CHUNK_BITS: u32 = 10;
const CHUNKS: usize = 40;

/// A growable array whose elements never move: chunk `c` holds
/// `2^(c + CHUNK_BITS)` elements and, once allocated, stays where it is.
/// One writer (`set`, `push`); readers may run concurrently on entries
/// written before (see the module documentation). Unwritten entries read as
/// `T::default()`.
pub struct Arena<T: Copy + Default> {
    chunks: [AtomicPtr<T>; CHUNKS],
    len: AtomicUsize,
}

unsafe impl<T: Copy + Default + Send> Send for Arena<T> {}
unsafe impl<T: Copy + Default + Send + Sync> Sync for Arena<T> {}

impl<T: Copy + Default> Default for Arena<T> {
    fn default() -> Self {
        Arena { chunks: std::array::from_fn(|_| AtomicPtr::new(std::ptr::null_mut())), len: AtomicUsize::new(0) }
    }
}

impl<T: Copy + Default> Arena<T> {
    /// Chunk and offset of index `i`.
    #[inline]
    fn loc(i: usize) -> (usize, usize) {
        let j = (i >> CHUNK_BITS) + 1;
        let c = (usize::BITS - 1 - j.leading_zeros()) as usize;
        (c, i - (((1usize << c) - 1) << CHUNK_BITS))
    }
    fn chunk_len(c: usize) -> usize {
        1usize << (c as u32 + CHUNK_BITS)
    }
    #[inline]
    pub fn get(&self, i: usize) -> T {
        let (c, o) = Self::loc(i);
        let p = self.chunks[c].load(Ordering::Acquire);
        if p.is_null() { T::default() } else { unsafe { p.add(o).read() } }
    }
    /// Write entry `i` (the single writer only).
    pub fn set(&self, i: usize, v: T) {
        let (c, o) = Self::loc(i);
        let mut p = self.chunks[c].load(Ordering::Acquire);
        if p.is_null() {
            let b: Box<[T]> = vec![T::default(); Self::chunk_len(c)].into_boxed_slice();
            p = Box::into_raw(b) as *mut T;
            self.chunks[c].store(p, Ordering::Release);
        }
        unsafe { p.add(o).write(v) };
        if i >= self.len.load(Ordering::Relaxed) {
            self.len.store(i + 1, Ordering::Release);
        }
    }
    pub fn push(&self, v: T) -> usize {
        let i = self.len();
        self.set(i, v);
        i
    }
    /// One more than the highest index written.
    pub fn len(&self) -> usize {
        self.len.load(Ordering::Acquire)
    }
}

impl<T: Copy + Default> Drop for Arena<T> {
    fn drop(&mut self) {
        for (c, p) in self.chunks.iter().enumerate() {
            let p = p.load(Ordering::Acquire);
            if !p.is_null() {
                drop(unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(p, Self::chunk_len(c))) });
            }
        }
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

#[derive(Clone, Copy, Debug, Default)]
pub enum Level {
    #[default]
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
    /// Binder name id of a `Pi` (0 = anonymous or not recorded).
    bname: Col<u32>,
    /// One more than the largest loose de Bruijn index (0 = closed term).
    loose: Col<u32>,
    n_exprs: AtomicUsize,
    scratch_next: AtomicUsize,

    levels: Arena<Level>,
    level_pool: Arena<u32>,
    lit_hash: Arena<u128>,
    /// Small natural-number literal values plus one (0 = none), for display.
    lit_nat: Arena<u64>,

    // Names: prefix id and either a string (offset+1 into strbuf) or a number.
    name_pre: Arena<u32>,
    name_str: Arena<u64>,
    name_num: Arena<u32>,
    strbuf: Arena<u8>,
}

impl Store {
    pub fn new(dir: &Path, expr_cap: usize) -> Store {
        let st = Store {
            kind: Col::new(dir, "kind.map", expr_cap),
            a: Col::new(dir, "a.map", expr_cap),
            b: Col::new(dir, "b.map", expr_cap),
            c: Col::new(dir, "c.map", expr_cap),
            bname: Col::new(dir, "bname.map", expr_cap),
            loose: Col::new(dir, "loose.map", expr_cap),
            n_exprs: AtomicUsize::new(0),
            scratch_next: AtomicUsize::new(0),
            levels: Arena::default(),
            level_pool: Arena::default(),
            lit_hash: Arena::default(),
            lit_nat: Arena::default(),
            name_pre: Arena::default(),
            name_str: Arena::default(),
            name_num: Arena::default(),
            strbuf: Arena::default(),
        };
        st.levels.set(0, Level::Zero);
        st.set_name_num(0, 0, 0); // the anonymous name
        st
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
    pub fn set_binder_name(&self, e: u32, n: u32) {
        self.bname.set(e as usize, n);
    }
    /// Binder name id of a `Pi` expression (0 if none was recorded).
    pub fn binder_name(&self, e: u32) -> u32 {
        self.bname.get(e as usize)
    }
    /// One more than the highest expression id the export defined.
    pub fn n_exprs(&self) -> usize {
        self.n_exprs.load(Ordering::Acquire)
    }

    fn write_expr(&self, e: u32, k: K, a: u32, b: u32, c: u32) {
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
    }

    /// Store expression `e`. Children must already exist (the export emits
    /// them first), which lets the loose-bvar range be computed here.
    pub fn set_expr(&self, e: u32, k: K, a: u32, b: u32, c: u32) {
        self.write_expr(e, k, a, b, c);
        self.n_exprs.fetch_max(e as usize + 1, Ordering::Release);
    }

    /// Append a fresh expression after the highest id seen. Only safe once
    /// the export has been read completely (tests, post-processing).
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn push(&self, k: K, a: u32, b: u32, c: u32) -> u32 {
        let e = self.n_exprs() as u32;
        self.set_expr(e, k, a, b, c);
        e
    }

    /// Allocate a transient synthetic expression from the top of the
    /// capacity downwards, so it cannot collide with ids the export has yet
    /// to define. Release them all with `reset_scratch`. Writer only.
    pub fn push_scratch(&self, k: K, a: u32, b: u32, c: u32) -> u32 {
        let mut e = self.scratch_next.load(Ordering::Relaxed);
        if e == 0 {
            e = self.kind.cap - 1;
        }
        assert!(e > self.n_exprs(), "scratch area exhausted");
        self.scratch_next.store(e - 1, Ordering::Relaxed);
        self.write_expr(e as u32, k, a, b, c);
        e as u32
    }
    pub fn reset_scratch(&self) {
        self.scratch_next.store(0, Ordering::Relaxed);
    }

    pub fn const_levels(&self, e: u32) -> Vec<u32> {
        let (o, n) = (self.b(e) as usize, self.c(e) as usize);
        (o..o + n).map(|i| self.level_pool.get(i)).collect()
    }

    pub fn push_levels(&self, ls: &[u32]) -> u32 {
        let o = self.level_pool.len() as u32;
        for &l in ls {
            self.level_pool.push(l);
        }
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

    // ---- literals ----

    pub fn lit(&self, i: u32) -> u128 {
        self.lit_hash.get(i as usize)
    }
    pub fn push_lit(&self, h: u128) -> u32 {
        self.push_lit_nat(h, None)
    }
    /// A literal, with its value when it is a natural number below 2^63.
    pub fn push_lit_nat(&self, h: u128, v: Option<u64>) -> u32 {
        let i = self.lit_hash.push(h);
        self.lit_nat.set(i, v.map_or(0, |v| v + 1));
        i as u32
    }
    /// The value of a natural-number literal, if it was small.
    pub fn lit_nat(&self, i: u32) -> Option<u64> {
        if (i as usize) < self.lit_nat.len() {
            self.lit_nat.get(i as usize).checked_sub(1)
        } else {
            None
        }
    }

    // ---- levels ----

    pub fn level(&self, id: u32) -> Level {
        self.levels.get(id as usize)
    }
    pub fn n_levels(&self) -> usize {
        self.levels.len()
    }
    pub fn set_level(&self, id: u32, l: Level) {
        self.levels.set(id as usize, l);
    }

    // ---- names ----

    pub fn set_name_str(&self, id: u32, pre: u32, s: &[u8]) {
        let i = id as usize;
        self.name_pre.set(i, pre);
        self.name_str.set(i, self.strbuf.len() as u64 + 1);
        self.name_num.set(i, 0);
        for &c in s {
            self.strbuf.push(c);
        }
        self.strbuf.push(0);
    }
    pub fn set_name_num(&self, id: u32, pre: u32, n: u32) {
        let i = id as usize;
        self.name_pre.set(i, pre);
        self.name_str.set(i, 0);
        self.name_num.set(i, n);
    }
    /// Append a fresh string name component (for synthetic declarations).
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn push_name(&self, pre: u32, s: &str) -> u32 {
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
            let s = self.name_str.get(i as usize);
            if s != 0 {
                let mut bytes = Vec::new();
                let mut p = (s - 1) as usize;
                loop {
                    let c = self.strbuf.get(p);
                    if c == 0 {
                        break;
                    }
                    bytes.push(c);
                    p += 1;
                }
                parts.push(String::from_utf8_lossy(&bytes).into_owned());
            } else {
                parts.push(self.name_num.get(i as usize).to_string());
            }
            i = self.name_pre.get(i as usize);
        }
        parts.reverse();
        parts.join(".")
    }
}

#[cfg(test)]
mod arena_tests {
    use super::Arena;

    #[test]
    fn chunks_cover_indices_without_gaps() {
        let mut next = 0;
        for c in 0..12 {
            let len = Arena::<u8>::chunk_len(c);
            assert_eq!(Arena::<u8>::loc(next), (c, 0));
            assert_eq!(Arena::<u8>::loc(next + len - 1), (c, len - 1));
            next += len;
        }
    }

    #[test]
    fn readers_see_what_the_writer_published() {
        let a: Arena<u64> = Arena::default();
        let (tx, rx) = crossbeam_channel::bounded::<usize>(64);
        std::thread::scope(|s| {
            s.spawn(|| {
                for i in 0..200_000usize {
                    a.set(i, i as u64 * 3 + 1);
                    if i % 1000 == 999 {
                        tx.send(i).unwrap();
                    }
                }
                drop(tx);
            });
            s.spawn(|| {
                for upto in rx.iter() {
                    for i in (0..=upto).step_by(97) {
                        assert_eq!(a.get(i), i as u64 * 3 + 1);
                    }
                }
            });
        });
        assert_eq!(a.len(), 200_000);
        assert_eq!(a.get(10_000_000), 0);
    }
}
