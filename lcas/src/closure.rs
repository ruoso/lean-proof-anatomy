//! Exact closure sizes of every node of the content graph, and the balance
//! ranking derived from them.
//!
//! The closure of v is every node v reaches, v included. Storing all of
//! them is out of the question for a large graph (the original proof would
//! need ~1.1M × 1.1M bits), so the bits are taken in **blocks** of
//! consecutive node ids. For a block [lo, hi), one pass over the nodes in id
//! order (dependencies first) gives each node the row of block bits it
//! reaches: the OR of its children's rows, plus its own bit. The popcounts
//! of the rows are added to the counts and the block is thrown away.
//!
//! What keeps this cheap:
//! * edges go from higher ids to lower ones, so nodes below `lo` reach
//!   nothing in the block and are skipped;
//! * nodes reaching nothing in the block get no row;
//! * a node outside the block with one non-empty child shares that child's
//!   row instead of copying it;
//! * blocks are independent, so threads take them in parallel.
//!
//! Rows live in a sparse file per thread, mapped into memory: the page cache
//! holds what fits and the kernel writes back the rest.
//!
//! The pass can also keep what it computes: an [`Index`] of every closure,
//! as a stack of increasingly precise bitmaps (see there).

use crate::dom::Csr;
use memmap2::{Mmap, MmapMut};
use std::fs::{File, OpenOptions};
use std::io::{BufWriter, Write};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

#[cfg(target_endian = "big")]
compile_error!("closure index files are read in place as little-endian u64");

const NONE: u32 = u32::MAX;
/// No row for this node in this region.
const NO_ROW: u64 = u64::MAX;
/// Words per sub-region (4096 bits).
const SUB: usize = 64;

/// Closure sizes: all nodes, and project nodes only.
pub struct Counts {
    pub all: Vec<u32>,
    pub proj: Vec<u32>,
}

pub struct Params {
    /// Bits per block (rounded up to a multiple of 64).
    pub block_bits: usize,
    pub threads: usize,
}

impl Default for Params {
    fn default() -> Self {
        let cores = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
        Params { block_bits: 16384, threads: cores.saturating_sub(2).clamp(1, 16) }
    }
}

/// A thread's rows: a sparse file of `u64` words, mapped.
struct Rows {
    _map: MmapMut,
    ptr: *mut u64,
    len: usize,
}

impl Rows {
    fn new(path: &Path, words: usize) -> Rows {
        let f = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(true)
            .open(path)
            .unwrap_or_else(|e| panic!("{}: {}", path.display(), e));
        f.set_len((words.max(1) * 8) as u64).expect("set_len");
        let mut map = unsafe { MmapMut::map_mut(&f) }.expect("mmap");
        let ptr = map.as_mut_ptr() as *mut u64;
        Rows { _map: map, ptr, len: words }
    }
    #[inline]
    fn row(&self, slot: u32, w: usize) -> &[u64] {
        let o = slot as usize * w;
        assert!(o + w <= self.len);
        unsafe { std::slice::from_raw_parts(self.ptr.add(o), w) }
    }
    #[inline]
    #[allow(clippy::mut_from_ref)]
    fn row_mut(&self, slot: u32, w: usize) -> &mut [u64] {
        let o = slot as usize * w;
        assert!(o + w <= self.len);
        unsafe { std::slice::from_raw_parts_mut(self.ptr.add(o), w) }
    }
}

struct Scratch {
    rows: Rows,
    slot: Vec<u32>,
    /// This block's counts per node (all, project).
    ca: Vec<u32>,
    cp: Vec<u32>,
    all: Vec<u32>,
    proj: Vec<u32>,
}

/// Where a block's rows go when an index is kept: the region's data and
/// offsets files.
struct Out {
    dat: BufWriter<File>,
    /// Data length so far, in words.
    len: u64,
    /// Data offset of each row slot.
    slot_off: Vec<u64>,
    /// Data offset of each node's row (from `lo`), or `NO_ROW`.
    off: Vec<u64>,
}

impl Out {
    fn word(&mut self, x: u64) {
        self.dat.write_all(&x.to_le_bytes()).expect("write closure index");
        self.len += 1;
    }
    /// A row as: sub-region mask, word mask of each non-empty sub-region,
    /// the non-empty words.
    fn row(&mut self, row: &[u64]) -> u64 {
        let at = self.len;
        let subs = row.len().div_ceil(SUB);
        let mut sub = 0u64;
        for i in 0..subs {
            if row[i * SUB..((i + 1) * SUB).min(row.len())].iter().any(|&x| x != 0) {
                sub |= 1 << i;
            }
        }
        self.word(sub);
        let mut b = sub;
        while b != 0 {
            let i = b.trailing_zeros() as usize;
            b &= b - 1;
            let mut m = 0u64;
            for (j, &x) in row[i * SUB..((i + 1) * SUB).min(row.len())].iter().enumerate() {
                if x != 0 {
                    m |= 1 << j;
                }
            }
            self.word(m);
        }
        for &x in row {
            if x != 0 {
                self.word(x);
            }
        }
        at
    }
}

/// One block's pass. Rows are written whole before they are read, so the
/// file needs no clearing between blocks.
fn block(succ: &Csr, is_proj: &[bool], lo: usize, hi: usize, s: &mut Scratch, mut out: Option<&mut Out>) {
    let n = is_proj.len();
    let w = (hi - lo).div_ceil(64);
    let mut mask = vec![0u64; w];
    for v in lo..hi {
        if is_proj[v] {
            mask[(v - lo) / 64] |= 1 << ((v - lo) % 64);
        }
    }
    let mut next = 0u32;
    let mut kids: Vec<u32> = Vec::new();
    for v in lo..n {
        kids.clear();
        for &d in &succ.targets[succ.offsets[v] as usize..succ.offsets[v + 1] as usize] {
            let d = d as usize;
            if d >= lo && s.slot[d] != NONE {
                kids.push(d as u32);
            }
        }
        let own = v < hi;
        let (ca, cp) = if !own && kids.is_empty() {
            s.slot[v] = NONE;
            if let Some(o) = out.as_deref_mut() {
                o.off.push(NO_ROW);
            }
            (0, 0)
        } else if !own && kids.len() == 1 {
            let k = kids[0] as usize;
            s.slot[v] = s.slot[k];
            if let Some(o) = out.as_deref_mut() {
                let x = o.slot_off[s.slot[v] as usize];
                o.off.push(x);
            }
            (s.ca[k], s.cp[k])
        } else {
            let sl = next;
            next += 1;
            s.slot[v] = sl;
            let row = s.rows.row_mut(sl, w);
            match kids.first() {
                Some(&k) => row.copy_from_slice(s.rows.row(s.slot[k as usize], w)),
                None => row.fill(0),
            }
            for &k in kids.iter().skip(1) {
                let r = s.rows.row(s.slot[k as usize], w);
                for (a, b) in row.iter_mut().zip(r) {
                    *a |= *b;
                }
            }
            if own {
                row[(v - lo) / 64] |= 1 << ((v - lo) % 64);
            }
            let ca: u32 = row.iter().map(|x| x.count_ones()).sum();
            let cp: u32 = row.iter().zip(&mask).map(|(x, m)| (x & m).count_ones()).sum();
            if let Some(o) = out.as_deref_mut() {
                let at = o.row(row);
                debug_assert_eq!(o.slot_off.len(), sl as usize);
                o.slot_off.push(at);
                o.off.push(at);
            }
            (ca, cp)
        };
        s.ca[v] = ca;
        s.cp[v] = cp;
        s.all[v] += ca;
        s.proj[v] += cp;
    }
}

/// Closure sizes of every node. `succ` must only have edges to lower ids.
/// Row files go to `work`; `progress(done, blocks)` is called after each
/// block. With `index`, every closure is also kept there (see [`Index`]).
pub fn closure_counts(
    succ: &Csr,
    is_proj: &[bool],
    work: &Path,
    p: &Params,
    index: Option<&Path>,
    progress: &(dyn Fn(usize, usize) + Sync),
) -> Counts {
    let n = is_proj.len();
    assert_eq!(succ.offsets.len(), n + 1);
    for v in 0..n {
        for &d in &succ.targets[succ.offsets[v] as usize..succ.offsets[v + 1] as usize] {
            assert!((d as usize) < v, "edge {} -> {} is not dependency-ordered", v, d);
        }
    }
    std::fs::create_dir_all(work).expect("work dir");
    let bb = p.block_bits.div_ceil(64).max(1) * 64;
    assert!(bb <= 64 * SUB * 64, "blocks of at most {} bits", 64 * SUB * 64);
    if let Some(ix) = index {
        std::fs::remove_dir_all(ix).ok();
        std::fs::create_dir_all(ix).expect("index dir");
    }
    let blocks: Vec<(usize, usize)> = (0..n).step_by(bb).map(|lo| (lo, (lo + bb).min(n))).collect();
    let threads = p.threads.clamp(1, blocks.len().max(1));
    let next = AtomicUsize::new(0);
    let done = AtomicUsize::new(0);
    let total = Mutex::new(Counts { all: vec![0; n], proj: vec![0; n] });
    std::thread::scope(|sc| {
        for t in 0..threads {
            let (blocks, next, done, total) = (&blocks, &next, &done, &total);
            sc.spawn(move || {
                // At most one row per node at or above `lo`.
                let mut s = Scratch {
                    rows: Rows::new(&work.join(format!("closure_rows.{}", t)), n * (bb / 64)),
                    slot: vec![NONE; n],
                    ca: vec![0; n],
                    cp: vec![0; n],
                    all: vec![0; n],
                    proj: vec![0; n],
                };
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&(lo, hi)) = blocks.get(i) else { break };
                    match index {
                        None => block(succ, is_proj, lo, hi, &mut s, None),
                        Some(ix) => {
                            let r = lo / bb;
                            let f = File::create(ix.join(format!("r{}.dat", r))).expect("index data");
                            let mut o = Out { dat: BufWriter::with_capacity(1 << 20, f), len: 0, slot_off: Vec::new(), off: Vec::with_capacity(n - lo) };
                            block(succ, is_proj, lo, hi, &mut s, Some(&mut o));
                            o.dat.flush().expect("write closure index");
                            let mut w = BufWriter::with_capacity(1 << 20, File::create(ix.join(format!("r{}.off", r))).expect("index offsets"));
                            for x in &o.off {
                                w.write_all(&x.to_le_bytes()).unwrap();
                            }
                            w.flush().expect("write closure index");
                        }
                    }
                    progress(done.fetch_add(1, Ordering::Relaxed) + 1, blocks.len());
                }
                let mut tot = total.lock().unwrap();
                for v in 0..n {
                    tot.all[v] += s.all[v];
                    tot.proj[v] += s.proj[v];
                }
            });
        }
    });
    for t in 0..threads {
        std::fs::remove_file(work.join(format!("closure_rows.{}", t))).ok();
    }
    if let Some(ix) = index {
        Index::finish(ix, n, succ.targets.len(), bb, blocks.len());
    }
    total.into_inner().unwrap()
}

/// Every node's closure, as a stack of increasingly precise bitmaps over
/// node ids, in memory-mapped files:
///
/// 1. per node, which regions (blocks of `block_bits` ids) it reaches
///    anything in (`l0`);
/// 2. per node and region, which sub-regions of 4096 ids (`r{R}.dat`, first
///    word of the row);
/// 3. per sub-region, which of its 64-bit words are non-empty;
/// 4. the non-empty words.
///
/// Each level is only read where the one above says there is something.
/// `r{R}.off` gives the start of each node's row in region R (nodes below
/// the region reach nothing in it and have no entry). Nodes whose closure
/// in a region equals a single child's share its row.
pub struct Index {
    pub n: usize,
    /// Bits per region.
    pub bb: usize,
    pub regions: usize,
    l0w: usize,
    l0: Mmap,
    off: Vec<Mmap>,
    dat: Vec<Mmap>,
}

/// One node's closure within one region.
#[derive(Clone, Copy)]
pub struct Row<'a> {
    pub sub: u64,
    pub masks: &'a [u64],
    pub words: &'a [u64],
}

impl Row<'_> {
    /// Into a dense row of the region's words.
    pub fn decode(&self, dense: &mut [u64]) {
        dense.fill(0);
        let (mut b, mut mi, mut wi) = (self.sub, 0, 0);
        while b != 0 {
            let s = b.trailing_zeros() as usize;
            b &= b - 1;
            let mut m = self.masks[mi];
            mi += 1;
            while m != 0 {
                let j = m.trailing_zeros() as usize;
                m &= m - 1;
                dense[s * SUB + j] = self.words[wi];
                wi += 1;
            }
        }
    }
}

const INDEX_MAGIC: &[u8; 8] = b"lcasIX01";

fn words(m: &Mmap) -> &[u64] {
    // mmaps are page-aligned; files are little-endian u64s.
    unsafe { std::slice::from_raw_parts(m.as_ptr() as *const u64, m.len() / 8) }
}

fn map(path: &Path) -> Option<Mmap> {
    let f = File::open(path).ok()?;
    if f.metadata().ok()?.len() == 0 {
        // Mapping an empty file fails on some systems; map a placeholder.
        return Some(MmapMut::map_anon(8).ok()?.make_read_only().ok()?);
    }
    unsafe { Mmap::map(&f) }.ok()
}

impl Index {
    /// Writes `l0` and `meta` once every region is written.
    fn finish(ix: &Path, n: usize, n_edges: usize, bb: usize, regions: usize) {
        let l0w = regions.div_ceil(64).max(1);
        let mut l0 = vec![0u64; n * l0w];
        for r in 0..regions {
            let m = map(&ix.join(format!("r{}.off", r))).expect("index offsets");
            let lo = r * bb;
            for (i, &o) in words(&m).iter().enumerate().take(n - lo) {
                if o != NO_ROW {
                    l0[(lo + i) * l0w + r / 64] |= 1 << (r % 64);
                }
            }
        }
        let mut w = BufWriter::new(File::create(ix.join("l0")).expect("index l0"));
        for x in &l0 {
            w.write_all(&x.to_le_bytes()).unwrap();
        }
        w.flush().expect("write closure index");
        let mut m = Vec::new();
        m.extend_from_slice(INDEX_MAGIC);
        for x in [n, n_edges, bb, regions] {
            m.extend_from_slice(&(x as u64).to_le_bytes());
        }
        std::fs::write(ix.join("meta"), m).expect("index meta");
    }

    /// The index in `ix`, if complete and made for a graph of this size.
    pub fn open(ix: &Path, n: usize, n_edges: usize) -> Option<Index> {
        let m = std::fs::read(ix.join("meta")).ok()?;
        if m.len() != 40 || &m[..8] != INDEX_MAGIC {
            return None;
        }
        let f = |i: usize| u64::from_le_bytes(m[8 + i * 8..16 + i * 8].try_into().unwrap()) as usize;
        if f(0) != n || f(1) != n_edges {
            return None;
        }
        let (bb, regions) = (f(2), f(3));
        let l0w = regions.div_ceil(64).max(1);
        let l0 = map(&ix.join("l0"))?;
        let mut off = Vec::new();
        let mut dat = Vec::new();
        for r in 0..regions {
            off.push(map(&ix.join(format!("r{}.off", r)))?);
            dat.push(map(&ix.join(format!("r{}.dat", r)))?);
        }
        if words(&l0).len() < n * l0w {
            return None;
        }
        Some(Index { n, bb, regions, l0w, l0, off, dat })
    }

    /// Words per region.
    pub fn w(&self) -> usize {
        self.bb / 64
    }

    /// Words in region `r` (the last one may be short).
    pub fn w_of(&self, r: usize) -> usize {
        (self.n - r * self.bb).min(self.bb).div_ceil(64)
    }

    /// The regions `v` reaches anything in.
    pub fn regions_of(&self, v: u32) -> impl Iterator<Item = usize> + '_ {
        let l = &words(&self.l0)[v as usize * self.l0w..(v as usize + 1) * self.l0w];
        l.iter().enumerate().flat_map(|(i, &w)| {
            let mut b = w;
            std::iter::from_fn(move || {
                if b == 0 {
                    return None;
                }
                let r = b.trailing_zeros() as usize;
                b &= b - 1;
                Some(i * 64 + r)
            })
        })
    }

    pub fn row(&self, v: u32, r: usize) -> Option<Row<'_>> {
        let lo = r * self.bb;
        if (v as usize) < lo {
            return None;
        }
        let o = words(&self.off[r])[v as usize - lo];
        if o == NO_ROW {
            return None;
        }
        let d = &words(&self.dat[r])[o as usize..];
        let sub = d[0];
        let ns = sub.count_ones() as usize;
        let masks = &d[1..1 + ns];
        let nw: usize = masks.iter().map(|m| m.count_ones() as usize).sum();
        Some(Row { sub, masks, words: &d[1 + ns..1 + ns + nw] })
    }

    /// Whether `v` reaches `x` (itself included), reading one word.
    pub fn contains(&self, v: u32, x: u32) -> bool {
        if x > v {
            return false;
        }
        let r = x as usize / self.bb;
        let Some(row) = self.row(v, r) else { return false };
        let o = x as usize - r * self.bb;
        let (word, bit) = (o / 64, o % 64);
        let (s, j) = (word / SUB, word % SUB);
        if (row.sub >> s) & 1 == 0 {
            return false;
        }
        let mi = (row.sub & ((1u64 << s) - 1)).count_ones() as usize;
        let m = row.masks[mi];
        if (m >> j) & 1 == 0 {
            return false;
        }
        let wi = row.masks[..mi].iter().map(|x| x.count_ones() as usize).sum::<usize>() + (m & ((1u64 << j) - 1)).count_ones() as usize;
        (row.words[wi] >> bit) & 1 == 1
    }

    /// The closure of `v`, as node ids (for tests and small closures).
    pub fn members(&self, v: u32) -> Vec<u32> {
        let mut out = Vec::new();
        let mut dense = vec![0u64; self.w()];
        for r in self.regions_of(v) {
            let row = self.row(v, r).expect("l0 and offsets agree");
            row.decode(&mut dense);
            for (i, &x) in dense.iter().enumerate() {
                let mut b = x;
                while b != 0 {
                    out.push((r * self.bb + i * 64 + b.trailing_zeros() as usize) as u32);
                    b &= b - 1;
                }
            }
        }
        out
    }

    /// The split of `v` among its children, from their closures: the same
    /// result as `Dag::fanout` with every node its own group. `proj` is the
    /// project mask over node ids, 64 per word.
    pub fn fanout(&self, v: u32, succ: &Csr, proj: &[u64], top_pairs: usize) -> crate::fanout::Fanout {
        use crate::fanout::{ChildStat, Fanout};
        let kids: Vec<u32> = succ.neighbours(v).to_vec();
        let k = kids.len();
        let mut ch: Vec<ChildStat> = kids.iter().map(|&c| ChildStat { node: c, closure: 0, closure_proj: 0, exclusive: 0, exclusive_proj: 0 }).collect();
        let mut hist = vec![(0u64, 0u64); k + 1];
        let w = self.w();
        let mut dense = vec![0u64; k * w];
        // Bit-sliced counters of how many children reach each bit.
        let planes = (usize::BITS - k.leading_zeros()) as usize;
        let mut cnt = vec![0u64; planes.max(1)];
        let mut present: Vec<usize> = Vec::with_capacity(k);
        // First pass: closures; the pair matrix needs the largest children.
        let mut regions: Vec<usize> = self.regions_of(v).collect();
        regions.sort_unstable();
        let load = |r: usize, present: &mut Vec<usize>, dense: &mut [u64]| {
            present.clear();
            for (i, &c) in kids.iter().enumerate() {
                if let Some(row) = self.row(c, r) {
                    row.decode(&mut dense[i * w..(i + 1) * w]);
                    present.push(i);
                }
            }
        };
        let (mut total, mut total_proj) = (0u64, 0u64);
        for &r in &regions {
            load(r, &mut present, &mut dense);
            let pw = &proj[r * w..];
            for j in 0..self.w_of(r) {
                let pm = pw.get(j).copied().unwrap_or(0);
                cnt.iter_mut().for_each(|x| *x = 0);
                let (mut once, mut twice) = (0u64, 0u64);
                for &i in &present {
                    let x = dense[i * w + j];
                    if x == 0 {
                        continue;
                    }
                    twice |= once & x;
                    once |= x;
                    // ripple-carry add x into the counters
                    let mut carry = x;
                    for p in cnt.iter_mut() {
                        let t = *p & carry;
                        *p ^= carry;
                        carry = t;
                        if carry == 0 {
                            break;
                        }
                    }
                }
                if once == 0 {
                    continue;
                }
                total += once.count_ones() as u64;
                total_proj += (once & pm).count_ones() as u64;
                let only = once & !twice;
                for &i in &present {
                    let x = dense[i * w + j];
                    ch[i].closure += x.count_ones() as u64;
                    ch[i].closure_proj += (x & pm).count_ones() as u64;
                    ch[i].exclusive += (x & only).count_ones() as u64;
                    ch[i].exclusive_proj += (x & only & pm).count_ones() as u64;
                }
                let mut b = once;
                while b != 0 {
                    let t = b.trailing_zeros();
                    b &= b - 1;
                    let c: usize = cnt.iter().enumerate().map(|(p, x)| (((x >> t) & 1) as usize) << p).sum();
                    hist[c].0 += 1;
                    hist[c].1 += (pm >> t) & 1;
                }
            }
        }
        let mut order: Vec<usize> = (0..k).collect();
        order.sort_by_key(|&i| std::cmp::Reverse((ch[i].closure_proj, ch[i].closure)));
        order.truncate(top_pairs);
        let t = order.len();
        let mut pair = vec![(0u64, 0u64); t * t];
        if t > 1 {
            let mut tw = vec![0u64; t * w];
            for &r in &regions {
                let mut has = Vec::new();
                for (a, &i) in order.iter().enumerate() {
                    if let Some(row) = self.row(kids[i], r) {
                        row.decode(&mut tw[a * w..(a + 1) * w]);
                        has.push(a);
                    }
                }
                let pw = &proj[r * w..];
                for (ai, &a) in has.iter().enumerate() {
                    for &b in &has[ai + 1..] {
                        let (mut x, mut y) = (0u64, 0u64);
                        for j in 0..self.w_of(r) {
                            let m = tw[a * w + j] & tw[b * w + j];
                            x += m.count_ones() as u64;
                            y += (m & pw.get(j).copied().unwrap_or(0)).count_ones() as u64;
                        }
                        pair[a * t + b].0 += x;
                        pair[a * t + b].1 += y;
                    }
                }
            }
        }
        let own_proj = (proj[v as usize / 64] >> (v % 64)) & 1;
        Fanout { children: ch, hist, top: order.iter().map(|&i| kids[i]).collect(), pair, total, total_proj, own: 1, own_proj }
    }
}

/// The project mask over node ids, 64 per word.
pub fn proj_mask(is_proj: &[bool]) -> Vec<u64> {
    let mut m = vec![0u64; is_proj.len().div_ceil(64)];
    for (v, &p) in is_proj.iter().enumerate() {
        if p {
            m[v / 64] |= 1 << (v % 64);
        }
    }
    m
}

/// Balance of a node: its project closure without itself, minus the
/// largest child's project closure.
#[derive(Clone, Debug, PartialEq)]
pub struct Balance {
    pub node: u32,
    pub total: u64,
    pub biggest: u64,
    /// The child with the largest project closure (the lowest id on ties);
    /// `u32::MAX` if none.
    pub biggest_group: u32,
    pub children: u32,
}

/// Balances of the nodes with `want[v]`, from project closure sizes. The
/// graph is acyclic, so what v's children reach together is v's closure
/// without v.
pub fn balances(succ: &Csr, is_proj: &[bool], proj: &[u32], want: &[bool]) -> Vec<Balance> {
    let n = is_proj.len();
    let mut out = Vec::new();
    for v in 0..n {
        if !want[v] {
            continue;
        }
        let kids = &succ.targets[succ.offsets[v] as usize..succ.offsets[v + 1] as usize];
        let (mut biggest, mut bg) = (0u64, u32::MAX);
        for &c in kids {
            let x = proj[c as usize] as u64;
            if bg == u32::MAX || x > biggest || (x == biggest && c < bg) {
                biggest = x;
                bg = c;
            }
        }
        let total = proj[v] as u64 - is_proj[v] as u64;
        out.push(Balance { node: v as u32, total, biggest, biggest_group: bg, children: kids.len() as u32 });
    }
    out
}

const MAGIC: &[u8; 8] = b"lcasCL01";

/// `closure.bin`: magic, node count and edge count (u64 LE), then per node
/// the closure size (u32 LE) and project closure size (u32 LE).
pub fn save(path: &Path, c: &Counts, n_edges: usize) {
    let mut b = Vec::with_capacity(24 + c.all.len() * 8);
    b.extend_from_slice(MAGIC);
    b.extend_from_slice(&(c.all.len() as u64).to_le_bytes());
    b.extend_from_slice(&(n_edges as u64).to_le_bytes());
    for (a, p) in c.all.iter().zip(&c.proj) {
        b.extend_from_slice(&a.to_le_bytes());
        b.extend_from_slice(&p.to_le_bytes());
    }
    let tmp = path.with_extension("tmp");
    std::fs::write(&tmp, &b).expect("write closure counts");
    std::fs::rename(&tmp, path).expect("rename closure counts");
}

/// The counts in `path`, if it exists and was made for a graph of this
/// size.
pub fn load(path: &Path, n: usize, n_edges: usize) -> Option<Counts> {
    let b = std::fs::read(path).ok()?;
    let u64_at = |o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
    if b.len() != 24 + n * 8 || &b[..8] != MAGIC || u64_at(8) != n as u64 || u64_at(16) != n_edges as u64 {
        return None;
    }
    let u32_at = |o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap());
    Some(Counts { all: (0..n).map(|v| u32_at(24 + v * 8)).collect(), proj: (0..n).map(|v| u32_at(28 + v * 8)).collect() })
}

/// `closure.bin` and the index `closure.idx` in `dir`, built (file-backed,
/// rows in `work`) if either is missing or made for another graph.
pub fn load_or_build(dir: &Path, work: &Path, succ: &Csr, is_proj: &[bool], p: &Params, say: &(dyn Fn(&str) + Sync)) -> (Counts, Index) {
    let n = is_proj.len();
    let ne = succ.targets.len();
    let (cpath, ipath) = (dir.join("closure.bin"), dir.join("closure.idx"));
    if let (Some(c), Some(ix)) = (load(&cpath, n, ne), Index::open(&ipath, n, ne)) {
        say(&format!("closure sizes and index from {}", dir.display()));
        return (c, ix);
    }
    say(&format!("closure sizes and index: {} nodes, blocks of {} bits on {} threads", n, p.block_bits, p.threads));
    let c = closure_counts(succ, is_proj, work, p, Some(&ipath), &|d, b| {
        if d == b || d % 16 == 0 {
            say(&format!("  block {}/{}", d, b));
        }
    });
    save(&cpath, &c, ne);
    let ix = Index::open(&ipath, n, ne).expect("index just written");
    say(&format!("closure sizes -> {}, index -> {}", cpath.display(), ipath.display()));
    (c, ix)
}
