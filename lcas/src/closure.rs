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

use crate::dom::Csr;
use memmap2::MmapMut;
use std::fs::OpenOptions;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

const NONE: u32 = u32::MAX;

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

/// One block's pass. Rows are written whole before they are read, so the
/// file needs no clearing between blocks.
fn block(succ: &Csr, is_proj: &[bool], lo: usize, hi: usize, s: &mut Scratch) {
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
            (0, 0)
        } else if !own && kids.len() == 1 {
            let k = kids[0] as usize;
            s.slot[v] = s.slot[k];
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
/// block.
pub fn closure_counts(succ: &Csr, is_proj: &[bool], work: &Path, p: &Params, progress: &(dyn Fn(usize, usize) + Sync)) -> Counts {
    let n = is_proj.len();
    assert_eq!(succ.offsets.len(), n + 1);
    for v in 0..n {
        for &d in &succ.targets[succ.offsets[v] as usize..succ.offsets[v + 1] as usize] {
            assert!((d as usize) < v, "edge {} -> {} is not dependency-ordered", v, d);
        }
    }
    std::fs::create_dir_all(work).expect("work dir");
    let bb = p.block_bits.div_ceil(64).max(1) * 64;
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
                    block(succ, is_proj, lo, hi, &mut s);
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
    total.into_inner().unwrap()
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
