//! Folder of every declaration, and colours for the folder tree ("tree
//! colours"): the top-level directories split the hue circle, each directory
//! splits its own hue range among its subdirectories, at any depth, with a
//! gap between siblings. Depth darkens and saturates a little; adjacent
//! siblings alternate in lightness so that narrow hue steps stay apart.

use crate::model::Model;
use crate::source::Sources;
use eframe::egui::Color32;
use rustc_hash::FxHashMap;

pub const NO_DIR: u32 = u32::MAX;

pub struct Dir {
    pub name: String,
    /// Path from the source root, e.g. `New/Spanning/Bessel`.
    pub path: String,
    pub children: Vec<u32>,
    pub depth: u32,
    /// Declarations directly in it (after the fallbacks).
    pub count: usize,
    pub light: Color32,
    pub dark: Color32,
}

pub struct Folders {
    /// dirs[0] is the source root itself (files at top level).
    pub dirs: Vec<Dir>,
    /// Directory of each declaration, or NO_DIR (library, unknown).
    pub of: Vec<u32>,
}

impl Folders {
    pub fn colour(&self, v: u32, dark: bool, none: Color32) -> Color32 {
        match self.of[v as usize] {
            NO_DIR | 0 => none,
            d => {
                let d = &self.dirs[d as usize];
                if dark { d.dark } else { d.light }
            }
        }
    }

    pub fn path(&self, v: u32, is_proj: bool) -> &str {
        match self.of[v as usize] {
            NO_DIR if is_proj => "unknown folder",
            NO_DIR => "library",
            0 => "(top level)",
            d => &self.dirs[d as usize].path,
        }
    }

    /// Declarations in a directory and all below it.
    pub fn total(&self, d: u32) -> usize {
        let dir = &self.dirs[d as usize];
        dir.count + dir.children.iter().map(|&c| self.total(c)).sum::<usize>()
    }

    pub fn build(m: &Model, src: Option<&Sources>) -> Folders {
        let n = m.decls.len();
        let mut dirs = vec![Dir { name: String::new(), path: String::new(), children: Vec::new(), depth: 0, count: 0, light: Color32::GRAY, dark: Color32::GRAY }];
        let mut index: FxHashMap<(u32, String), u32> = FxHashMap::default();
        let mut of = vec![NO_DIR; n];
        if let Some(src) = src {
            for i in 0..n {
                if !m.is_proj[i] {
                    continue;
                }
                let Some(l) = src.find(&m.decls[i].name) else { continue };
                let p = &src.files[l.file as usize];
                let rel = p.strip_prefix(&src.root).unwrap_or(p);
                let mut cur = 0u32;
                if let Some(parent) = rel.parent() {
                    for c in parent.iter() {
                        let name = c.to_string_lossy().to_string();
                        cur = *index.entry((cur, name.clone())).or_insert_with(|| {
                            let id = dirs.len() as u32;
                            let path = if cur == 0 { name.clone() } else { format!("{}/{}", dirs[cur as usize].path, name) };
                            let depth = dirs[cur as usize].depth + 1;
                            dirs.push(Dir { name, path, children: Vec::new(), depth, count: 0, light: Color32::GRAY, dark: Color32::GRAY });
                            dirs[cur as usize].children.push(id);
                            id
                        });
                    }
                }
                of[i] = cur;
            }
        }
        // Auxiliaries the index misses: their owner's folder; then the most
        // common folder among direct users (users come later in export order).
        for i in 0..n {
            let g = m.group[i] as usize;
            if of[i] == NO_DIR && m.is_proj[i] && g != i {
                of[i] = of[g];
            }
        }
        for i in (0..n).rev() {
            if of[i] != NO_DIR || !m.is_proj[i] {
                continue;
            }
            let mut c: FxHashMap<u32, usize> = FxHashMap::default();
            for &u in m.pred.neighbours(i as u32) {
                let d = of[u as usize];
                if d != NO_DIR {
                    *c.entry(d).or_default() += 1;
                }
            }
            if let Some((d, _)) = c.into_iter().max_by_key(|x| (x.1, std::cmp::Reverse(x.0))) {
                of[i] = d;
            }
        }
        for &d in &of {
            if d != NO_DIR {
                dirs[d as usize].count += 1;
            }
        }
        for d in dirs.iter_mut() {
            let mut ch = std::mem::take(&mut d.children);
            ch.sort_unstable();
            d.children = ch;
        }
        let mut f = Folders { dirs, of };
        f.colour_tree();
        f
    }

    fn colour_tree(&mut self) {
        // children by name for a stable layout
        for i in 0..self.dirs.len() {
            let mut ch = self.dirs[i].children.clone();
            ch.sort_by(|&a, &b| self.dirs[a as usize].name.cmp(&self.dirs[b as usize].name));
            self.dirs[i].children = ch;
        }
        self.assign(0, 250.0, 250.0 + 360.0);
    }

    fn assign(&mut self, d: u32, lo: f32, hi: f32) {
        let ch = self.dirs[d as usize].children.clone();
        let k = ch.len();
        if k == 0 {
            return;
        }
        // keep a share of the range as gaps between siblings
        let gap = if d == 0 { 0.30 } else { 0.18 };
        let slice = (hi - lo) / k as f32;
        for (j, &c) in ch.iter().enumerate() {
            let clo = lo + j as f32 * slice + slice * gap / 2.0;
            let chi = clo + slice * (1.0 - gap);
            let hue = (clo + chi) / 2.0;
            let depth = self.dirs[c as usize].depth as f32;
            let alt = if j % 2 == 1 { 1.0 } else { 0.0 };
            let chroma = (0.11 + 0.02 * (depth - 1.0)).min(0.16);
            self.dirs[c as usize].light = oklch(0.62 - 0.04 * (depth - 1.0) - 0.14 * alt, chroma, hue);
            self.dirs[c as usize].dark = oklch(0.72 - 0.03 * (depth - 1.0) - 0.14 * alt, chroma, hue);
            self.assign(c, clo, chi);
        }
    }
}

/// Text colour for a label drawn on `bg`.
pub fn ink_on(bg: Color32) -> Color32 {
    let lin = |c: u8| {
        let c = c as f32 / 255.0;
        if c <= 0.04045 { c / 12.92 } else { ((c + 0.055) / 1.055).powf(2.4) }
    };
    let y = 0.2126 * lin(bg.r()) + 0.7152 * lin(bg.g()) + 0.0722 * lin(bg.b());
    if y > 0.30 { Color32::from_rgb(11, 11, 11) } else { Color32::WHITE }
}

/// OKLCH to sRGB, reducing chroma until the colour is in gamut.
pub fn oklch(l: f32, c: f32, h_deg: f32) -> Color32 {
    let mut c = c;
    loop {
        let h = h_deg.to_radians();
        let (a, b) = (c * h.cos(), c * h.sin());
        let l_ = l + 0.396_337_78 * a + 0.215_803_76 * b;
        let m_ = l - 0.105_561_346 * a - 0.063_854_17 * b;
        let s_ = l - 0.089_484_18 * a - 1.291_485_5 * b;
        let (l3, m3, s3) = (l_ * l_ * l_, m_ * m_ * m_, s_ * s_ * s_);
        let r = 4.076_741_7 * l3 - 3.307_711_6 * m3 + 0.230_969_94 * s3;
        let g = -1.268_438 * l3 + 2.609_757_4 * m3 - 0.341_319_38 * s3;
        let bl = -0.004_196_086_3 * l3 - 0.703_418_6 * m3 + 1.707_614_7 * s3;
        let ok = |x: f32| (-1e-4..=1.0001).contains(&x);
        if (ok(r) && ok(g) && ok(bl)) || c < 0.005 {
            let enc = |x: f32| {
                let x = x.clamp(0.0, 1.0);
                let v = if x <= 0.003_130_8 { 12.92 * x } else { 1.055 * x.powf(1.0 / 2.4) - 0.055 };
                (v * 255.0).round() as u8
            };
            return Color32::from_rgb(enc(r), enc(g), enc(bl));
        }
        c *= 0.9;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn oklch_known_values() {
        // white and a mid grey
        assert_eq!(oklch(1.0, 0.0, 0.0), Color32::from_rgb(255, 255, 255));
        let g = oklch(0.5999, 0.0, 0.0);
        assert!(g.r() == g.g() && g.g() == g.b() && (g.r() as i32 - 128).abs() <= 1, "{:?}", g);
        // sRGB blue #0000ff is oklch(0.452, 0.313, 264.05)
        let b = oklch(0.452, 0.313, 264.05);
        assert!(b.r() <= 3 && b.g() <= 3 && b.b() >= 252, "{:?}", b);
    }

    #[test]
    fn out_of_gamut_chroma_is_reduced() {
        let c = oklch(0.9, 0.4, 140.0);
        assert!(c.r() <= 255 && c.g() > 200);
    }
}
