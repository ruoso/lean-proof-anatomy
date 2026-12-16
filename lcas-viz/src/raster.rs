//! A small CPU rasteriser for egui's tessellated output, so the viewer can
//! render screenshots without a window, display or GPU.
//!
//! egui meshes carry premultiplied vertex colours and normalised texture
//! coordinates; anti-aliasing is already in the meshes (feathered edges), so
//! plain coverage with a top-left fill rule is enough. Blending is
//! premultiplied "over" in gamma space, as egui's own painters do.

use eframe::egui::{self, Color32, TextureId};
use std::collections::HashMap;

pub struct Tex {
    w: usize,
    h: usize,
    px: Vec<Color32>,
    linear: bool,
}

#[derive(Default)]
pub struct Textures(HashMap<TextureId, Tex>);

impl Textures {
    pub fn set(&mut self, delta: &egui::TexturesDelta) {
        for (id, deltas) in &delta.set {
            for d in deltas {
                let egui::ImageData::Color(img) = &d.image;
                let [w, h] = img.resolution();
                let linear = d.options.magnification == egui::TextureFilter::Linear;
                match d.pos {
                    None => {
                        self.0.insert(*id, Tex { w, h, px: img.pixels().to_vec(), linear });
                    }
                    Some([x0, y0]) => {
                        let t = self.0.get_mut(id).expect("partial update of an unknown texture");
                        for y in 0..h {
                            let row = &img.pixels()[y * w..(y + 1) * w];
                            t.px[(y0 + y) * t.w + x0..(y0 + y) * t.w + x0 + w].copy_from_slice(row);
                        }
                    }
                }
            }
        }
    }

    pub fn free(&mut self, delta: &egui::TexturesDelta) {
        for id in &delta.free {
            self.0.remove(id);
        }
    }
}

/// Premultiplied RGBA in 0..1.
type Px = [f32; 4];

fn texel(c: Color32) -> Px {
    [c.r() as f32 / 255.0, c.g() as f32 / 255.0, c.b() as f32 / 255.0, c.a() as f32 / 255.0]
}

impl Tex {
    fn sample(&self, u: f32, v: f32) -> Px {
        let at = |x: isize, y: isize| {
            let x = x.clamp(0, self.w as isize - 1) as usize;
            let y = y.clamp(0, self.h as isize - 1) as usize;
            texel(self.px[y * self.w + x])
        };
        let (fx, fy) = (u * self.w as f32 - 0.5, v * self.h as f32 - 0.5);
        if !self.linear {
            return at(fx.round() as isize, fy.round() as isize);
        }
        let (x0, y0) = (fx.floor(), fy.floor());
        let (tx, ty) = (fx - x0, fy - y0);
        let (x0, y0) = (x0 as isize, y0 as isize);
        let (a, b, c, d) = (at(x0, y0), at(x0 + 1, y0), at(x0, y0 + 1), at(x0 + 1, y0 + 1));
        let mut o = [0f32; 4];
        for k in 0..4 {
            let top = a[k] + (b[k] - a[k]) * tx;
            let bot = c[k] + (d[k] - c[k]) * tx;
            o[k] = top + (bot - top) * ty;
        }
        o
    }
}

/// Renders the primitives over `clear` into a `w`x`h` image (row-major,
/// opaque RGBA bytes). Coordinates are in points times `ppp`.
pub fn render(prims: &[egui::ClippedPrimitive], tex: &Textures, w: usize, h: usize, ppp: f32, clear: Color32) -> Vec<u8> {
    let mut buf: Vec<Px> = vec![texel(clear); w * h];
    for cp in prims {
        let egui::epaint::Primitive::Mesh(mesh) = &cp.primitive else { continue };
        let Some(t) = tex.0.get(&mesh.texture_id) else { continue };
        let clip = cp.clip_rect;
        let (cx0, cy0) = ((clip.min.x * ppp).max(0.0), (clip.min.y * ppp).max(0.0));
        let (cx1, cy1) = ((clip.max.x * ppp).min(w as f32), (clip.max.y * ppp).min(h as f32));
        if cx0 >= cx1 || cy0 >= cy1 {
            continue;
        }
        for tri in mesh.indices.chunks_exact(3) {
            let v = [&mesh.vertices[tri[0] as usize], &mesh.vertices[tri[1] as usize], &mesh.vertices[tri[2] as usize]];
            let p: Vec<(f32, f32)> = v.iter().map(|v| (v.pos.x * ppp, v.pos.y * ppp)).collect();
            let edge = |a: (f32, f32), b: (f32, f32), c: (f32, f32)| (b.0 - a.0) * (c.1 - a.1) - (b.1 - a.1) * (c.0 - a.0);
            let area = edge(p[0], p[1], p[2]);
            if area.abs() < 1e-9 {
                continue;
            }
            // orient counter-clockwise (in y-down pixels: positive area)
            let (i0, i1, i2) = if area > 0.0 { (0, 1, 2) } else { (0, 2, 1) };
            let (a, b, c) = (p[i0], p[i1], p[i2]);
            let (va, vb, vc) = (v[i0], v[i1], v[i2]);
            let area = area.abs();
            // top-left rule: shared edges are drawn once
            let top_left = |s: (f32, f32), e: (f32, f32)| {
                let (dx, dy) = (e.0 - s.0, e.1 - s.1);
                (dy == 0.0 && dx < 0.0) || dy > 0.0
            };
            let (tl0, tl1, tl2) = (top_left(b, c), top_left(c, a), top_left(a, b));
            let minx = a.0.min(b.0).min(c.0).max(cx0).floor() as isize;
            let maxx = a.0.max(b.0).max(c.0).min(cx1).ceil() as isize;
            let miny = a.1.min(b.1).min(c.1).max(cy0).floor() as isize;
            let maxy = a.1.max(b.1).max(c.1).min(cy1).ceil() as isize;
            let (ca, cb, cc) = (texel(va.color), texel(vb.color), texel(vc.color));
            for y in miny.max(0)..maxy.min(h as isize) {
                let py = y as f32 + 0.5;
                if py < cy0 || py >= cy1 {
                    continue;
                }
                for x in minx.max(0)..maxx.min(w as isize) {
                    let px = x as f32 + 0.5;
                    if px < cx0 || px >= cx1 {
                        continue;
                    }
                    let q = (px, py);
                    let (w0, w1, w2) = (edge(b, c, q), edge(c, a, q), edge(a, b, q));
                    let inside = |wv: f32, tl: bool| wv > 0.0 || (wv == 0.0 && tl);
                    if !(inside(w0, tl0) && inside(w1, tl1) && inside(w2, tl2)) {
                        continue;
                    }
                    let (l0, l1, l2) = (w0 / area, w1 / area, w2 / area);
                    let u = l0 * va.uv.x + l1 * vb.uv.x + l2 * vc.uv.x;
                    let vv = l0 * va.uv.y + l1 * vb.uv.y + l2 * vc.uv.y;
                    let s = t.sample(u, vv);
                    let mut src = [0f32; 4];
                    for k in 0..4 {
                        src[k] = (l0 * ca[k] + l1 * cb[k] + l2 * cc[k]) * s[k];
                    }
                    let d = &mut buf[y as usize * w + x as usize];
                    let inv = 1.0 - src[3];
                    for k in 0..4 {
                        d[k] = src[k] + d[k] * inv;
                    }
                }
            }
        }
    }
    let mut out = Vec::with_capacity(w * h * 4);
    for p in buf {
        let a = p[3].clamp(1e-6, 1.0);
        for k in 0..3 {
            out.push(((p[k] / a).clamp(0.0, 1.0) * 255.0).round() as u8);
        }
        out.push((p[3].clamp(0.0, 1.0) * 255.0).round() as u8);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use egui::{Pos2, Rect};

    fn quad(rect: Rect, color: Color32) -> egui::ClippedPrimitive {
        let mut m = egui::Mesh::default();
        m.add_colored_rect(rect, color);
        egui::ClippedPrimitive { clip_rect: Rect::EVERYTHING, primitive: egui::epaint::Primitive::Mesh(m) }
    }

    fn white_tex() -> Textures {
        let mut t = Textures::default();
        t.0.insert(TextureId::default(), Tex { w: 1, h: 1, px: vec![Color32::WHITE], linear: false });
        t
    }

    #[test]
    fn opaque_rect_fills_exactly_its_pixels() {
        let img = render(&[quad(Rect::from_min_max(Pos2::new(2.0, 1.0), Pos2::new(5.0, 3.0)), Color32::RED)], &white_tex(), 8, 4, 1.0, Color32::BLACK);
        let at = |x: usize, y: usize| &img[(y * 8 + x) * 4..(y * 8 + x) * 4 + 4];
        let reds = (0..8).flat_map(|x| (0..4).map(move |y| (x, y))).filter(|&(x, y)| at(x, y)[0] == 255).count();
        assert_eq!(reds, 3 * 2);
        assert_eq!(at(2, 1), &[255, 0, 0, 255]);
        assert_eq!(at(5, 1), &[0, 0, 0, 255]);
    }

    /// The two triangles of a translucent rect share a diagonal; the
    /// top-left rule must not blend it twice.
    #[test]
    fn translucent_rect_has_no_seam() {
        let half = Color32::from_rgba_premultiplied(0, 0, 128, 128);
        let img = render(&[quad(Rect::from_min_max(Pos2::ZERO, Pos2::new(16.0, 16.0)), half)], &white_tex(), 16, 16, 1.0, Color32::WHITE);
        let first = &img[0..4].to_vec();
        for px in img.chunks_exact(4) {
            assert_eq!(px, &first[..]);
        }
    }
}
