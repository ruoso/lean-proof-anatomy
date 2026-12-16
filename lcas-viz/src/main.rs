//! lcas-viz: navigate how a Lean development's dependencies split.
//!
//!   lcas-viz OUTDIR [--project PREFIX]... [--root NAME] [--src LEAN_SRC_DIR]
//!
//! OUTDIR is an `lcas scan` output directory (decls.tsv, edges.bin).

mod model;
mod script;
mod source;

use eframe::egui;
use egui::{Align2, Color32, CornerRadius, FontId, Pos2, Rect, Sense, Vec2};
use model::{FanoutWorker, Model};
use source::Sources;
use std::path::PathBuf;
use std::sync::{Arc, OnceLock};

fn hex(s: &str) -> Color32 {
    let v = u32::from_str_radix(s.trim_start_matches('#'), 16).unwrap();
    Color32::from_rgb((v >> 16) as u8, (v >> 8) as u8, v as u8)
}

/// Validated with the dataviz palette checker (ordinal, both modes).
struct Palette {
    exclusive: Color32,
    shared: Color32,
    other: Color32,
    ramp: Vec<Color32>,
}

const RAMP: [&str; 13] = [
    "#cce3fd", "#b6d5f8", "#9dc8f7", "#84b9f3", "#6aabf1", "#519ced", "#338ced", "#257de0", "#2370cd", "#1b64be", "#1757ac", "#0f4a96", "#0e3d7e",
];

impl Palette {
    fn new(dark: bool) -> Palette {
        if dark {
            Palette {
                exclusive: hex("#519ced"),
                shared: hex("#1757ac"),
                other: hex("#3a3a3a"),
                // near zero recedes toward the dark surface
                ramp: RAMP[3..12].iter().rev().map(|s| hex(s)).collect(),
            }
        } else {
            Palette { exclusive: hex("#1b64be"), shared: hex("#84b9f3"), other: hex("#d9d9d9"), ramp: RAMP.iter().map(|s| hex(s)).collect() }
        }
    }
    /// Sequential colour for t in [0, 1].
    fn seq(&self, t: f32) -> Color32 {
        let i = (t.clamp(0.0, 1.0) * (self.ramp.len() - 1) as f32).round() as usize;
        self.ramp[i]
    }
    /// Readable text on a sequential cell.
    fn seq_text(&self, t: f32, dark: bool) -> Color32 {
        let light_cell = if dark { t > 0.55 } else { t < 0.5 };
        if light_cell { Color32::from_rgb(25, 25, 25) } else { Color32::from_rgb(245, 245, 245) }
    }
}

fn short(name: &str) -> &str {
    let n = lcas::report::unprivate(name);
    n.strip_prefix("New.").unwrap_or(n)
}

fn num(x: u64) -> String {
    let s = x.to_string();
    let mut out = String::new();
    for (i, c) in s.chars().enumerate() {
        if i > 0 && (s.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(c);
    }
    out
}

#[derive(PartialEq, Clone, Copy)]
pub(crate) enum View {
    Split,
    Overview,
    Flow,
    Ranking,
}

pub(crate) struct App {
    m: Model,
    w: FanoutWorker,
    src: Option<Sources>,
    view: View,
    cur: u32,
    back: Vec<u32>,
    fwd: Vec<u32>,
    selected: u32,
    proj: bool,
    sort_exclusive: bool,
    search: String,
    search_hits: Vec<u32>,
    rank_filter: String,
    rank_rows: Vec<u32>,
    focus: u32,
    flow_focus: u32,
    theta_pct: f32,
    collapse_pct: f32,
    flow_cols: usize,
    flow_max: usize,
    open_overlap: Option<bool>,
    busy: bool,
    script: Option<script::Runner>,
}

impl App {
    fn go(&mut self, v: u32) {
        let v = self.m.group[v as usize];
        if v != self.cur {
            self.back.push(self.cur);
            self.fwd.clear();
            self.cur = v;
        }
        self.selected = v;
        self.view = View::Split;
    }

    fn name(&self, v: u32) -> &str {
        &self.m.decls[v as usize].name
    }

    fn link(&mut self, ui: &mut egui::Ui, v: u32, text: &str) -> bool {
        let r = ui.link(text).on_hover_text(self.name(v).to_string());
        if r.clicked() {
            self.go(v);
            return true;
        }
        false
    }

    fn run_search(&mut self) {
        let q = self.search.to_lowercase();
        self.search_hits.clear();
        if q.len() >= 2 {
            let mut hits: Vec<(bool, usize, u32)> = Vec::new();
            for (i, d) in self.m.decls.iter().enumerate() {
                if self.m.group[i] == i as u32 && d.name.to_lowercase().contains(&q) {
                    hits.push((!self.m.is_proj[i], d.name.len(), i as u32));
                }
            }
            hits.sort_unstable();
            self.search_hits = hits.into_iter().take(40).map(|h| h.2).collect();
        }
    }

    fn top_bar(&mut self, ui: &mut egui::Ui) {
        ui.horizontal(|ui| {
            if ui.add_enabled(!self.back.is_empty(), egui::Button::new("◀")).on_hover_text("Back").clicked() {
                let p = self.back.pop().unwrap();
                self.fwd.push(self.cur);
                self.cur = p;
                self.selected = p;
            }
            if ui.add_enabled(!self.fwd.is_empty(), egui::Button::new("▶")).on_hover_text("Forward").clicked() {
                let n = self.fwd.pop().unwrap();
                self.back.push(self.cur);
                self.cur = n;
                self.selected = n;
            }
            ui.separator();
            ui.selectable_value(&mut self.view, View::Split, "Split");
            ui.selectable_value(&mut self.view, View::Overview, "Overview");
            ui.selectable_value(&mut self.view, View::Flow, "Flow");
            ui.selectable_value(&mut self.view, View::Ranking, "Ranking");
            ui.separator();
            ui.checkbox(&mut self.proj, "Project only").on_hover_text("Count project declarations only (else all, Mathlib included)");
            ui.separator();
            let r = ui.add(egui::TextEdit::singleline(&mut self.search).hint_text("search declarations").desired_width(280.0));
            if r.changed() {
                self.run_search();
            }
        });
        if !self.search_hits.is_empty() {
            let hits = self.search_hits.clone();
            egui::ScrollArea::vertical().max_height(220.0).id_salt("hits").show(ui, |ui| {
                for v in hits {
                    let tag = if self.m.is_proj[v as usize] { "" } else { "  (library)" };
                    if ui.selectable_label(false, format!("{}{}", self.name(v), tag)).clicked() {
                        self.go(v);
                        self.search.clear();
                        self.search_hits.clear();
                    }
                }
            });
        }
        // Dominator chain of the current node.
        ui.horizontal_wrapped(|ui| {
            let mut chain = vec![self.cur];
            let mut v = self.cur;
            while v != self.m.root && self.m.idom[v as usize] != lcas::dom::NONE {
                v = self.m.idom[v as usize];
                chain.push(v);
            }
            chain.reverse();
            let skip = chain.len().saturating_sub(7);
            if skip > 0 {
                ui.label("…");
            }
            for (i, &c) in chain.iter().enumerate().skip(skip) {
                if i > skip {
                    ui.label("›");
                }
                if c == self.cur {
                    ui.strong(short(self.name(c)));
                } else {
                    let t = short(self.name(c)).to_string();
                    self.link(ui, c, &t);
                }
            }
        })
        .response
        .on_hover_text("Dominator chain: every path from the root to this declaration passes through each of these");
    }

    fn detail(&mut self, ui: &mut egui::Ui) {
        let v = self.selected;
        let d = &self.m.decls[v as usize];
        let (name, kind) = (d.name.clone(), d.kind.clone());
        ui.add(egui::Label::new(egui::RichText::new(&name).monospace().strong()).wrap());
        let mut tags = vec![kind];
        tags.push(if self.m.is_proj[v as usize] { "project".into() } else { "library".into() });
        let aux = self.m.group_size[v as usize].saturating_sub(1);
        if aux > 0 {
            tags.push(format!("+{} generated auxiliaries", aux));
        }
        ui.label(tags.join(" · "));
        ui.horizontal(|ui| {
            if ui.button("Split view").clicked() {
                self.go(v);
            }
            if ui.button("Focus in overview").clicked() {
                self.focus = v;
                self.view = View::Overview;
            }
            if ui.button("Focus in flow").clicked() {
                self.flow_focus = v;
                self.view = View::Flow;
            }
        });
        ui.separator();
        egui::ScrollArea::vertical().id_salt("detail").show(ui, |ui| {
            if let Some(src) = self.src.as_mut() {
                match src.find(&name).map(|l| (src.rel(l), l.file, l.line)) {
                    Some((rel, file, line)) => {
                        ui.label(egui::RichText::new(rel).small());
                        let (doc, head) = src.snippet(&source::Loc { file, line });
                        if !doc.is_empty() {
                            ui.add(egui::Label::new(egui::RichText::new(doc).small()).wrap());
                        }
                        ui.add(egui::Label::new(egui::RichText::new(head).monospace().small()).wrap());
                    }
                    None => {
                        ui.label(egui::RichText::new("source location not found").small().weak());
                    }
                }
                ui.separator();
            }
            let (dd, dp) = (self.m.dominated[v as usize], self.m.dominated_proj[v as usize]);
            ui.label(format!("Dominates {} declarations ({} project)", num(dd), num(dp)))
                .on_hover_text("Declarations reachable from the root only through this one");
            let p = self.m.idom[v as usize];
            if p != lcas::dom::NONE && v != self.m.root {
                ui.horizontal(|ui| {
                    ui.label("Immediate dominator:");
                    let t = short(self.name(p)).to_string();
                    self.link(ui, p, &t);
                });
            }
            if let Some(b) = self.m.balance.get(&v).cloned() {
                ui.label(format!(
                    "Balance {}: project closure {} minus biggest child {}",
                    num(b.total - b.biggest),
                    num(b.total),
                    num(b.biggest)
                ));
            }
            if let Some(same) = self.m.same_stmt.get(&v).cloned() {
                ui.separator();
                ui.label("Same canonical statement as:");
                for s in same {
                    let t = self.name(s).to_string();
                    self.link(ui, s, &t);
                }
            }
            ui.separator();
            let users: Vec<u32> = self.m.pred.neighbours(v).to_vec();
            ui.label(format!("Used directly by {} declarations", users.len()));
            for u in users.into_iter().take(60) {
                let t = short(self.name(u)).to_string();
                self.link(ui, u, &t);
            }
        });
    }

    fn split(&mut self, ui: &mut egui::Ui, pal: &Palette) {
        let v = self.cur;
        let proj = self.proj;
        let Some(f) = self.w.get(v) else {
            self.busy = true;
            ui.horizontal(|ui| {
                ui.spinner();
                ui.label("computing the split…");
            });
            return;
        };
        let (total, own) = if proj { (f.total_proj, f.own_proj) } else { (f.total, f.own) };
        let measure = |c: &lcas::fanout::ChildStat| if proj { (c.closure_proj, c.exclusive_proj) } else { (c.closure, c.exclusive) };
        let mut kids: Vec<(u32, u64, u64)> = f.children.iter().map(|c| (c.node, measure(c).0, measure(c).1)).collect();
        if self.sort_exclusive {
            kids.sort_unstable_by_key(|k| std::cmp::Reverse((k.2, k.1)));
        } else {
            kids.sort_unstable_by_key(|k| std::cmp::Reverse((k.1, k.2)));
        }
        let zero = kids.iter().filter(|k| k.1 == 0).count();
        kids.retain(|k| k.1 > 0);
        let excl_sum: u64 = kids.iter().map(|k| k.2).sum();
        let hist: Vec<(usize, u64)> = f.hist.iter().enumerate().map(|(m, h)| (m, if proj { h.1 } else { h.0 })).filter(|x| x.0 > 0 && x.1 > 0).collect();
        let top = f.top.clone();
        let pair = f.pair.clone();
        let biggest = kids.iter().map(|k| k.1).max().unwrap_or(0);

        ui.heading(short(self.name(v)));
        ui.label(format!(
            "{} declarations below ({}), {} children; {} exclusive to one child, {} shared by several. Balance: {}.",
            num(total),
            if proj { "project" } else { "all" },
            kids.len(),
            num(excl_sum),
            num(total.saturating_sub(excl_sum)),
            num(total.saturating_sub(biggest)),
        ));
        if own > 1 {
            ui.label(egui::RichText::new(format!("Own part: {} declarations (with its generated auxiliaries)", num(own))).small());
        }
        ui.horizontal(|ui| {
            ui.label("Sort by");
            ui.selectable_value(&mut self.sort_exclusive, false, "closure");
            ui.selectable_value(&mut self.sort_exclusive, true, "exclusive");
            ui.separator();
            swatch(ui, pal.exclusive, "exclusive to this child");
            swatch(ui, pal.shared, "shared with siblings");
        });
        if zero > 0 {
            ui.label(egui::RichText::new(format!("{} more children reach no {} declarations", zero, if proj { "project" } else { "" })).small().weak());
        }

        egui::CollapsingHeader::new("Sharing and overlap").default_open(false).open(self.open_overlap.take()).show(ui, |ui| {
            ui.label("Declarations by how many children reach them:");
            ui.horizontal_wrapped(|ui| {
                for (m, w) in &hist {
                    ui.label(format!("{}: {}", m, num(*w)));
                }
            });
            self.heatmap(ui, pal, &top, &pair);
        });
        ui.separator();

        let row_h = 22.0;
        let mut go = None;
        egui::ScrollArea::vertical().id_salt("kids").auto_shrink(false).show_rows(ui, row_h, kids.len(), |ui, range| {
            for i in range {
                let (c, clos, excl) = kids[i];
                let (rect, resp) = ui.allocate_exact_size(Vec2::new(ui.available_width(), row_h), Sense::click());
                let p = ui.painter_at(rect);
                if resp.hovered() {
                    p.rect_filled(rect, CornerRadius::same(3), ui.visuals().widgets.hovered.weak_bg_fill);
                }
                let label_w = (rect.width() * 0.42).min(520.0);
                let text_col = ui.visuals().text_color();
                let name = short(&self.m.decls[c as usize].name);
                p.with_clip_rect(Rect::from_min_size(rect.min, Vec2::new(label_w - 8.0, row_h))).text(
                    Pos2::new(rect.min.x + 4.0, rect.center().y),
                    Align2::LEFT_CENTER,
                    format!("{:>3}  {}", i + 1, name),
                    FontId::proportional(13.0),
                    text_col,
                );
                let num_w = 150.0;
                let bar_x = rect.min.x + label_w;
                let bar_w = (rect.width() - label_w - num_w).max(20.0);
                let scale = bar_w / biggest.max(1) as f32;
                let (y0, y1) = (rect.min.y + 4.0, rect.max.y - 4.0);
                let we = excl as f32 * scale;
                let wc = clos as f32 * scale;
                if we > 0.0 {
                    p.rect_filled(Rect::from_min_max(Pos2::new(bar_x, y0), Pos2::new(bar_x + we.max(1.0), y1)), CornerRadius::same(2), pal.exclusive);
                }
                if wc - we >= 1.0 {
                    // 2px surface gap between the segments
                    let gap = if we > 0.0 { 2.0 } else { 0.0 };
                    p.rect_filled(Rect::from_min_max(Pos2::new(bar_x + we + gap, y0), Pos2::new(bar_x + wc.max(we + gap + 1.0), y1)), CornerRadius::same(2), pal.shared);
                }
                p.text(
                    Pos2::new(rect.max.x - 4.0, rect.center().y),
                    Align2::RIGHT_CENTER,
                    format!("{} / {}", num(excl), num(clos)),
                    FontId::monospace(12.0),
                    text_col,
                );
                let full = self.m.decls[c as usize].name.clone();
                let resp = resp.on_hover_ui(|ui| {
                    ui.strong(full);
                    ui.label(format!("closure {}  ·  exclusive {}  ·  shared {}", num(clos), num(excl), num(clos - excl)));
                    ui.label("click to open its split");
                });
                if resp.clicked() {
                    go = Some(c);
                }
                if resp.secondary_clicked() {
                    self.selected = c;
                }
            }
        });
        if let Some(c) = go {
            self.go(c);
        }
    }

    fn heatmap(&mut self, ui: &mut egui::Ui, pal: &Palette, top: &[u32], pair: &[(u64, u64)]) {
        let t = top.len();
        if t < 2 {
            return;
        }
        let proj = self.proj;
        let f = self.w.cache.get(&self.cur).unwrap();
        let clos: Vec<u64> = top
            .iter()
            .map(|&n| f.children.iter().find(|c| c.node == n).map(|c| if proj { c.closure_proj } else { c.closure }).unwrap_or(0))
            .collect();
        ui.label("Overlap between the largest children (share of the smaller closure):");
        let cell = 22.0;
        let dark = ui.visuals().dark_mode;
        ui.horizontal(|ui| {
            let (rect, _) = ui.allocate_exact_size(Vec2::splat(cell * (t as f32 + 1.0)), Sense::hover());
            let p = ui.painter_at(rect);
            let text_col = ui.visuals().text_color();
            for i in 0..t {
                p.text(rect.min + Vec2::new(cell * (i as f32 + 1.5), cell * 0.5), Align2::CENTER_CENTER, i + 1, FontId::monospace(11.0), text_col);
                p.text(rect.min + Vec2::new(cell * 0.5, cell * (i as f32 + 1.5)), Align2::CENTER_CENTER, i + 1, FontId::monospace(11.0), text_col);
            }
            let hover = ui.ctx().pointer_hover_pos();
            for a in 0..t {
                for b in 0..t {
                    if a == b {
                        continue;
                    }
                    let (lo, hi) = (a.min(b), a.max(b));
                    let ov = if proj { pair[lo * t + hi].1 } else { pair[lo * t + hi].0 };
                    let den = clos[a].min(clos[b]).max(1);
                    let frac = ov as f32 / den as f32;
                    let r = Rect::from_min_size(rect.min + Vec2::new(cell * (b as f32 + 1.0), cell * (a as f32 + 1.0)), Vec2::splat(cell - 2.0));
                    p.rect_filled(r, CornerRadius::same(2), pal.seq(frac));
                    if frac >= 0.995 {
                        p.text(r.center(), Align2::CENTER_CENTER, "•", FontId::monospace(10.0), pal.seq_text(frac, dark));
                    }
                    if hover.is_some_and(|h| r.contains(h)) {
                        let (na, nb) = (self.m.decls[top[a] as usize].name.clone(), self.m.decls[top[b] as usize].name.clone());
                        egui::Tooltip::always_open(ui.ctx().clone(), ui.layer_id(), egui::Id::unique("heat_tip"), egui::PopupAnchor::Pointer).show(|ui| {
                            ui.label(format!("{}  ∩  {}", short(&na), short(&nb)));
                            ui.label(format!("{} shared · {:.0}% of the smaller", num(ov), frac * 100.0));
                        });
                    }
                }
            }
            ui.vertical(|ui| {
                for (i, &n) in top.iter().enumerate() {
                    let tx = format!("{}  {}", i + 1, short(&self.m.decls[n as usize].name));
                    self.link(ui, n, &tx);
                }
            });
        });
    }

    fn overview(&mut self, ui: &mut egui::Ui, pal: &Palette) {
        let proj = self.proj;
        // breadcrumb for the focus
        ui.horizontal_wrapped(|ui| {
            let mut chain = vec![self.focus];
            let mut v = self.focus;
            while v != self.m.root && self.m.idom[v as usize] != lcas::dom::NONE {
                v = self.m.idom[v as usize];
                chain.push(v);
            }
            chain.reverse();
            let skip = chain.len().saturating_sub(6);
            if skip > 0 {
                ui.label("…");
            }
            for &c in chain.iter().skip(skip) {
                if ui.link(short(self.name(c))).clicked() {
                    self.focus = c;
                }
                ui.label("›");
            }
        });
        ui.label(
            egui::RichText::new(
                "Dominator tree: each block holds what is reachable from the root only through it. Width: declarations dominated. \
                 Colour: balance (darker = more evenly split). Click to focus, right-click to select, double-click for its split.",
            )
            .small(),
        );
        let avail = ui.available_rect_before_wrap();
        let (rect, _) = ui.allocate_exact_size(avail.size(), Sense::hover());
        let levels = 8usize;
        let row_h = (rect.height() / levels as f32).clamp(22.0, 60.0);
        let weight = |m: &Model, v: u32| if proj { m.dominated_proj[v as usize] } else { m.dominated[v as usize] };
        let mut stack = vec![(self.focus, rect.min.x, rect.max.x, 0usize)];
        let p = ui.painter_at(rect);
        let dark = ui.visuals().dark_mode;
        let hover = ui.ctx().pointer_hover_pos();
        let mut action: Option<(u32, u8)> = None;
        let mut tip: Option<u32> = None;
        while let Some((v, x0, x1, depth)) = stack.pop() {
            let y = rect.min.y + depth as f32 * row_h;
            let r = Rect::from_min_max(Pos2::new(x0, y), Pos2::new(x1 - 1.0, y + row_h - 2.0));
            let (fill, t) = match self.m.balance.get(&v) {
                Some(b) if b.total > 0 => {
                    let t = (b.total - b.biggest) as f32 / b.total as f32;
                    (pal.seq(0.15 + 0.85 * t), 0.15 + 0.85 * t)
                }
                _ if self.m.is_proj[v as usize] => (pal.seq(0.0), 0.0),
                _ => (pal.other, 0.0),
            };
            p.rect_filled(r, CornerRadius::same(2), fill);
            if r.width() > 50.0 {
                let txt = short(self.name(v));
                p.with_clip_rect(r.shrink(3.0)).text(
                    Pos2::new(r.min.x + 4.0, r.center().y),
                    Align2::LEFT_CENTER,
                    format!("{}  {}", txt, num(weight(&self.m, v))),
                    FontId::proportional(12.0),
                    pal.seq_text(t, dark),
                );
            }
            if hover.is_some_and(|h| r.contains(h)) {
                tip = Some(v);
                let i = ui.input(|i| {
                    if i.pointer.button_double_clicked(egui::PointerButton::Primary) {
                        2
                    } else if i.pointer.button_clicked(egui::PointerButton::Primary) {
                        1
                    } else if i.pointer.button_clicked(egui::PointerButton::Secondary) {
                        3
                    } else {
                        0
                    }
                });
                if i > 0 {
                    action = Some((v, i));
                }
            }
            if depth + 1 >= levels {
                continue;
            }
            let total = weight(&self.m, v).max(1) as f32;
            let mut x = x0;
            let w = x1 - x0;
            // own part (not covered by children) stays as empty space at the end
            for &c in &self.m.dom_children[v as usize] {
                let cw = w * weight(&self.m, c) as f32 / total;
                if cw < 1.5 {
                    break; // sorted by weight
                }
                stack.push((c, x, x + cw, depth + 1));
                x += cw;
            }
        }
        if let Some(v) = tip {
            let (name, dd, dp) = (self.name(v).to_string(), self.m.dominated[v as usize], self.m.dominated_proj[v as usize]);
            let bal = self.m.balance.get(&v).map(|b| (b.total - b.biggest, b.total));
            egui::Tooltip::always_open(ui.ctx().clone(), ui.layer_id(), egui::Id::unique("ov_tip"), egui::PopupAnchor::Pointer).show(|ui| {
                ui.strong(name);
                ui.label(format!("dominates {} declarations ({} project)", num(dd), num(dp)));
                if let Some((b, t)) = bal {
                    ui.label(format!("balance {} of project closure {}", num(b), num(t)));
                }
            });
        }
        match action {
            Some((v, 1)) => self.focus = v,
            Some((v, 2)) => self.go(v),
            Some((v, 3)) => self.selected = v,
            _ => {}
        }
    }

    fn flow(&mut self, ui: &mut egui::Ui, pal: &Palette) {
        use lcas::fanout::PartKind;
        let proj = self.proj;
        ui.horizontal(|ui| {
            ui.label("Own band from");
            ui.add(egui::Slider::new(&mut self.theta_pct, 0.5..=30.0).suffix("% of parent").logarithmic(true));
            ui.separator();
            ui.label("Collapse steps whose one child carries");
            ui.add(egui::Slider::new(&mut self.collapse_pct, 50.0..=100.0).suffix("%"));
            ui.separator();
            ui.label("Columns");
            ui.add(egui::Slider::new(&mut self.flow_cols, 2..=12));
            ui.separator();
            ui.label("Max nodes");
            ui.add(egui::Slider::new(&mut self.flow_max, 10..=400).logarithmic(true));
            ui.separator();
            if self.flow_focus != self.m.root && ui.button("⏶ to root").clicked() {
                self.flow_focus = self.m.root;
            }
        });
        ui.label(
            egui::RichText::new(
                "A fresh traversal from the focus. Shown: dependencies whose project closure is at least the threshold share of their parent's, largest \
                 first. A declaration used by several shown nodes appears once, after its deepest user, with a band from each (bands may skip columns); \
                 each user carries an equal share of it. A node's height is its own hidden dependencies plus those shares. Steps with one dominant child \
                 collapse (first › … › last). Click: refocus · double-click: split view · right-click: details.",
            )
            .small(),
        );
        let key = (self.flow_focus, (self.theta_pct * 10.0).round() as u32, (self.collapse_pct * 10.0).round() as u32, self.flow_cols, proj, self.flow_max);
        let ready = self.w.part(key).is_some();
        if !ready {
            self.busy = true;
            ui.horizontal(|ui| {
                ui.spinner();
                ui.label("computing the flow…");
            });
        }
        let Some(fl) = (if ready { self.w.part(key) } else { self.w.any_part(self.flow_focus) }).cloned() else { return };
        let val = |v: (f64, f64)| if proj { v.1 } else { v.0 };
        let nn = fl.nodes.len();
        let cols = fl.nodes.iter().map(|n| n.col + 1).max().unwrap_or(1);
        let avail = ui.available_rect_before_wrap();
        let (rect, _) = ui.allocate_exact_size(avail.size(), Sense::hover());
        let p = ui.painter_at(rect);
        let dark = ui.visuals().dark_mode;
        let text_col = ui.visuals().text_color();
        let node_w = 14.0;
        let label_w = 230.0;
        let col_w = ((rect.width() - node_w - label_w) / (cols.max(2) - 1) as f32).max(60.0);
        let gap = 6.0;
        // Order: DFS over each node's first incoming band (its tree parent).
        let mut out_edges: Vec<Vec<usize>> = vec![Vec::new(); nn];
        let mut has_parent = vec![false; nn];
        for (bi, b) in fl.bands.iter().enumerate() {
            out_edges[b.0].push(bi);
        }
        let mut dfs = Vec::new();
        let mut stack = vec![0usize];
        let mut seen = vec![false; nn];
        while let Some(i) = stack.pop() {
            if seen[i] {
                continue;
            }
            seen[i] = true;
            dfs.push(i);
            for &bi in out_edges[i].iter().rev() {
                let t = fl.bands[bi].1;
                if !has_parent[t] {
                    has_parent[t] = true;
                    stack.push(t);
                }
            }
        }
        let mut col_sum = vec![0f64; cols];
        let mut per_col = vec![0usize; cols];
        for n in &fl.nodes {
            col_sum[n.col] += val(n.value);
            per_col[n.col] += 1;
        }
        let max_sum = col_sum.iter().cloned().fold(1.0, f64::max) as f32;
        let max_nodes = *per_col.iter().max().unwrap_or(&1) as f32;
        let k = ((rect.height() - 20.0 - gap * (max_nodes - 1.0)).max(50.0) / max_sum).max(1e-6);
        let mut y = vec![0f32; nn];
        let mut next = vec![rect.min.y + 10.0; cols];
        for &i in &dfs {
            let c = fl.nodes[i].col;
            y[i] = next[c];
            next[c] += val(fl.nodes[i].value) as f32 * k + gap;
        }
        let x_of = |col: usize| rect.min.x + col as f32 * col_w;
        let colour = |n: &lcas::fanout::PartNode| -> (Color32, f32) {
            let PartKind::Branch(ch) = &n.kind;
            match self.m.balance.get(ch.last().unwrap()) {
                Some(b) if b.total > 0 => {
                    let t = 0.15 + 0.85 * (b.total - b.biggest) as f32 / b.total as f32;
                    (pal.seq(t), t)
                }
                _ => (pal.seq(0.15), 0.15),
            }
        };
        // bands, in DFS order of their sources so offsets stack without crossing
        let mut out_off = vec![0f32; nn];
        let mut in_off = vec![0f32; nn];
        for &i in &dfs {
            for &bi in &out_edges[i] {
                let b = fl.bands[bi];
                let t = b.1;
                let h = (if proj { b.3 } else { b.2 }) as f32 * k;
                if h <= 0.0 {
                    continue;
                }
                let sy = y[i] + out_off[i];
                let ty = y[t] + in_off[t];
                out_off[i] += h;
                in_off[t] += h;
                let (x0, x1) = (x_of(fl.nodes[i].col) + node_w, x_of(fl.nodes[t].col));
                let (c, _) = colour(&fl.nodes[i]);
                let band = c.gamma_multiply(if dark { 0.45 } else { 0.35 });
                let mut mesh = egui::Mesh::default();
                let steps = 24;
                for s in 0..=steps {
                    let u = s as f32 / steps as f32;
                    let e = u * u * (3.0 - 2.0 * u);
                    let x = x0 + (x1 - x0) * u;
                    let top = sy + (ty - sy) * e;
                    mesh.colored_vertex(Pos2::new(x, top), band);
                    mesh.colored_vertex(Pos2::new(x, top + h.max(0.5)), band);
                    if s > 0 {
                        let q = (2 * s) as u32;
                        mesh.add_triangle(q - 2, q - 1, q);
                        mesh.add_triangle(q - 1, q, q + 1);
                    }
                }
                p.add(egui::Shape::mesh(mesh));
            }
        }
        let hover = ui.ctx().pointer_hover_pos();
        let mut hover_node: Option<usize> = None;
        for &i in &dfs {
            let n = &fl.nodes[i];
            let h = (val(n.value) as f32 * k).max(1.0);
            let r = Rect::from_min_size(Pos2::new(x_of(n.col), y[i]), Vec2::new(node_w, h));
            let (c, _) = colour(n);
            p.rect_filled(r, CornerRadius::same(2), c);
            if hover.is_some_and(|hp| r.expand(3.0).contains(hp)) {
                hover_node = Some(i);
            }
            if h >= 11.0 || n.col + 1 == cols {
                let v = num(val(n.value).round() as u64);
                let PartKind::Branch(ch) = &n.kind;
                let users = if n.users > 1 { format!("  · {} users", n.users) } else { String::new() };
                let label = match ch.len() {
                    1 => format!("{}  {}{}", short(self.name(ch[0])), v, users),
                    2 => format!("{} › {}  {}{}", short(self.name(ch[0])), short(self.name(ch[1])), v, users),
                    _ => format!("{} › … ({}) › {}  {}{}", short(self.name(ch[0])), ch.len() - 2, short(self.name(*ch.last().unwrap())), v, users),
                };
                let lx = r.max.x + 4.0;
                let room = if n.col + 1 == cols { label_w + col_w } else { col_w - node_w - 8.0 };
                p.with_clip_rect(Rect::from_min_size(Pos2::new(lx, r.min.y - 8.0), Vec2::new(room, h + 16.0)).intersect(rect)).text(
                    Pos2::new(lx, r.min.y + h.min(16.0) / 2.0),
                    Align2::LEFT_CENTER,
                    label,
                    FontId::proportional(12.0),
                    text_col,
                );
            }
        }
        if let Some(i) = hover_node {
            let n = fl.nodes[i].clone();
            let names = |xs: &[u32]| xs.iter().map(|&x| self.name(x).to_string()).collect::<Vec<_>>();
            let PartKind::Branch(ch) = &n.kind;
            let all = names(ch);
            let mut lines = if all.len() > 15 {
                let mut l: Vec<String> = all[..12].to_vec();
                l.push(format!("… {} more steps", all.len() - 14));
                l.extend(all[all.len() - 2..].iter().cloned());
                l
            } else {
                all
            };
            if n.users > 1 {
                lines.push(format!("used by {} shown nodes, each carrying an equal share", n.users));
            }
            let target = ch.last().copied();
            egui::Tooltip::always_open(ui.ctx().clone(), ui.layer_id(), egui::Id::unique("flow_tip"), egui::PopupAnchor::Pointer).show(|ui| {
                for l in &lines {
                    ui.label(l);
                }
                ui.label(format!("{} declarations ({})", num(val(n.value).round() as u64), if proj { "project" } else { "all" }));
            });
            let (clicked, dbl, right) = ui.input(|inp| {
                (
                    inp.pointer.button_clicked(egui::PointerButton::Primary),
                    inp.pointer.button_double_clicked(egui::PointerButton::Primary),
                    inp.pointer.button_clicked(egui::PointerButton::Secondary),
                )
            });
            if let Some(last) = target {
                if dbl {
                    self.go(last);
                } else if clicked {
                    self.flow_focus = last;
                } else if right {
                    self.selected = last;
                }
            }
        }
    }

    fn ranking(&mut self, ui: &mut egui::Ui) {
        ui.horizontal(|ui| {
            ui.label("Filter:");
            if ui.text_edit_singleline(&mut self.rank_filter).changed() || self.rank_rows.is_empty() {
                let q = self.rank_filter.to_lowercase();
                self.rank_rows = self.m.ranking.iter().copied().filter(|&v| q.is_empty() || self.m.decls[v as usize].name.to_lowercase().contains(&q)).collect();
            }
            ui.label(format!("{} of {} project declarations", self.rank_rows.len(), self.m.ranking.len()));
        });
        ui.label(egui::RichText::new("Balance = project closure minus the largest child's: how much a declaration needs beyond its biggest part. Exact, over every hand-written project declaration.").small());
        let rows = self.rank_rows.clone();
        let mut go = None;
        egui_extras::TableBuilder::new(ui)
            .striped(true)
            .sense(Sense::click())
            .column(egui_extras::Column::exact(70.0))
            .column(egui_extras::Column::exact(70.0))
            .column(egui_extras::Column::exact(70.0))
            .column(egui_extras::Column::exact(50.0))
            .column(egui_extras::Column::remainder().at_least(200.0).clip(true))
            .header(20.0, |mut h| {
                for t in ["balance", "closure", "biggest", "kids", "declaration  ←  biggest child"] {
                    h.col(|ui| {
                        ui.strong(t);
                    });
                }
            })
            .body(|body| {
                body.rows(20.0, rows.len(), |mut row| {
                    let v = rows[row.index()];
                    let b = &self.m.balance[&v];
                    for x in [b.total - b.biggest, b.total, b.biggest, b.children as u64] {
                        row.col(|ui| {
                            ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                                ui.monospace(num(x));
                            });
                        });
                    }
                    row.col(|ui| {
                        let big = if b.biggest_group == u32::MAX { "-".to_string() } else { short(&self.m.decls[b.biggest_group as usize].name).to_string() };
                        ui.label(format!("{}  ←  {}", short(&self.m.decls[v as usize].name), big));
                    });
                    if row.response().clicked() {
                        go = Some(v);
                    }
                });
            });
        if let Some(v) = go {
            self.go(v);
        }
    }
}

fn swatch(ui: &mut egui::Ui, c: Color32, label: &str) {
    let (r, _) = ui.allocate_exact_size(Vec2::new(14.0, 10.0), Sense::hover());
    ui.painter().rect_filled(r, CornerRadius::same(2), c);
    ui.label(label);
}

impl eframe::App for App {
    fn raw_input_hook(&mut self, _ctx: &egui::Context, raw: &mut egui::RawInput) {
        if let Some(r) = self.script.as_mut() {
            raw.events.extend(r.take_events());
        }
    }

    fn ui(&mut self, ui: &mut egui::Ui, _frame: &mut eframe::Frame) {
        if self.script.is_some() {
            let busy = std::mem::take(&mut self.busy);
            let ctx = ui.ctx().clone();
            let mut r = self.script.take().unwrap();
            r.step(self, &ctx, busy);
            self.script = Some(r);
        }
        let pal = Palette::new(ui.visuals().dark_mode);
        egui::Panel::top("top").show(ui, |ui| self.top_bar(ui));
        egui::Panel::right("detail").resizable(true).default_size(420.0).show(ui, |ui| self.detail(ui));
        egui::CentralPanel::default().show(ui, |ui| match self.view {
            View::Split => self.split(ui, &pal),
            View::Overview => self.overview(ui, &pal),
            View::Flow => self.flow(ui, &pal),
            View::Ranking => self.ranking(ui),
        });
    }
}

fn usage() -> ! {
    eprintln!("usage: lcas-viz OUTDIR [--project PREFIX]... [--root NAME] [--src LEAN_SRC_DIR] [--dump-flow]");
    eprintln!("                [--shots DIR (--script 'CMD; CMD...' | --script-file FILE)]");
    eprintln!("{}", script::HELP);
    std::process::exit(2)
}

fn main() -> eframe::Result {
    let mut args = std::env::args().skip(1);
    let dir = PathBuf::from(args.next().unwrap_or_else(|| usage()));
    let (mut prefixes, mut root, mut src) = (Vec::new(), "riemannHypothesis".to_string(), None);
    let mut dump = false;
    let (mut shots_dir, mut script_src): (Option<PathBuf>, Option<String>) = (None, None);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--project" => prefixes.push(args.next().unwrap_or_else(|| usage())),
            "--root" => root = args.next().unwrap_or_else(|| usage()),
            "--src" => src = Some(PathBuf::from(args.next().unwrap_or_else(|| usage()))),
            "--dump-flow" => dump = true,
            "--shots" => shots_dir = Some(PathBuf::from(args.next().unwrap_or_else(|| usage()))),
            "--script" => script_src = Some(args.next().unwrap_or_else(|| usage())),
            "--script-file" => script_src = Some(std::fs::read_to_string(args.next().unwrap_or_else(|| usage())).expect("script file")),
            _ => usage(),
        }
    }
    let ctx_cell: Arc<OnceLock<egui::Context>> = Arc::new(OnceLock::new());
    let cell = ctx_cell.clone();
    let (m, w) = model::load_model(&dir, &prefixes, &root, move || {
        if let Some(c) = cell.get() {
            c.request_repaint();
        }
    });
    if dump {
        let mut w = w;
        let key = (m.root, 50, 750, 6, true, 80);
        let t = std::time::Instant::now();
        let part = loop {
            if let Some(p) = w.part(key) {
                break p.clone();
            }
            std::thread::sleep(std::time::Duration::from_millis(20));
        };
        eprintln!("partition: {:.2}s, {} nodes, {} bands", t.elapsed().as_secs_f64(), part.nodes.len(), part.bands.len());
        for (i, n) in part.nodes.iter().enumerate() {
            let lcas::fanout::PartKind::Branch(ch) = &n.kind;
            let what = {
                let a = short(&m.decls[ch[0] as usize].name);
                let b = short(&m.decls[*ch.last().unwrap() as usize].name);
                if ch.len() == 1 { a.to_string() } else { format!("{} › …({}) › {}", a, ch.len() - 2, b) }
            };
            let inn: f64 = part.bands.iter().filter(|b| b.1 == i).map(|b| b.3).sum();
            let out: f64 = part.bands.iter().filter(|b| b.0 == i).map(|b| b.3).sum();
            println!("{:>3} c{} {:>9.1} in {:>9.1} out {:>9.1} u{}  {}", i, n.col, n.value.1, inn, out, n.users, what);
        }
        return Ok(());
    }
    let sources = src.map(|p| {
        let s = Sources::scan(&p);
        eprintln!("source index: {} declarations in {} files", s.by_name.len(), s.files.len());
        s
    });
    let root_id = m.root;
    let shots = match (shots_dir, script_src) {
        (Some(d), Some(sc)) => {
            std::fs::create_dir_all(&d).expect("shots dir");
            Some((d, sc))
        }
        (None, None) => None,
        _ => {
            eprintln!("--shots and --script go together");
            usage()
        }
    };
    let app = App {
        m,
        w,
        src: sources,
        view: View::Split,
        cur: root_id,
        back: Vec::new(),
        fwd: Vec::new(),
        selected: root_id,
        proj: true,
        sort_exclusive: false,
        search: String::new(),
        search_hits: Vec::new(),
        rank_filter: String::new(),
        rank_rows: Vec::new(),
        focus: root_id,
        flow_focus: root_id,
        theta_pct: 5.0,
        collapse_pct: 75.0,
        flow_cols: 6,
        flow_max: 80,
        open_overlap: None,
        busy: false,
        script: shots.map(|(dir, cmds)| script::Runner::new(dir, cmds)),
    };
    let opts = eframe::NativeOptions { viewport: egui::ViewportBuilder::default().with_inner_size([1500.0, 950.0]).with_title("lcas-viz"), ..Default::default() };
    eframe::run_native(
        "lcas-viz",
        opts,
        Box::new(move |cc| {
            let _ = ctx_cell.set(cc.egui_ctx.clone());
            Ok(Box::new(app))
        }),
    )
}
