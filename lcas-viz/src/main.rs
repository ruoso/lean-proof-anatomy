//! lcas-viz: navigate how a Lean development's dependencies split.
//!
//!   lcas-viz OUTDIR [--project PREFIX]... [--library NAMES_FILE] [--root NAME] [--src LEAN_SRC_DIR]
//!
//! OUTDIR is an `lcas scan` output directory (decls.tsv, edges.bin).

mod folders;
mod headless;
mod raster;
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
    dark: bool,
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
                dark: true,
                exclusive: hex("#519ced"),
                shared: hex("#1757ac"),
                other: hex("#3a3a3a"),
                // near zero recedes toward the dark surface
                ramp: RAMP[3..12].iter().rev().map(|s| hex(s)).collect(),
            }
        } else {
            Palette {
                dark: false,
                exclusive: hex("#1b64be"), shared: hex("#84b9f3"), other: hex("#d9d9d9"), ramp: RAMP.iter().map(|s| hex(s)).collect() }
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

/// `text` shortened in the middle (with "…") to fit `max_w` in `font`.
fn fit(p: &egui::Painter, text: &str, font: &FontId, max_w: f32) -> String {
    let w = |s: &str| p.layout_no_wrap(s.to_string(), font.clone(), Color32::WHITE).size().x;
    if w(text) <= max_w {
        return text.to_string();
    }
    let ch: Vec<char> = text.chars().collect();
    let (mut lo, mut hi) = (0usize, ch.len());
    let make = |k: usize| {
        let head = k * 2 / 5;
        let tail = k - head;
        format!("{}…{}", ch[..head].iter().collect::<String>(), ch[ch.len() - tail..].iter().collect::<String>())
    };
    while lo < hi {
        let mid = (lo + hi + 1) / 2;
        if w(&make(mid)) <= max_w { lo = mid } else { hi = mid - 1 }
    }
    if lo == 0 { String::new() } else { make(lo) }
}

/// A declaration name (or a `first › … › last` chain of them) fitted to
/// `max_w`: in full, else without namespaces, else just the last name, and
/// only then shortened, keeping its end.
fn fit_name(p: &egui::Painter, names: &[&str], font: &FontId, max_w: f32) -> String {
    let w = |s: &str| p.layout_no_wrap(s.to_string(), font.clone(), Color32::WHITE).size().x;
    let base = |n: &str| n.rsplit('.').next().unwrap_or(n).to_string();
    let join = |xs: Vec<String>| match xs.len() {
        0 => String::new(),
        1 => xs[0].clone(),
        2 => format!("{} › {}", xs[0], xs[1]),
        k => format!("{} › ({}) › {}", xs[0], k - 2, xs[k - 1]),
    };
    let full = join(names.iter().map(|s| s.to_string()).collect());
    let bare = join(names.iter().map(|s| base(s)).collect());
    let last = base(names.last().copied().unwrap_or(""));
    for c in [&full, &bare, &last] {
        if w(c) <= max_w {
            return c.clone();
        }
    }
    // keep the end, which is what distinguishes names
    let ch: Vec<char> = last.chars().collect();
    let mut k = ch.len();
    while k > 0 {
        let t: String = std::iter::once('…').chain(ch[ch.len() - k..].iter().copied()).collect();
        if w(&t) <= max_w {
            return t;
        }
        k -= 1;
    }
    String::new()
}

/// A docstring without its Lean comment markers and markdown emphasis.
fn clean_doc(s: &str) -> String {
    let t = s.trim().trim_start_matches("/--").trim_start_matches("/-!").trim_end_matches("-/").trim();
    t.replace("**", "").replace("__", "")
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
    search_anchor: Pos2,
    rank_filter: String,
    rank_rows: Vec<u32>,
    focus: u32,
    flow_focus: u32,
    theta_pct: f32,
    collapse_pct: f32,
    flow_cols: usize,
    flow_max: usize,
    folders: folders::Folders,
    by_folder: bool,
    open_overlap: Option<bool>,
    busy: bool,
    script: Option<script::Runner>,
}

impl App {
    fn folder_name(&self, v: u32) -> &str {
        self.folders.path(v, self.m.is_proj[v as usize])
    }

    fn folder_colour(&self, pal: &Palette, v: u32) -> Color32 {
        self.folders.colour(v, pal.dark, pal.other)
    }

    /// The top-level directories and their children as swatches, and the
    /// whole tree on demand.
    fn folder_legend(&self, ui: &mut egui::Ui, pal: &Palette) {
        let f = &self.folders;
        let col = |d: u32| if pal.dark { f.dirs[d as usize].dark } else { f.dirs[d as usize].light };
        ui.horizontal_wrapped(|ui| {
            ui.label(egui::RichText::new("Folders:").small());
            for &t in &f.dirs[0].children {
                ui.strong(&f.dirs[t as usize].name);
                for &c in &f.dirs[t as usize].children {
                    swatch(ui, col(c), &f.dirs[c as usize].name);
                }
                ui.separator();
            }
            swatch(ui, pal.other, "library / top level");
        });
        egui::CollapsingHeader::new(egui::RichText::new("all folders").small()).id_salt("folder_tree").show(ui, |ui| {
            egui::ScrollArea::vertical().max_height(260.0).id_salt("folder_tree_scroll").show(ui, |ui| {
                fn walk(ui: &mut egui::Ui, f: &folders::Folders, d: u32, col: &dyn Fn(u32) -> Color32) {
                    for &c in &f.dirs[d as usize].children {
                        ui.horizontal(|ui| {
                            ui.add_space(14.0 * (f.dirs[c as usize].depth as f32 - 1.0));
                            swatch(ui, col(c), &format!("{}  ({})", f.dirs[c as usize].name, num(f.total(c) as u64)));
                        });
                        walk(ui, f, c, col);
                    }
                }
                walk(ui, f, 0, &col);
            });
        });
    }

    /// A clickable breadcrumb, eliding the middle of long chains.
    fn crumbs(&self, ui: &mut egui::Ui, chain: &[u32], current: Option<u32>) -> Option<u32> {
        let mut clicked = None;
        let n = chain.len();
        let (head, tail) = if n > 7 { (2, 4) } else { (n, 0) };
        let mut show: Vec<Option<u32>> = chain[..head].iter().map(|&c| Some(c)).collect();
        if tail > 0 {
            show.push(None);
            show.extend(chain[n - tail..].iter().map(|&c| Some(c)));
        }
        for (i, item) in show.into_iter().enumerate() {
            if i > 0 {
                ui.label("›");
            }
            match item {
                None => {
                    let hidden: Vec<String> = chain[head..n - tail].iter().map(|&c| short(self.name(c)).to_string()).collect();
                    ui.label(format!("… {} more", hidden.len())).on_hover_text(hidden.join("\n›  "));
                }
                Some(c) if Some(c) == current => {
                    ui.strong(short(self.name(c)));
                }
                Some(c) => {
                    if ui.link(short(self.name(c))).on_hover_text(self.name(c).to_string()).clicked() {
                        clicked = Some(c);
                    }
                }
            }
        }
        clicked
    }

    fn dom_chain(&self, v: u32) -> Vec<u32> {
        let mut chain = vec![v];
        let mut v = v;
        while v != self.m.root && self.m.idom[v as usize] != lcas::dom::NONE {
            v = self.m.idom[v as usize];
            chain.push(v);
        }
        chain.reverse();
        chain
    }

    fn go(&mut self, v: u32) {
        if v != self.cur {
            self.back.push(self.cur);
            self.fwd.clear();
            self.cur = v;
        }
        self.selected = v;
        self.view = View::Split;
    }

    fn name(&self, v: u32) -> &str {
        self.m.name(v)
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
            // Any of a node's names can match; the node is listed once.
            let mut hits: Vec<(bool, usize, u32)> = Vec::new();
            for (i, d) in self.m.decls.iter().enumerate() {
                if d.name.to_lowercase().contains(&q) {
                    let v = self.m.nodes.of_decl[i];
                    hits.push((!self.m.is_proj[v as usize], self.name(v).len(), v));
                }
            }
            hits.sort_unstable();
            hits.dedup_by_key(|h| h.2);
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
            ui.checkbox(&mut self.proj, "Project only").on_hover_text("Count project nodes only (else all, Mathlib included)");
            ui.separator();
            let r = ui.add(egui::TextEdit::singleline(&mut self.search).hint_text("search declarations").desired_width(280.0));
            if r.changed() {
                self.run_search();
            }
            self.search_anchor = r.rect.left_bottom();
        });
        if !self.search_hits.is_empty() {
            // a popup over the views, not a block that pushes them down
            let hits = self.search_hits.clone();
            let mut pick = None;
            egui::Area::new(egui::Id::unique("search_hits")).order(egui::Order::Foreground).fixed_pos(self.search_anchor).show(ui.ctx(), |ui| {
                egui::Frame::popup(ui.style()).show(ui, |ui| {
                    ui.set_min_width(420.0);
                    egui::ScrollArea::vertical().max_height(320.0).show(ui, |ui| {
                        for v in hits {
                            let tag = if self.m.is_proj[v as usize] { format!("  · {}", self.folder_name(v)) } else { "  (library)".into() };
                            if ui.selectable_label(false, format!("{}{}", self.name(v), tag)).clicked() {
                                pick = Some(v);
                            }
                        }
                    });
                });
            });
            if let Some(v) = pick {
                self.go(v);
                self.search.clear();
                self.search_hits.clear();
            }
        }
        // Dominator chain of the current node.
        let chain = self.dom_chain(self.cur);
        let r = ui.horizontal_wrapped(|ui| self.crumbs(ui, &chain, Some(self.cur)));
        r.response.on_hover_text("Dominator chain: every path from the root to this node passes through each of these");
        if let Some(c) = r.inner {
            self.go(c);
        }
    }

    fn detail(&mut self, ui: &mut egui::Ui) {
        let v = self.selected;
        let (name, kind) = (self.name(v).to_string(), self.m.kind(v).to_string());
        ui.add(egui::Label::new(egui::RichText::new(&name).monospace().strong()).wrap());
        let mut tags = vec![kind.clone()];
        tags.push(if self.m.is_proj[v as usize] { format!("project · {}", self.folder_name(v)) } else { "library".into() });
        let also = self.m.nodes.members(v).len() - 1;
        if also > 0 {
            tags.push(format!("{} other name{}", also, if also == 1 { "" } else { "s" }));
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
                        ui.label(egui::RichText::new(rel).size(12.0).weak());
                        let (doc, head) = src.snippet(&source::Loc { file, line });
                        if !doc.is_empty() {
                            ui.add(egui::Label::new(egui::RichText::new(clean_doc(&doc)).size(13.0)).wrap());
                        }
                        ui.add(egui::Label::new(egui::RichText::new(head).monospace().size(12.0)).wrap());
                    }
                    None => {
                        ui.label(egui::RichText::new("source location not found").small().weak());
                    }
                }
                ui.separator();
            }
            let (dd, dp) = (self.m.dominated[v as usize], self.m.dominated_proj[v as usize]);
            ui.label(format!("Dominates {} nodes ({} project)", num(dd), num(dp)))
                .on_hover_text("Nodes reachable from the root only through this one. A node is one statement or definition, under however many names.");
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
            if self.m.nodes.members(v).len() > 1 {
                ui.separator();
                let what = if kind == "thm" { "Same canonical statement" } else { "Same content" };
                ui.label(format!("{} also declared as:", what))
                    .on_hover_text("Other names of this node. The graph uses the first declaration's dependencies; the rest are duplicates.");
                let others: Vec<String> = self.m.names(v).filter(|n| *n != name).map(str::to_string).collect();
                for o in others.iter().take(60) {
                    ui.add(egui::Label::new(egui::RichText::new(o).monospace().size(12.0)).wrap());
                }
                if others.len() > 60 {
                    ui.label(egui::RichText::new(format!("… and {} more", others.len() - 60)).small().weak());
                }
            }
            ui.separator();
            let users: Vec<u32> = self.m.pred.neighbours(v).to_vec();
            ui.label(format!("Used directly by {} node{}", users.len(), if users.len() == 1 { "" } else { "s" }));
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
            "{} nodes below ({}), {} children; {} exclusive to one child, {} shared by several. Balance: {}.",
            num(total),
            if proj { "project" } else { "all" },
            kids.len(),
            num(excl_sum),
            num(total.saturating_sub(excl_sum)),
            num(total.saturating_sub(biggest)),
        ));
        if own > 1 {
            ui.label(egui::RichText::new(format!("Own part: {} node{}", num(own), if own == 1 { "" } else { "s" })).small());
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
            ui.label(egui::RichText::new(format!("{} more children reach no {} nodes", zero, if proj { "project" } else { "" })).small().weak());
        }

        egui::CollapsingHeader::new("Sharing and overlap").default_open(false).open(self.open_overlap.take()).show(ui, |ui| {
            ui.label("Nodes by how many children reach them:");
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
                let weak = ui.visuals().weak_text_color();
                let name = short(self.m.name(c));
                // folder chip, number, name, folder tag
                p.rect_filled(Rect::from_min_size(Pos2::new(rect.min.x + 4.0, rect.center().y - 6.0), Vec2::new(6.0, 12.0)), CornerRadius::same(1), self.folder_colour(pal, c));
                let tag = self.folder_name(c).to_string();
                let tag_font = FontId::proportional(11.0);
                let tag_w = p.layout_no_wrap(tag.clone(), tag_font.clone(), weak).size().x;
                let font = FontId::proportional(13.0);
                let room = label_w - 8.0 - 16.0 - tag_w - 10.0;
                let label = fit(&p, &format!("{:>3}  {}", i + 1, name), &font, room);
                let lw = p.layout_no_wrap(label.clone(), font.clone(), text_col).size().x;
                p.text(Pos2::new(rect.min.x + 16.0, rect.center().y), Align2::LEFT_CENTER, label, font, text_col);
                p.text(Pos2::new(rect.min.x + 16.0 + lw + 8.0, rect.center().y), Align2::LEFT_CENTER, tag, tag_font, weak);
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
                let full = self.m.name(c).to_string();
                let fname = self.folder_name(c).to_string();
                let resp = resp.on_hover_ui(|ui| {
                    ui.strong(full);
                    ui.label(format!("closure {}  ·  exclusive {}  ·  shared {}", num(clos), num(excl), num(clos - excl)));
                    ui.label(format!("folder: {}", fname));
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
        let t0 = top.len();
        let proj = self.proj;
        let f = self.w.cache.get(&self.cur).unwrap();
        let clos_of = |n: u32| f.children.iter().find(|c| c.node == n).map(|c| if proj { c.closure_proj } else { c.closure }).unwrap_or(0);
        // the children that reach something under the current measure, largest first
        let mut idx: Vec<usize> = (0..t0).filter(|&i| clos_of(top[i]) > 0).collect();
        idx.sort_by_key(|&i| std::cmp::Reverse(clos_of(top[i])));
        let clos: Vec<u64> = idx.iter().map(|&i| clos_of(top[i])).collect();
        let t = idx.len();
        if t < 2 {
            return;
        }
        ui.label("Overlap between the largest children: the share of the smaller one's closure that the other also reaches.");
        let cell = 22.0;
        let grid = cell * (t as f32 + 1.0);
        let name_w = 420.0;
        let legend_h = 34.0;
        let (rect, resp) = ui.allocate_exact_size(Vec2::new(grid + name_w, grid + legend_h), Sense::click());
        let p = ui.painter_at(rect);
        let text_col = ui.visuals().text_color();
        let weak = ui.visuals().weak_text_color();
        let dark = ui.visuals().dark_mode;
        for i in 0..t {
            p.text(rect.min + Vec2::new(cell * (i as f32 + 1.5), cell * 0.5), Align2::CENTER_CENTER, i + 1, FontId::monospace(11.0), text_col);
            p.text(rect.min + Vec2::new(cell * 0.5, cell * (i as f32 + 1.5)), Align2::CENTER_CENTER, i + 1, FontId::monospace(11.0), text_col);
        }
        let hover = resp.hover_pos();
        let mut tip: Option<(usize, usize, u64, f32)> = None;
        for a in 0..t {
            for b in 0..t {
                let r = Rect::from_min_size(rect.min + Vec2::new(cell * (b as f32 + 1.0), cell * (a as f32 + 1.0)), Vec2::splat(cell - 2.0));
                if a == b {
                    continue;
                }
                let (lo, hi) = (idx[a].min(idx[b]), idx[a].max(idx[b]));
                let ov = if proj { pair[lo * t0 + hi].1 } else { pair[lo * t0 + hi].0 };
                let frac = ov as f32 / clos[a].min(clos[b]).max(1) as f32;
                if ov == 0 {
                    p.rect_stroke(r.shrink(0.5), CornerRadius::same(2), egui::Stroke::new(1.0, weak), egui::StrokeKind::Inside);
                } else {
                    p.rect_filled(r, CornerRadius::same(2), pal.seq(frac.max(0.04)));
                    if frac >= 0.995 {
                        p.text(r.center(), Align2::CENTER_CENTER, "•", FontId::monospace(10.0), pal.seq_text(frac, dark));
                    }
                }
                if hover.is_some_and(|h| r.contains(h)) {
                    tip = Some((a, b, ov, frac));
                }
            }
        }
        // names, aligned with the rows; click to open
        let mut go = None;
        for a in 0..t {
            let n = top[idx[a]];
            let r = Rect::from_min_size(rect.min + Vec2::new(grid + 8.0, cell * (a as f32 + 1.0)), Vec2::new(name_w - 8.0, cell - 2.0));
            let hov = hover.is_some_and(|h| r.contains(h));
            if hov {
                p.rect_filled(r, CornerRadius::same(2), ui.visuals().widgets.hovered.weak_bg_fill);
                if resp.clicked() {
                    go = Some(n);
                }
            }
            p.rect_filled(Rect::from_min_size(r.min + Vec2::new(2.0, 4.0), Vec2::new(5.0, cell - 10.0)), CornerRadius::same(1), self.folder_colour(pal, n));
            let font = FontId::proportional(13.0);
            let label = fit(&p, &format!("{}  {}", a + 1, short(self.name(n))), &font, name_w - 24.0);
            p.text(r.left_center() + Vec2::new(12.0, 0.0), Align2::LEFT_CENTER, label, font, if hov { ui.visuals().hyperlink_color } else { text_col });
        }
        // legend
        let ly = rect.min.y + grid + 8.0;
        let mut x = rect.min.x + cell;
        for k in 0..10 {
            p.rect_filled(Rect::from_min_size(Pos2::new(x + k as f32 * 14.0, ly), Vec2::new(13.0, 12.0)), CornerRadius::ZERO, pal.seq((k as f32 + 0.5) / 10.0));
        }
        p.text(Pos2::new(x, ly + 14.0), Align2::LEFT_TOP, "0%", FontId::proportional(10.0), weak);
        p.text(Pos2::new(x + 140.0, ly + 14.0), Align2::RIGHT_TOP, "100%", FontId::proportional(10.0), weak);
        x += 160.0;
        p.rect_stroke(Rect::from_min_size(Pos2::new(x, ly), Vec2::new(12.0, 12.0)), CornerRadius::same(2), egui::Stroke::new(1.0, weak), egui::StrokeKind::Inside);
        p.text(Pos2::new(x + 18.0, ly + 6.0), Align2::LEFT_CENTER, "no overlap", FontId::proportional(11.0), text_col);
        x += 100.0;
        p.text(Pos2::new(x, ly + 6.0), Align2::LEFT_CENTER, "•  the smaller is contained in the other", FontId::proportional(11.0), text_col);
        if let Some((a, b, ov, frac)) = tip {
            let (na, nb) = (self.name(top[idx[a]]).to_string(), self.name(top[idx[b]]).to_string());
            egui::Tooltip::always_open(ui.ctx().clone(), ui.layer_id(), egui::Id::unique("heat_tip"), egui::PopupAnchor::Pointer).show(|ui| {
                ui.label(format!("{}  ∩  {}", short(&na), short(&nb)));
                ui.label(format!("{} shared · {:.0}% of the smaller", num(ov), frac * 100.0));
            });
        }
        if let Some(n) = go {
            self.go(n);
        }
    }

    fn overview(&mut self, ui: &mut egui::Ui, pal: &Palette) {
        let proj = self.proj;
        // breadcrumb for the focus
        let chain = self.dom_chain(self.focus);
        if let Some(c) = ui.horizontal_wrapped(|ui| self.crumbs(ui, &chain, Some(self.focus))).inner {
            self.focus = c;
        }
        ui.horizontal(|ui| {
            ui.label("Colour by");
            ui.selectable_value(&mut self.by_folder, true, "folder");
            ui.selectable_value(&mut self.by_folder, false, "balance");
        });
        if self.by_folder {
            self.folder_legend(ui, pal);
        }
        ui.add(
            egui::Label::new(egui::RichText::new(if self.by_folder {
                "Dominator tree: each block holds what is reachable from the root only through it. Width: nodes dominated (not the whole \
                 closure: shared dependencies sit higher up). Click to focus, right-click to select, double-click for its split."
            } else {
                "Dominator tree: each block holds what is reachable from the root only through it. Width: nodes dominated (not the whole \
                 closure). Colour: balance (darker = more evenly split). Click to focus, right-click to select, double-click for its split."
            }).size(12.0))
            .wrap(),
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
            let (fill, ink) = if self.by_folder {
                let c = self.folder_colour(pal, v);
                (c, if c == pal.other { ui.visuals().text_color() } else { folders::ink_on(c) })
            } else {
                match self.m.balance.get(&v) {
                    Some(b) if b.total > 0 => {
                        let t = 0.15 + 0.85 * (b.total - b.biggest) as f32 / b.total as f32;
                        (pal.seq(t), pal.seq_text(t, dark))
                    }
                    _ if self.m.is_proj[v as usize] => (pal.seq(0.0), pal.seq_text(0.0, dark)),
                    _ => (pal.other, ui.visuals().text_color()),
                }
            };
            p.rect_filled(r, CornerRadius::same(2), fill);
            if r.width() > 40.0 {
                let font = FontId::proportional(12.0);
                let n = format!("  {}", num(weight(&self.m, v)));
                let nw = p.layout_no_wrap(n.clone(), font.clone(), ink).size().x;
                let label = fit_name(&p, &[short(self.name(v))], &font, r.width() - 8.0 - nw);
                let label = if label.is_empty() { String::new() } else { label + &n };
                p.text(Pos2::new(r.min.x + 4.0, r.center().y), Align2::LEFT_CENTER, label, font, ink);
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
            let fname = self.folder_name(v).to_string();
            egui::Tooltip::always_open(ui.ctx().clone(), ui.layer_id(), egui::Id::unique("ov_tip"), egui::PopupAnchor::Pointer).show(|ui| {
                ui.strong(name);
                ui.label(format!("folder: {}", fname));
                ui.label(format!("dominates {} nodes ({} project)", num(dd), num(dp)));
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
        ui.horizontal_wrapped(|ui| {
            ui.label("Colour by");
            ui.selectable_value(&mut self.by_folder, true, "folder");
            ui.selectable_value(&mut self.by_folder, false, "balance");
            ui.separator();
            ui.label("Show children from");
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
        if self.by_folder {
            self.folder_legend(ui, pal);
        }
        ui.add(egui::Label::new(
            egui::RichText::new(
                "A fresh traversal from the focus. Shown: dependencies whose project closure is at least the threshold share of their parent's, largest \
                 first. A hidden dependency belongs to the lowest shown nodes that need it, split equally. A node used by several shown nodes \
                 appears once, after its deepest user, with a band from each (bands may skip columns); each user carries an equal share of it. \
                 A node's height is its hidden part plus those shares. Steps with one dominant child \
                 collapse (first › … › last). Click: refocus · double-click: split view · right-click: details. Hover a band for what it carries.",
            )
            .size(12.0),
        ).wrap());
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
            if self.by_folder {
                return (self.folder_colour(pal, ch[0]), 0.5);
            }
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
        let hover = ui.ctx().pointer_hover_pos().filter(|h| rect.contains(*h));
        // (source, target, x0, x1, source y, target y, height, band index)
        let mut geo: Vec<(usize, usize, f32, f32, f32, f32, f32, usize)> = Vec::new();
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
                geo.push((i, t, x0, x1, sy, ty, h, bi));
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
                let users = if n.users > 1 { format!(" · {} users", n.users) } else { String::new() };
                let names: Vec<&str> = ch.iter().map(|&c| short(self.name(c))).collect();
                let lx = r.max.x + 4.0;
                let room = if n.col + 1 == cols { label_w + col_w - 8.0 } else { col_w - node_w - 8.0 };
                let room = room.min(rect.max.x - lx - 4.0);
                let font = FontId::proportional(12.0);
                let small = FontId::proportional(11.0);
                let meta = format!("{}{}", v, users);
                let y = r.min.y + h.min(16.0) / 2.0;
                let name = fit_name(&p, &names, &font, room);
                p.text(Pos2::new(lx, y), Align2::LEFT_CENTER, name, font, text_col);
                if h >= 26.0 {
                    // the folder without its top level; just its last part if that does not fit
                    let path = self.folder_name(ch[0]);
                    let sub = path.split_once('/').map(|x| x.1).unwrap_or(path);
                    let mut text = format!("{} · {}", meta, sub);
                    if p.layout_no_wrap(text.clone(), small.clone(), text_col).size().x > room {
                        text = format!("{} · {}", meta, sub.rsplit('/').next().unwrap_or(sub));
                    }
                    let meta = fit(&p, &text, &small, room);
                    p.text(Pos2::new(lx, y + 14.0), Align2::LEFT_CENTER, meta, small, ui.visuals().weak_text_color());
                }
            }
        }
        // the band under the pointer, if no node is
        let hover_band = if hover_node.is_some() {
            None
        } else {
            hover.and_then(|hp| {
                geo.iter().rev().find(|g| {
                    if hp.x < g.2 || hp.x > g.3 || g.3 <= g.2 {
                        return false;
                    }
                    let u = (hp.x - g.2) / (g.3 - g.2);
                    let e = u * u * (3.0 - 2.0 * u);
                    let top = g.4 + (g.5 - g.4) * e;
                    hp.y >= top && hp.y <= top + g.6.max(2.0)
                })
            })
        };
        if let Some(&(i, t, x0, x1, sy, ty, h, bi)) = hover_band {
            // outline the band and say what it carries
            let st = egui::Stroke::new(1.5, text_col);
            let pts = |off: f32| -> Vec<Pos2> {
                (0..=24)
                    .map(|s| {
                        let u = s as f32 / 24.0;
                        let e = u * u * (3.0 - 2.0 * u);
                        Pos2::new(x0 + (x1 - x0) * u, sy + (ty - sy) * e + off)
                    })
                    .collect()
            };
            p.add(egui::Shape::line(pts(0.0), st));
            p.add(egui::Shape::line(pts(h.max(1.0)), st));
            let b = fl.bands[bi];
            let carried = if proj { b.3 } else { b.2 };
            let (src, dst) = (fl.nodes[i].clone(), fl.nodes[t].clone());
            let first = |n: &lcas::fanout::PartNode| {
                let PartKind::Branch(ch) = &n.kind;
                short(self.name(*ch.last().unwrap())).to_string()
            };
            let (sn, dn) = (first(&src), first(&dst));
            egui::Tooltip::always_open(ui.ctx().clone(), ui.layer_id(), egui::Id::unique("band_tip"), egui::PopupAnchor::Pointer).show(|ui| {
                ui.label(format!("{}  →  {}", sn, dn));
                ui.label(format!("carries {} nodes ({})", num(carried.round() as u64), if proj { "project" } else { "all" }));
                if dst.users > 1 {
                    ui.label(format!("{} is used by {} shown nodes; each carries an equal share of its {}", dn, dst.users, num(val(dst.value).round() as u64)));
                }
            });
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
            lines.push(format!("folder: {}", self.folder_name(ch[0])));
            lines.push(format!(
                "height {}: its own hidden dependencies plus equal shares of the shown nodes it uses (its whole closure only when it is the focus)",
                num(val(n.value).round() as u64)
            ));
            if n.users > 1 {
                lines.push(format!("used by {} shown nodes, each carrying an equal share", n.users));
            }
            let target = ch.last().copied();
            egui::Tooltip::always_open(ui.ctx().clone(), ui.layer_id(), egui::Id::unique("flow_tip"), egui::PopupAnchor::Pointer).show(|ui| {
                for l in &lines {
                    ui.label(l);
                }
                ui.label(format!("{} nodes ({})", num(val(n.value).round() as u64), if proj { "project" } else { "all" }));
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

    fn ranking(&mut self, ui: &mut egui::Ui, pal: &Palette) {
        ui.horizontal(|ui| {
            ui.label("Filter (name, or a folder name):");
            if ui.text_edit_singleline(&mut self.rank_filter).changed() || self.rank_rows.is_empty() {
                let q = self.rank_filter.to_lowercase();
                self.rank_rows = self
                    .m
                    .ranking
                    .iter()
                    .copied()
                    .filter(|&v| q.is_empty() || self.m.names(v).any(|n| n.to_lowercase().contains(&q)) || self.folder_name(v).to_lowercase().contains(&q))
                    .collect();
            }
            ui.label(format!("{} of {} project nodes", self.rank_rows.len(), self.m.ranking.len()));
        });
        ui.label(egui::RichText::new("Balance = project closure minus the largest child's: how much a node needs beyond its biggest part. Exact, over every hand-written project node.").small());
        let rows = self.rank_rows.clone();
        let mut go = None;
        egui_extras::TableBuilder::new(ui)
            .striped(true)
            .sense(Sense::click())
            .column(egui_extras::Column::exact(70.0))
            .column(egui_extras::Column::exact(70.0))
            .column(egui_extras::Column::exact(70.0))
            .column(egui_extras::Column::exact(50.0))
            .column(egui_extras::Column::exact(190.0).clip(true))
            .column(egui_extras::Column::remainder().at_least(200.0).clip(true))
            .header(20.0, |mut h| {
                for t in ["balance", "closure", "biggest", "kids", "folder", "node  ←  biggest child"] {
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
                        ui.horizontal(|ui| {
                            let (r, _) = ui.allocate_exact_size(Vec2::new(10.0, 10.0), Sense::hover());
                            ui.painter().rect_filled(r, CornerRadius::same(2), self.folder_colour(pal, v));
                            let path = self.folder_name(v);
                            ui.add(egui::Label::new(path.split_once('/').map(|x| x.1).unwrap_or(path)).truncate()).on_hover_text(path);
                        });
                    });
                    row.col(|ui| {
                        let big = if b.biggest_group == u32::MAX { "-".to_string() } else { short(self.name(b.biggest_group)).to_string() };
                        ui.label(format!("{}  ←  {}", short(self.name(v)), big));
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
        // keep content clear of the side panel's edge
        let frame = egui::Frame::central_panel(ui.style()).inner_margin(egui::Margin { left: 8, right: 22, top: 8, bottom: 8 });
        egui::CentralPanel::default().frame(frame).show(ui, |ui| match self.view {
            View::Split => self.split(ui, &pal),
            View::Overview => self.overview(ui, &pal),
            View::Flow => self.flow(ui, &pal),
            View::Ranking => self.ranking(ui, &pal),
        });
    }
}

fn usage() -> ! {
    eprintln!("usage: lcas-viz OUTDIR [--project PREFIX]... [--library NAMES_FILE] [--root NAME] [--src LEAN_SRC_DIR] [--dump-flow]");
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
            "--library" => {
                let n = lcas::report::load_library(&PathBuf::from(args.next().unwrap_or_else(|| usage())));
                eprintln!("library names: {}", n);
            }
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
                let a = short(m.name(ch[0]));
                let b = short(m.name(*ch.last().unwrap()));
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
    let fdirs = folders::Folders::build(&m, sources.as_ref());
    if sources.is_some() {
        let tops: Vec<String> = fdirs.dirs[0].children.iter().map(|&t| format!("{} ({})", fdirs.dirs[t as usize].name, fdirs.total(t))).collect();
        eprintln!("folders: {} directories; top level {}", fdirs.dirs.len() - 1, tops.join(", "));
        if std::env::var_os("LCAS_VIZ_FOLDER_COLOURS").is_some() {
            let hx = |c: Color32| format!("#{:02x}{:02x}{:02x}", c.r(), c.g(), c.b());
            for d in fdirs.dirs.iter().skip(1) {
                println!("{}\t{}\t{}\t{}", d.depth, d.path, hx(d.light), hx(d.dark));
            }
        }
    }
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
        search_anchor: Pos2::ZERO,
        rank_filter: String::new(),
        rank_rows: Vec::new(),
        focus: root_id,
        flow_focus: root_id,
        theta_pct: 5.0,
        collapse_pct: 75.0,
        flow_cols: 6,
        flow_max: 80,
        folders: fdirs,
        by_folder: true,
        open_overlap: None,
        busy: false,
        script: shots.map(|(dir, cmds)| script::Runner::new(dir, cmds)),
    };
    if app.script.is_some() {
        // scripted runs never open a window
        headless::run(app);
        return Ok(());
    }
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
