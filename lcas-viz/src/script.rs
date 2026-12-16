//! Scripted runs: drive the viewer through views and settings and save a PNG
//! at each `shot`, then quit. Runs headless (see `headless.rs`): nothing is
//! shown on screen. Coordinates are in screenshot pixels.

use crate::{App, View};
use eframe::egui;
use std::collections::VecDeque;
use std::path::PathBuf;

pub const HELP: &str = "script commands (separated by ';' or newlines; '#' starts a comment):
  view split|overview|flow|ranking     switch view
  focus NAME                           open NAME everywhere (split, overview, flow, details)
  select NAME                          show NAME in the detail panel only
  search TEXT | rank-filter TEXT       fill the search box / the ranking filter
  theme light|dark    proj on|off      sort closure|exclusive    overlap open|closed
  theta PCT   collapse PCT   cols N   maxnodes N                  flow settings
  colour folder|balance                colour mode of overview and flow
  size W H                             set the canvas size (default 1500 950)
  hover X Y   click X Y   rclick X Y   dblclick X Y   move the pointer / click (pixels)
  wait N                               let N frames pass
  shot NAME                            when the view is computed, save DIR/NAME.png
NAME is a declaration name, with or without the project prefix.";

pub struct Runner {
    dir: PathBuf,
    cmds: VecDeque<String>,
    wait: u32,
    /// For the render loop: a shot to save after this frame, a new canvas
    /// size, and whether the script has finished.
    pub want_shot: Option<PathBuf>,
    pub want_size: Option<egui::Vec2>,
    pub done: bool,
    events: Vec<egui::Event>,
    ppp: f32,
    started: bool,
}

impl Runner {
    pub fn new(dir: PathBuf, src: String) -> Runner {
        let cmds = src
            .split(['\n', ';'])
            .map(|l| l.split('#').next().unwrap().trim().to_string())
            .filter(|l| !l.is_empty())
            .collect();
        Runner { dir, cmds, wait: 0, want_shot: None, want_size: None, done: false, events: Vec::new(), ppp: 1.0, started: false }
    }

    pub fn take_events(&mut self) -> Vec<egui::Event> {
        std::mem::take(&mut self.events)
    }

    fn pos(&self, x: &str, y: &str) -> egui::Pos2 {
        let f = |s: &str| s.parse::<f32>().unwrap_or_else(|_| panic!("bad coordinate {s}"));
        egui::pos2(f(x) / self.ppp, f(y) / self.ppp)
    }

    fn press(&mut self, p: egui::Pos2, button: egui::PointerButton, times: usize) {
        self.events.push(egui::Event::PointerMoved(p));
        for _ in 0..times {
            for pressed in [true, false] {
                self.events.push(egui::Event::PointerButton { pos: p, button, pressed, modifiers: Default::default() });
            }
        }
    }

    pub fn step(&mut self, app: &mut App, ctx: &egui::Context, busy: bool) {
        self.ppp = ctx.pixels_per_point();
        if !self.started {
            // a few frames for layout to settle
            self.started = true;
            self.wait = 5;
        }
        if self.want_shot.is_some() {
            return; // the render loop saves it after this frame
        }
        if self.wait > 0 {
            self.wait -= 1;
            return;
        }
        let Some(line) = self.cmds.pop_front() else {
            self.done = true;
            return;
        };
        let w: Vec<&str> = line.split_whitespace().collect();
        let arg = |i: usize| *w.get(i).unwrap_or_else(|| panic!("missing argument in '{line}'"));
        let rest = || line.split_once(char::is_whitespace).map(|x| x.1.trim().to_string()).unwrap_or_default();
        match w[0] {
            "view" => {
                app.view = match arg(1) {
                    "split" => View::Split,
                    "overview" => View::Overview,
                    "flow" => View::Flow,
                    "ranking" => View::Ranking,
                    v => panic!("unknown view {v}"),
                }
            }
            "focus" | "select" => {
                let v = find(app, arg(1));
                app.selected = v;
                if w[0] == "focus" {
                    let view = app.view;
                    app.go(v);
                    app.view = view;
                    app.focus = v;
                    app.flow_focus = v;
                }
            }
            "search" => {
                app.search = rest();
                app.run_search();
                self.wait = 30; // the popup fades in
                return;
            }
            "rank-filter" => {
                app.rank_filter = rest();
                app.rank_rows.clear();
            }
            "colour" => app.by_folder = arg(1) == "folder",
            "theme" => ctx.set_theme(if arg(1) == "dark" { egui::Theme::Dark } else { egui::Theme::Light }),
            "proj" => app.proj = arg(1) == "on",
            "sort" => app.sort_exclusive = arg(1) == "exclusive",
            "overlap" => {
                app.open_overlap = Some(arg(1) == "open");
                self.wait = 30; // the header animates open
                return;
            }
            "theta" => app.theta_pct = arg(1).parse().unwrap(),
            "collapse" => app.collapse_pct = arg(1).parse().unwrap(),
            "cols" => app.flow_cols = arg(1).parse().unwrap(),
            "maxnodes" => app.flow_max = arg(1).parse().unwrap(),
            "size" => {
                let (x, y): (f32, f32) = (arg(1).parse().unwrap(), arg(2).parse().unwrap());
                self.want_size = Some(egui::vec2(x, y));
                self.wait = 3;
                return;
            }
            "hover" => {
                let p = self.pos(arg(1), arg(2));
                self.events.push(egui::Event::PointerMoved(p));
                // tooltips appear after a delay and fade in
                self.wait = 60;
                return;
            }
            "click" | "rclick" | "dblclick" => {
                let p = self.pos(arg(1), arg(2));
                let b = if w[0] == "rclick" { egui::PointerButton::Secondary } else { egui::PointerButton::Primary };
                self.press(p, b, if w[0] == "dblclick" { 2 } else { 1 });
            }
            "wait" => self.wait = arg(1).parse().unwrap(),
            "shot" => {
                if busy {
                    // not computed yet: try again next frame
                    self.cmds.push_front(line);
                    return;
                }
                self.want_shot = Some(self.dir.join(format!("{}.png", arg(1))));
                return;
            }
            c => panic!("unknown script command '{c}'\n{HELP}"),
        }
        // let the change render (and any computation start) before the next command
        self.wait = 2;
    }
}

fn find(app: &App, name: &str) -> u32 {
    let want = [name.to_string(), format!("New.{name}")];
    app.m
        .decls
        .iter()
        .position(|d| want.iter().any(|w| d.name == *w || lcas::report::unprivate(&d.name) == w))
        .unwrap_or_else(|| panic!("no declaration named {name}")) as u32
}

pub fn save_png(path: &std::path::Path, w: usize, h: usize, rgba: &[u8]) {
    let f = std::fs::File::create(path).expect("create png");
    let mut enc = png::Encoder::new(std::io::BufWriter::new(f), w as u32, h as u32);
    enc.set_color(png::ColorType::Rgba);
    enc.set_depth(png::BitDepth::Eight);
    let mut wr = enc.write_header().expect("png header");
    wr.write_image_data(rgba).expect("png data");
}
