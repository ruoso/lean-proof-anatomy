//! Scripted runs: drive the viewer through views and settings and save a PNG
//! of the window at each `shot`, then quit. Coordinates are in screenshot
//! pixels.

use crate::{App, View};
use eframe::egui;
use std::collections::VecDeque;
use std::path::PathBuf;
use std::sync::{Arc, Mutex};

pub const HELP: &str = "script commands (separated by ';' or newlines; '#' starts a comment):
  view split|overview|flow|ranking     switch view
  focus NAME                           open NAME everywhere (split, overview, flow, details)
  select NAME                          show NAME in the detail panel only
  search TEXT | rank-filter TEXT       fill the search box / the ranking filter
  theme light|dark    proj on|off      sort closure|exclusive    overlap open|closed
  theta PCT   collapse PCT   cols N   maxnodes N                  flow settings
  colour folder|balance                colour mode of overview and flow
  size W H                             resize the window (points)
  hover X Y   click X Y   rclick X Y   dblclick X Y   move the pointer / click (pixels)
  wait N                               let N frames pass
  shot NAME                            when the view is computed, save DIR/NAME.png
NAME is a declaration name, with or without the project prefix.";

pub struct Runner {
    dir: PathBuf,
    cmds: VecDeque<String>,
    wait: u32,
    shot: Option<(String, Arc<Mutex<Option<Arc<egui::ColorImage>>>>)>,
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
        Runner { dir, cmds, wait: 0, shot: None, events: Vec::new(), ppp: 1.0, started: false }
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
        ctx.request_repaint();
        if !self.started {
            // a few frames for the window to settle
            self.started = true;
            self.wait = 5;
        }
        if let Some((name, slot)) = &self.shot {
            let img = slot.lock().unwrap().take();
            if let Some(img) = img {
                let path = self.dir.join(format!("{name}.png"));
                save_png(&path, &img);
                eprintln!("shot {} ({}x{})", path.display(), img.width(), img.height());
                self.shot = None;
            }
            return;
        }
        if self.wait > 0 {
            self.wait -= 1;
            return;
        }
        let Some(line) = self.cmds.pop_front() else {
            ctx.send_viewport_cmd(egui::ViewportCommand::Close);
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
                ctx.send_viewport_cmd(egui::ViewportCommand::InnerSize(egui::vec2(x, y)));
                self.wait = 10;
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
                let slot = Arc::new(Mutex::new(None));
                let s2 = slot.clone();
                let c2 = ctx.clone();
                ctx.send_viewport_cmd(egui::ViewportCommand::Screenshot(egui::ScreenshotCallback::new(move |img| {
                    *s2.lock().unwrap() = Some(img);
                    c2.request_repaint();
                })));
                self.shot = Some((arg(1).to_string(), slot));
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

fn save_png(path: &std::path::Path, img: &egui::ColorImage) {
    let f = std::fs::File::create(path).expect("create png");
    let mut enc = png::Encoder::new(std::io::BufWriter::new(f), img.width() as u32, img.height() as u32);
    enc.set_color(png::ColorType::Rgba);
    enc.set_depth(png::BitDepth::Eight);
    let mut wr = enc.write_header().expect("png header");
    let bytes: Vec<u8> = img.pixels().iter().flat_map(|c| c.to_srgba_unmultiplied()).collect();
    wr.write_image_data(&bytes).expect("png data");
}
