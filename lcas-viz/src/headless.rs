//! Runs the app without a window: egui is driven frame by frame with
//! synthetic input and a fixed clock, and the frames the script asks for are
//! rasterised on the CPU (`raster.rs`) and saved as PNGs.

use crate::App;
use crate::raster::{self, Textures};
use eframe::egui;
use std::time::Duration;

const DT: f64 = 1.0 / 60.0;

pub fn run(mut app: App) {
    let ctx = egui::Context::default();
    // the same fallback for glyphs egui's fonts lack (arrows, symbols) as the window gets
    ctx.add_font_provider(std::sync::Arc::new(egui_system_font_provider::SystemFontProvider::new()));
    let mut frame = eframe::Frame::_new_kittest();
    let mut tex = Textures::default();
    let mut size = egui::vec2(1500.0, 950.0);
    let mut time = 0.0f64;
    let mut frames = 0u64;
    loop {
        let mut raw = egui::RawInput {
            screen_rect: Some(egui::Rect::from_min_size(egui::Pos2::ZERO, size)),
            time: Some(time),
            predicted_dt: DT as f32,
            max_texture_side: Some(8192),
            focused: true,
            ..Default::default()
        };
        <App as eframe::App>::raw_input_hook(&mut app, &ctx, &mut raw);
        let out = ctx.run_ui(raw, |ui| <App as eframe::App>::ui(&mut app, ui, &mut frame));
        tex.set(&out.textures_delta);
        time += DT;
        frames += 1;
        let (shot, resize, done) = {
            let r = app.script.as_mut().expect("headless runs need a script");
            (r.want_shot.take(), r.want_size.take(), r.done)
        };
        if let Some(path) = shot {
            let ppp = out.pixels_per_point;
            let prims = ctx.tessellate(out.shapes, ppp);
            let (w, h) = ((size.x * ppp).round() as usize, (size.y * ppp).round() as usize);
            let clear = ctx.global_style().visuals.window_fill;
            let img = raster::render(&prims, &tex, w, h, ppp, clear);
            crate::script::save_png(&path, w, h, &img);
            eprintln!("shot {} ({}x{})", path.display(), w, h);
        }
        tex.free(&out.textures_delta);
        if let Some(s) = resize {
            size = s;
        }
        if done {
            break;
        }
        if app.busy {
            // the background worker is computing: give it time
            std::thread::sleep(Duration::from_millis(20));
        }
        if frames > 2_000_000 {
            panic!("script did not finish");
        }
    }
}
