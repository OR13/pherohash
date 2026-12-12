//! Score a permutation variant, or hill-climb over offsets.
//!
//! ```text
//! cargo run --release --example score                      # score the spec
//! cargo run --release --example score -- score "leak=... spread=..."
//! cargo run --release --example score -- climb ITERS SEED  # from hillclimb/best.txt
//! ```
//!
//! `climb` appends one line per candidate to `hillclimb/log.tsv` and rewrites
//! `hillclimb/best.txt` whenever a candidate beats it. Paths are relative to
//! the repository root.

use pherohash::analysis::*;
use std::io::Write;
use std::time::Instant;
use std::{env, fs, path::PathBuf};

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let mut s: [Searcher; 4] = core::array::from_fn(|_| Searcher::new());
    // `PHERO_BEAM=800` widens the trail search (robustness checks).
    let mut e = Effort::default();
    if let Some(b) = env::var("PHERO_BEAM").ok().and_then(|b| b.parse().ok()) {
        e.beam = b;
    }
    match args.first().map(String::as_str) {
        None | Some("score") => {
            let p = match args.get(1) {
                Some(t) => Params::decode(t).unwrap_or_else(|m| panic!("{m}")),
                None => Params::default(),
            };
            let t = Instant::now();
            let sc = score(&p, &mut s, e);
            println!("params       {}", p.encode());
            println!(
                "diffusion    {} rounds (worst of fwd/bwd structural, fwd avalanche, bwd dependence: {:?})",
                sc.diffusion, sc.diffusion_parts
            );
            println!("diff w/rnd   {:?}", sc.trail.iter().map(|w| w.round()).collect::<Vec<_>>());
            println!("lin w/rnd    {:?}", sc.lin.iter().map(|w| w.round()).collect::<Vec<_>>());
            println!("trail rounds {} (to reach {TRAIL_TARGET} bits)", sc.trail_rounds);
            println!("recommended  {} rounds", sc.recommended_rounds);
            println!("time         {:.1}s", t.elapsed().as_secs_f64());
        }
        Some("climb") => {
            let iters: usize = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(20);
            let mut seed: u64 = args.get(2).and_then(|x| x.parse().ok()).unwrap_or(1) | 1;
            let dir = root().join("hillclimb");
            fs::create_dir_all(&dir).unwrap();
            let best_path = dir.join("best.txt");
            let mut best = fs::read_to_string(&best_path)
                .ok()
                .map(|t| Params::decode(t.trim()).unwrap_or_else(|m| panic!("best.txt: {m}")))
                .unwrap_or_default();
            let mut best_score = score(&best, &mut s, e);
            let log_path = dir.join("log.tsv");
            let new_log = !log_path.exists();
            let mut log = fs::OpenOptions::new().create(true).append(true).open(&log_path).unwrap();
            if new_log {
                writeln!(log, "kind\trecommended\tdiffusion\tdiffusion_parts\ttrail_rounds\tdiff_weights\tlin_weights\tparams").unwrap();
                writeln!(log, "base\t{}\t{}", best_score.tsv(), best.encode()).unwrap();
            }
            println!("start  {}", best_score.tsv());
            for _ in 0..iters {
                let cand = mutate(&best, &mut seed);
                let sc = score(&cand, &mut s, e);
                let kept = sc.better_than(&best_score);
                writeln!(log, "{}\t{}\t{}", if kept { "keep" } else { "drop" }, sc.tsv(), cand.encode()).unwrap();
                if kept {
                    println!("keep   {}", sc.tsv());
                    best = cand;
                    best_score = sc;
                    fs::write(&best_path, best.encode() + "\n").unwrap();
                }
            }
            println!("best   {}\n       {}", best_score.tsv(), best.encode());
        }
        Some(x) => panic!("unknown command {x}"),
    }
}
