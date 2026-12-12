//! Proven trail bounds for ecosystem designs (`src/eco.rs`) and the climb.
//!
//! ```text
//! cargo run --release --example eco -- bound ROUNDS [DESIGN]     # default v0
//! cargo run --release --example eco -- score [DESIGN]
//! cargo run --release --example eco -- climb EXP ITERS SEED      # appends to ../hillclimb/eco.tsv
//! ```
//!
//! EXP: `ring` (v0's space), `ants` (+ moving ants), `predators`
//! (+ hunts), `ants+predators`, or a geometry such as `8x8`, `4x4x4`
//! (everything allowed). The climb starts from the best logged design of
//! that experiment, else from v0 (ring) or a random design.

use pherohash::eco::{min_active, score, Design, Freedoms, Geo, Kind, Score};
use std::io::Write;
use std::{env, fs, time::Instant};

const LOG: &str = "../hillclimb/eco.tsv";

fn timeout() -> u32 {
    env::var("ECO_TIMEOUT").ok().and_then(|t| t.parse().ok()).unwrap_or(60)
}

fn line(kind: &str, exp: &str, s: &Score, d: &Design) -> String {
    format!(
        "{kind}\t{exp}\t{}\t{}\t{}\t{}\t{}\t{}\n",
        s.rounds, s.diff.lo, s.diff.hi, s.lin.lo, s.lin.hi, d.encode()
    )
}

fn best_logged(exp: &str) -> Option<(Score, Design)> {
    let text = fs::read_to_string(LOG).ok()?;
    let mut best: Option<(Score, Design)> = None;
    for l in text.lines().skip(1) {
        let f: Vec<&str> = l.split('\t').collect();
        if f.len() != 8 || f[1] != exp || f[0] == "drop" {
            continue;
        }
        let n = |i: usize| f[i].parse::<usize>().ok();
        let b = |i| pherohash::eco::Bound { lo: n(i).unwrap(), hi: n(i + 1).unwrap() };
        let s = Score { rounds: n(2)?, diff: b(3), lin: b(5) };
        if best.as_ref().is_none_or(|(bs, _)| s.better_than(bs)) {
            best = Some((s, Design::decode(f[7])?));
        }
    }
    best
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let design = |i: usize| args.get(i).map_or_else(Design::v0, |s| Design::decode(s).expect("design"));
    match args.first().map(String::as_str) {
        Some("bound") => {
            let n: usize = args[1].parse().unwrap();
            let d = design(2);
            d.check().unwrap();
            for kind in [Kind::Differential, Kind::Linear] {
                let t = Instant::now();
                let b = min_active(&d, n, 0, kind, timeout());
                println!("{kind:?} {n} rounds: proven >= {} bits (trail of {}) {:.1}s", b.lo, b.hi, t.elapsed().as_secs_f64());
            }
        }
        Some("score") => {
            let d = design(1);
            d.check().unwrap();
            let s = score(&d, timeout());
            println!("rounds {} diff {:?} lin {:?}", s.rounds, s.diff, s.lin);
        }
        Some("climb") => {
            let exp = args[1].clone();
            let iters: usize = args[2].parse().unwrap();
            let mut seed: u64 = args[3].parse::<u64>().unwrap().wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
            let (fr, geo) = match exp.as_str() {
                "ring" => (Freedoms { ants: false, predators: false }, None),
                "ants" => (Freedoms { ants: true, predators: false }, None),
                "predators" => (Freedoms { ants: false, predators: true }, None),
                "ants+predators" => (Freedoms { ants: true, predators: true }, None),
                g => (Freedoms { ants: true, predators: true }, Some(Geo::parse(g).expect("experiment"))),
            };
            if !std::path::Path::new(LOG).exists() {
                fs::write(LOG, "kind\texp\trounds\tdiff_lo\tdiff_hi\tlin_lo\tlin_hi\tdesign\n").unwrap();
            }
            let mut log = fs::OpenOptions::new().append(true).open(LOG).unwrap();
            let (mut best_s, mut best) = match best_logged(&exp) {
                Some(b) => b,
                None => {
                    let d = geo.clone().map_or_else(Design::v0, |g| Design::random(g, &mut seed));
                    let s = score(&d, timeout());
                    log.write_all(line("base", &exp, &s, &d).as_bytes()).unwrap();
                    (s, d)
                }
            };
            println!("start: rounds {} diff {:?} lin {:?}", best_s.rounds, best_s.diff, best_s.lin);
            const BATCH: usize = 4;
            for it in 0..iters {
                let cands: Vec<Design> = (0..BATCH)
                    .map(|_| {
                        let mut c = best.mutate(fr, &mut seed);
                        if pherohash::analysis::next_rand(&mut seed) % 2 == 0 {
                            c = c.mutate(fr, &mut seed);
                        }
                        c
                    })
                    .collect();
                let scores: Vec<Score> = std::thread::scope(|s| {
                    let hs: Vec<_> = cands.iter().map(|c| s.spawn(|| score(c, timeout()))).collect();
                    hs.into_iter().map(|h| h.join().unwrap()).collect()
                });
                let mut kept = false;
                for (c, s) in cands.iter().zip(&scores) {
                    let keep = s.better_than(&best_s);
                    log.write_all(line(if keep { "keep" } else { "drop" }, &exp, s, c).as_bytes()).unwrap();
                    if keep {
                        best_s = *s;
                        best = c.clone();
                        kept = true;
                    }
                }
                println!(
                    "{it}: best rounds {} diff {:?} lin {:?}{}",
                    best_s.rounds,
                    best_s.diff,
                    best_s.lin,
                    if kept { "  (improved)" } else { "" }
                );
            }
            println!("best: {}", best.encode());
        }
        _ => eprintln!("usage: eco bound ROUNDS [DESIGN] | score [DESIGN] | climb EXP ITERS SEED"),
    }
}
