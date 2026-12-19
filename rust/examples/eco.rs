//! The design tool: proven trail bounds for a design (`src/eco.rs`), and the
//! search that found PheroHash's design. DESIGN is the one-line text form;
//! it defaults to `designs/pherohash.txt`.
//!
//! ```text
//! cargo run --release --example eco -- bound ROUNDS [DESIGN]
//! cargo run --release --example eco -- windows ROUNDS diff|lin [DESIGN]  # pruned, parallel
//! cargo run --release --example eco -- prove ROUNDS diff|lin W [DESIGN]  # one call, ECO_KNOWN=2,15
//! cargo run --release --example eco -- cert ROUNDS diff|lin W STEM [DESIGN]  # LRAT, ECO_START=S
//! cargo run --release --example eco -- cnf ROUNDS diff|lin W [DESIGN]  # stdout, no solving
//! cargo run --release --example eco -- period [DESIGN]           # start rounds to certify
//! cargo run --release --example eco -- symmetry [DESIGN]
//! cargo run --release --example eco -- degree ROUNDS [DESIGN]
//! cargo run --release --example eco -- kappa
//! cargo run --release --example eco -- score [DESIGN]
//! cargo run --release --example eco -- climb ITERS SEED          # appends to ../hillclimb/eco.tsv
//! ```
//!
//! The climb starts from the best logged design, else from a random one.

use pherohash::eco::{Design, Kind, Score, min_active, score, window_bounds};
use std::io::Write;
use std::{env, fs, time::Instant};

const LOG: &str = "../hillclimb/eco.tsv";

fn timeout() -> u32 {
    env::var("ECO_TIMEOUT")
        .ok()
        .and_then(|t| t.parse().ok())
        .unwrap_or(60)
}

/// Bounds proven before, from `ECO_KNOWN` (the 1-round, 2-round, ...
/// windows' proven bits, comma separated; 1 round is always 2).
fn known() -> Vec<usize> {
    let mut k = vec![0];
    if let Ok(s) = env::var("ECO_KNOWN") {
        k.extend(s.split(',').map(|x| x.trim().parse::<usize>().expect("ECO_KNOWN")));
    }
    k
}

/// Seconds per call of the 3-round filter search: `ECO_FILTER` (default 30).
fn filter() -> u32 {
    env::var("ECO_FILTER").ok().and_then(|t| t.parse().ok()).unwrap_or(30)
}

/// `diff` or `lin`; anything else is an error.
fn kind_of(s: &str) -> Kind {
    match s {
        "diff" => Kind::Differential,
        "lin" => Kind::Linear,
        k => panic!("kind must be diff or lin, got {k:?}"),
    }
}

fn line(kind: &str, exp: &str, s: &Score, d: &Design) -> String {
    format!(
        "{kind}\t{exp}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
        s.rounds,
        s.diff.lo,
        s.diff.hi,
        s.lin.lo,
        s.lin.hi,
        s.diff3,
        s.lin3,
        d.encode()
    )
}

fn best_logged(exp: &str) -> Option<(Score, Design)> {
    let text = fs::read_to_string(LOG).ok()?;
    let mut best: Option<(Score, Design)> = None;
    for l in text.lines().skip(1) {
        let f: Vec<&str> = l.split('\t').collect();
        if f.len() != 10 || f[1] != exp || !(f[0] == "keep" || f[0] == "base") {
            continue;
        }
        let n = |i: usize| f[i].parse::<usize>().ok();
        let b = |i| pherohash::eco::Bound {
            lo: n(i).unwrap(),
            hi: n(i + 1).unwrap(),
        };
        let s = Score {
            rounds: n(2)?,
            diff: b(3),
            lin: b(5),
            diff3: n(7)?,
            lin3: n(8)?,
        };
        if best.as_ref().is_none_or(|(bs, _)| s.better_than(bs)) {
            best = Some((s, Design::decode(f[9])?));
        }
    }
    best
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let design = |i: usize| {
        args.get(i)
            .map_or_else(Design::pherohash, |s| Design::decode(s).expect("design"))
    };
    match args.first().map(String::as_str) {
        Some("bound") => {
            let n: usize = args[1].parse().unwrap();
            let d = design(2);
            d.check().unwrap();
            for kind in [Kind::Differential, Kind::Linear] {
                let t = Instant::now();
                let b = min_active(&d, n, 0, kind, timeout());
                println!(
                    "{kind:?} {n} rounds: proven >= {} bits (trail of {}) {:.1}s",
                    b.lo,
                    b.hi,
                    t.elapsed().as_secs_f64()
                );
            }
        }
        Some("windows") => {
            // Proven bounds on every window up to ROUNDS, each pruned by the
            // shorter ones; JOBS solver calls at once per kind.
            let n: usize = args[1].parse().unwrap();
            let kind = match args[2].as_str() {
                "diff" => Kind::Differential,
                "lin" => Kind::Linear,
                k => panic!("kind {k}"),
            };
            let d = design(3);
            d.check().unwrap();
            let jobs = env::var("ECO_JOBS").ok().and_then(|j| j.parse().ok()).unwrap_or(5);
            let t = Instant::now();
            window_bounds(&d, n, kind, timeout(), jobs, &known(), &mut |m, b| {
                let hi = if b.hi == usize::MAX { "?".to_string() } else { b.hi.to_string() };
                println!("{kind:?} {m} rounds: proven >= {} bits (trail of {hi}) {:.1}s", b.lo, t.elapsed().as_secs_f64());
            });
        }
        Some("prove") => {
            // One solver call: is every ROUNDS-round trail at least W bits?
            let n: usize = args[1].parse().unwrap();
            let kind = kind_of(&args[2]);
            let w: usize = args[3].parse().unwrap();
            let d = design(4);
            d.check().unwrap();
            let t = Instant::now();
            let jobs: usize = env::var("ECO_JOBS").ok().and_then(|j| j.parse().ok()).unwrap_or(1);
            let (r, found) = if jobs > 1 {
                pherohash::eco::at_least_cubes(&d, n, 0, kind, w, &known(), timeout(), jobs, &|c, r, s| {
                    if s > 30.0 || r != Some(true) {
                        eprintln!("  cube {c:?}: {r:?} {s:.1}s");
                    }
                })
            } else {
                pherohash::eco::at_least(&d, n, 0, kind, w, &known(), timeout())
            };
            if let Some(c) = found {
                println!("trail of {c} bits found");
            }
            let what = match r {
                Some(true) => "PROVEN",
                Some(false) => "lighter trail exists",
                None => "timeout",
            };
            println!("{kind:?} {n} rounds >= {w} bits: {what} {:.1}s", t.elapsed().as_secs_f64());
        }
        Some("period") => {
            // Start rounds a trail can begin on: drifts repeat after this.
            println!("{}", design(1).period());
        }
        Some("degree") => {
            // Proven algebraic-degree upper bounds per round, every start
            // round of the period: ROUNDS [DESIGN].
            let rounds: usize = args[1].parse().unwrap();
            let d = design(2);
            d.check().unwrap();
            for r0 in 0..d.period() {
                let b = d.degree_bounds(r0, rounds);
                let first = b.iter().position(|&(lo, _)| lo >= 128).map(|i| i + 1);
                println!("start {r0}: lowest bound per round {:?}; every bit >= 128 from round {first:?}", b.iter().map(|x| x.0).collect::<Vec<_>>());
            }
        }
        Some("kappa") => {
            // Exact difference and correlation tables of κ on an 8-cell ring.
            let k = |x: u64| pherohash::kappa_ring(x, 8);
            let (mut best_dp, mut fan_min, mut fan_max, mut sum_sq_max) = (0u32, 256usize, 0usize, 0f64);
            for a in 1..256u64 {
                let mut row = [0u32; 256];
                for x in 0..256u64 {
                    row[(k(x) ^ k(x ^ a)) as usize] += 1;
                }
                let fan = row.iter().filter(|&&c| c > 0).count();
                best_dp = best_dp.max(*row.iter().max().unwrap());
                fan_min = fan_min.min(fan);
                fan_max = fan_max.max(fan);
                sum_sq_max = sum_sq_max.max(row.iter().map(|&c| (c as f64 / 256.0).powi(2)).sum());
            }
            let mut best_lin = 0i32;
            for a in 1..256u64 {
                for b in 1..256u64 {
                    let c: i32 = (0..256u64).map(|x| 1 - 2 * (((a & x) ^ (b & k(x))).count_ones() as i32 & 1)).sum();
                    best_lin = best_lin.max(c.abs());
                }
            }
            // Cluster-aware 2-round bounds (hunt-free designs). DP(A->B) over
            // kappa, linear layer, kappa is sum_e x(e) y(e); Cauchy-Schwarz gives
            // DP^2 <= (prod_i sum_e p(a_i->e)^2) (prod_j sum_a p(a->b_j)^2).
            let mut ddt = vec![[0f64; 256]; 256];
            let mut cor = vec![[0f64; 256]; 256];
            for a in 1..256usize {
                for x in 0..256u64 {
                    ddt[a][(k(x) ^ k(x ^ a as u64)) as usize] += 1.0 / 256.0;
                }
                for b in 1..256usize {
                    cor[a][b] = (0..256u64).map(|x| 1 - 2 * (((a as u64 & x) ^ (b as u64 & k(x))).count_ones() as i32 & 1)).sum::<i32>() as f64 / 256.0;
                }
            }
            let mx = |f: &dyn Fn(usize) -> f64| (1..256).map(f).fold(0f64, f64::max);
            let d_row = mx(&|a| (1..256).map(|e| ddt[a][e].powi(2)).sum());
            let d_col = mx(&|b| (1..256).map(|a| ddt[a][b].powi(2)).sum());
            let l_row = mx(&|a| (1..256).map(|b| cor[a][b].powi(4)).sum());
            let l_col = mx(&|b| (1..256).map(|a| cor[a][b].powi(4)).sum());
            let wd = -0.5 * d_row.max(d_col).log2();
            let wl = -0.5 * l_row.max(l_col).log2();
            println!("cluster-aware weight per active cell over 2 rounds: differential {wd:.3} bits (row {d_row:.4}, col {d_col:.4}), linear (ELP) {wl:.3} bits (row {l_row:.4}, col {l_col:.4}); single-trail model uses 2 and 2");
            println!("max DP {}/256 = 2^-{:.3}; outputs per input difference {fan_min}..={fan_max}; max sum p^2 {sum_sq_max:.4}; max |correlation| {best_lin}/256 = 2^-{:.3}", best_dp, (256.0 / best_dp as f64).log2(), (256.0 / best_lin as f64).log2());
        }
        Some("symmetry") => {
            // Translation symmetry: without constants every step commutes with
            // moving all cells by m (checked on random states). Which of the
            // nonzero translations do the round constants of round r break?
            let d = design(1);
            d.check().unwrap();
            let mut seed = 0x9e37_79b9_7f4a_7c15u64;
            let mut trans = Vec::new();
            for c in 1..d.geo.cells() as i32 {
                trans.push([c % 4, c / 4]);
            }
            let mut commute = 0;
            for &m in &trans {
                let x: pherohash::eco::State = core::array::from_fn(|_| pherohash::eco::next_rand(&mut seed) as u16);
                let tx: pherohash::eco::State = core::array::from_fn(|i| d.geo.mv(x[i], &m));
                // Pheromone layer only (κ acts on columns, so it also commutes with moves
                // only when a column maps to a column, which is the case here by layout).
                let (mut a, mut b) = (x, tx);
                d.pheromone(&mut a, 0);
                d.pheromone(&mut b, 0);
                let ta: pherohash::eco::State = core::array::from_fn(|i| d.geo.mv(a[i], &m));
                commute += (ta == b) as usize;
            }
            println!("pheromone layer commutes with {commute} of {} translations (round 0: the layer is translation-equivariant)", trans.len());
            let mut worst = 0;
            for r in 0..pherohash::ROUNDS {
                let kept = trans.iter().filter(|m| (0..8).all(|i| { let c = pherohash::RC[r][i]; d.geo.mv(c, m) == c })).count();
                worst = worst.max(kept);
            }
            println!("round constants left unchanged by a nonzero translation, any round: {worst} of {} (0 = constants break every translation in every round)", trans.len());
        }
        Some("cnf") => {
            // The CNF `cert` would write, without solving: ROUNDS diff|lin W [DESIGN].
            let n: usize = args[1].parse().unwrap();
            let kind = kind_of(&args[2]);
            let w: usize = args[3].parse().unwrap();
            let d = design(4);
            let start: usize = env::var("ECO_START").map(|s| s.parse().expect("ECO_START")).unwrap_or(0);
            print!("{}", pherohash::eco::cnf_text(&d, n, start, kind, w));
        }
        Some("cert") => {
            // CNF and LRAT proof that every ROUNDS-round trail weighs at
            // least W bits, written to STEM.cnf and STEM.lrat.
            let n: usize = args[1].parse().unwrap();
            let kind = kind_of(&args[2]);
            let w: usize = args[3].parse().unwrap();
            // ECO_START: start round in the period (default 0).
            let stem = &args[4];
            let d = design(5);
            d.check().unwrap();
            let start: usize = env::var("ECO_START").map(|s| s.parse().expect("ECO_START")).unwrap_or(0);
            assert!(start < d.period(), "ECO_START must be below the period {}", d.period());
            let t = Instant::now();
            let ok = pherohash::eco::certify(&d, n, start, kind, w, stem);
            println!("{kind:?} {n} rounds start {start} >= {w} bits: {} {:.1}s", if ok { "UNSAT, proof written" } else { "not UNSAT" }, t.elapsed().as_secs_f64());
        }
        Some("score") => {
            let d = design(1);
            d.check().unwrap();
            let s = score(&d, timeout(), filter());
            println!("rounds {} diff {:?} lin {:?} 3-round found diff {} lin {}", s.rounds, s.diff, s.lin, s.diff3, s.lin3);
        }
        Some("climb") => {
            let exp = "4x4".to_string();
            let iters: usize = args[1].parse().unwrap();
            let mut seed: u64 = args[2].parse::<u64>().unwrap().wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
            if !std::path::Path::new(LOG).exists() {
                fs::write(LOG, "kind\texp\trounds\tdiff_lo\tdiff_hi\tlin_lo\tlin_hi\tdiff3_found\tlin3_found\tdesign\n").unwrap();
            }
            let mut log = fs::OpenOptions::new().append(true).open(LOG).unwrap();
            let (mut best_s, mut best) = match best_logged(&exp) {
                Some(b) => b,
                None => {
                    let d = Design::random(&mut seed);
                    let s = score(&d, timeout(), filter());
                    log.write_all(line("base", &exp, &s, &d).as_bytes()).unwrap();
                    (s, d)
                }
            };
            println!(
                "start: rounds {} diff {:?} lin {:?}",
                best_s.rounds, best_s.diff, best_s.lin
            );
            const BATCH: usize = 4;
            for it in 0..iters {
                let cands: Vec<Design> = (0..BATCH)
                    .map(|_| {
                        let mut c = best.mutate(&mut seed);
                        if pherohash::eco::next_rand(&mut seed) % 2 == 0 {
                            c = c.mutate(&mut seed);
                        }
                        c
                    })
                    .collect();
                let scores: Vec<Score> = std::thread::scope(|s| {
                    let hs: Vec<_> = cands
                        .iter()
                        .map(|c| s.spawn(|| score(c, timeout(), filter())))
                        .collect();
                    hs.into_iter().map(|h| h.join().unwrap()).collect()
                });
                let mut kept = false;
                for (c, s) in cands.iter().zip(&scores) {
                    let pass = s.passes(&best_s);
                    let keep = pass && s.better_than(&best_s);
                    let kind = if keep { "keep" } else if pass { "drop" } else { "fail3" };
                    log.write_all(line(kind, &exp, s, c).as_bytes())
                        .unwrap();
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
        _ => eprintln!("usage: eco bound ROUNDS [DESIGN] | score [DESIGN] | climb ITERS SEED (see the file header)"),
    }
}
