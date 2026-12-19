//! Proven trail bounds for ecosystem designs (`src/eco.rs`) and the climb.
//!
//! ```text
//! cargo run --release --example eco -- bound ROUNDS [DESIGN]     # default v0
//! cargo run --release --example eco -- windows ROUNDS diff|lin [DESIGN]  # pruned, parallel
//! cargo run --release --example eco -- prove ROUNDS diff|lin W [DESIGN]  # one call, ECO_KNOWN=2,18
//! cargo run --release --example eco -- cert ROUNDS diff|lin W STEM [DESIGN]  # LRAT, ECO_START=S
//! cargo run --release --example eco -- cnf ROUNDS diff|lin W [DESIGN]  # stdout, no solving
//! cargo run --release --example eco -- cubes ROUNDS diff|lin W DIR [DESIGN]  # per-cube LRAT, ECO_KNOWN
//! cargo run --release --example eco -- period [DESIGN]           # start rounds to certify
//! cargo run --release --example eco -- score [DESIGN]
//! cargo run --release --example eco -- climb EXP ITERS SEED      # appends to ../hillclimb/eco.tsv
//! ```
//!
//! EXP: `ring` (v0's space), `ants` (+ moving ants), `predators`
//! (+ hunts), `ants+predators`, or a geometry such as `8x8`, `4x4x4`
//! (everything allowed). The climb starts from the best logged design of
//! that experiment, else from v0 (ring) or a random design.

use pherohash::eco::{Design, Freedoms, Geo, Kind, Score, min_active, score, window_bounds};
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
        // Lines before the 3-round filter (8 fields) are not comparable.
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
            .map_or_else(Design::v0, |s| Design::decode(s).expect("design"))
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
            let kind = if args[2] == "lin" { Kind::Linear } else { Kind::Differential };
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
        Some("lin3") => {
            // Designs without hunts: a 3-round linear trail is fixed by
            // the middle round. Its masks a1 give the first round's cells
            // (κ outputs L^T a1); κ outputs e1 on the same cells give the
            // last round's (L^-T e1). Exhaustive over middle rounds with
            // up to MAX active cells (up to translation).
            let max: usize = args[1].parse().unwrap();
            let d = design(2);
            d.check().unwrap();
            assert!(d.hunts.is_empty() && d.period() == 1, "needs a linear pheromone");
            let unit = |k: usize| {
                let mut e = [0u64; 8];
                e[k / 64] = 1 << (k % 64);
                e
            };
            let mut fwd = vec![[0u64; 8]; 512];
            for k in 0..512 {
                let mut e = unit(k);
                d.pheromone(&mut e, 0);
                fwd[k] = e;
            }
            // tr[k] = L^T e_k: bit o of row k of the transpose = bit k of L e_o.
            let tr: Vec<[u64; 8]> = (0..512)
                .map(|k| {
                    let mut y = [0u64; 8];
                    for o in 0..512 {
                        if (fwd[o][k / 64] >> (k % 64)) & 1 == 1 {
                            y[o / 64] |= 1 << (o % 64);
                        }
                    }
                    y
                })
                .collect();
            // L^-T = (L^-1)^T: L^-1 e_k by Gauss on columns of L.
            let inv_tr = {
                // Solve L^T x = e_k for every k: Gauss-Jordan on [tr-matrix | I].
                let mut rows: Vec<([u64; 8], [u64; 8])> = (0..512).map(|k| (tr[k], unit(k))).collect();
                // rows[k] holds L^T e_k (a column of L^T); find x with
                // sum x_k L^T e_k = e_j for every j.
                let mut piv: Vec<Option<usize>> = vec![None; 512];
                let mut basis: Vec<([u64; 8], [u64; 8])> = Vec::new();
                for (v, c) in rows.drain(..) {
                    let (mut v, mut c) = (v, c);
                    for (b, (bv, bc)) in basis.iter().enumerate() {
                        let p = piv[b].unwrap();
                        if (v[p / 64] >> (p % 64)) & 1 == 1 {
                            for i in 0..8 {
                                v[i] ^= bv[i];
                                c[i] ^= bc[i];
                            }
                        }
                    }
                    let p = (0..512).find(|&p| (v[p / 64] >> (p % 64)) & 1 == 1).expect("invertible");
                    for (b, (bv, bc)) in basis.iter_mut().enumerate() {
                        let _ = b;
                        if (bv[p / 64] >> (p % 64)) & 1 == 1 {
                            for i in 0..8 {
                                bv[i] ^= v[i];
                                bc[i] ^= c[i];
                            }
                        }
                    }
                    piv[basis.len()] = Some(p);
                    basis.push((v, c));
                }
                let mut out = vec![[0u64; 8]; 512];
                for (b, (_, c)) in basis.iter().enumerate() {
                    // basis vector = unit(piv[b]) = L^T c, so L^-T e_p = c.
                    out[piv[b].unwrap()] = *c;
                }
                out
            };
            // Check: L^T (L^-T e_k) = e_k.
            for k in (0..512).step_by(37) {
                let mut y = [0u64; 8];
                for o in 0..512 {
                    if (inv_tr[k][o / 64] >> (o % 64)) & 1 == 1 {
                        for i in 0..8 {
                            y[i] ^= tr[o][i];
                        }
                    }
                }
                assert_eq!(y, unit(k), "inverse transpose");
            }
            let cells = |x: &[u64; 8]| x.iter().fold(0, |a, r| a | r).count_ones() as usize;
            // Best value for a set of cells under map m.
            let best = |m: &Vec<[u64; 8]>, set: &[usize]| -> (usize, Vec<u8>) {
                let n = set.len();
                let mut bestc = (usize::MAX, vec![]);
                let mut vals = vec![1u8; n];
                loop {
                    let mut y = [0u64; 8];
                    for (j, &c) in set.iter().enumerate() {
                        for r in 0..8 {
                            if (vals[j] >> r) & 1 == 1 {
                                let u = &m[r * 64 + c];
                                for i in 0..8 {
                                    y[i] ^= u[i];
                                }
                            }
                        }
                    }
                    let w = cells(&y);
                    if w < bestc.0 {
                        bestc = (w, vals.clone());
                    }
                    let mut j = 0;
                    loop {
                        if j == n {
                            return bestc;
                        }
                        if vals[j] == 255 {
                            vals[j] = 1;
                            j += 1;
                        } else {
                            vals[j] += 1;
                            break;
                        }
                    }
                }
            };
            let mut overall = usize::MAX;
            let mut sets: Vec<Vec<usize>> = vec![vec![0]];
            for size in 1..=max {
                if size > 1 {
                    sets = sets
                        .iter()
                        .flat_map(|s| (s.last().unwrap() + 1..64).map(move |c| [s.clone(), vec![c]].concat()))
                        .collect();
                }
                let mut low = usize::MAX;
                for s in &sets {
                    let (a0, _) = best(&tr, s);
                    let (a2, _) = best(&inv_tr, s);
                    let w = 2 * (a0 + s.len() + a2);
                    if w < low {
                        low = w;
                        println!("  middle {s:?}: first {a0} cells, last {a2} cells, {w} bits");
                    }
                }
                overall = overall.min(low);
                println!("middle round with {size} active cells: lightest {low} bits (overall {overall})");
            }
        }
        Some("lin3bound") => {
            // Proven 3-round linear bound for a hunt-free design:
            // min over s of 2 (s + F(s) + G(s)), F and G one layer each.
            let target: usize = args[1].parse().unwrap();
            let d = design(2);
            d.check().unwrap();
            let mut lowest = usize::MAX;
            for s in 1..=target / 2 {
                let (f, g) = std::thread::scope(|sc| {
                    let a = sc.spawn(|| pherohash::eco::one_layer_min(&d, s, true, 1, timeout()));
                    let b = sc.spawn(|| pherohash::eco::one_layer_min(&d, s, false, 1, timeout()));
                    (a.join().unwrap(), b.join().unwrap())
                });
                let w = 2 * (s + f.lo + g.lo);
                lowest = lowest.min(w);
                println!("s={s}: F >= {} (min {:?}), G >= {} (min {:?}): >= {w} bits", f.lo, (f.hi != usize::MAX).then_some(f.hi), g.lo, (g.hi != usize::MAX).then_some(g.hi));
                if 2 * s >= lowest {
                    break;
                }
            }
            println!("3-round linear: proven >= {lowest} bits");
        }
        Some("lin3prove") => {
            // Prove every 3-round linear trail of a hunt-free design weighs
            // at least W: for every middle size s, s + F(s) + G(s) >= W/2,
            // F >= 1 and G >= 1 always. One call per s, JOBS at a time.
            let w: usize = args[1].parse().unwrap();
            let need = w.div_ceil(2);
            let d = design(2);
            d.check().unwrap();
            let jobs: usize = env::var("ECO_JOBS").ok().and_then(|j| j.parse().ok()).unwrap_or(10);
            let next = std::sync::atomic::AtomicUsize::new(1);
            let ok = std::sync::atomic::AtomicBool::new(true);
            let t = Instant::now();
            std::thread::scope(|sc| {
                for _ in 0..jobs {
                    sc.spawn(|| loop {
                        let s = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                        if s + 2 > need {
                            break;
                        }
                        // G >= need - s - 1 with F >= 1; else F >= 2 and G >= need - s - 2, ...
                        let mut done = None;
                        for fl in 1..need - s {
                            let gl = need - s - fl;
                            let f_ok = fl == 1 || pherohash::eco::one_layer_at_least(&d, s, true, fl, timeout()) == Some(true);
                            if !f_ok {
                                break;
                            }
                            if pherohash::eco::one_layer_at_least(&d, s, false, gl, timeout()) == Some(true) {
                                done = Some((fl, gl));
                                break;
                            }
                        }
                        match done {
                            Some((fl, gl)) => println!("s={s}: F >= {fl}, G >= {gl}: proven ({:.0}s)", t.elapsed().as_secs_f64()),
                            None => {
                                ok.store(false, std::sync::atomic::Ordering::SeqCst);
                                println!("s={s}: NOT proven ({:.0}s)", t.elapsed().as_secs_f64());
                            }
                        }
                    });
                }
            });
            let ok = ok.load(std::sync::atomic::Ordering::SeqCst);
            println!("3-round linear >= {w} bits: {}", if ok { "PROVEN" } else { "not proven" });
        }
        Some("period") => {
            // Start rounds a trail can begin on: drifts repeat after this.
            println!("{}", design(1).period());
        }
        Some("cubes") => {
            // One CNF and LRAT proof per cube: ROUNDS diff|lin W DIR [DESIGN].
            // ECO_KNOWN=2,TWO (proven window bounds), ECO_JOBS, ECO_START.
            let n: usize = args[1].parse().unwrap();
            let kind = if args[2] == "lin" { Kind::Linear } else { Kind::Differential };
            let w: usize = args[3].parse().unwrap();
            let dir = &args[4];
            let d = design(5);
            d.check().unwrap();
            let start: usize = env::var("ECO_START").map(|s| s.parse().expect("ECO_START")).unwrap_or(0);
            let jobs: usize = env::var("ECO_JOBS").ok().and_then(|j| j.parse().ok()).unwrap_or(4);
            fs::create_dir_all(dir).unwrap();
            let t = Instant::now();
            let (total, bad) = pherohash::eco::certify_cubes(&d, n, start, kind, w, &known(), dir, jobs);
            println!("{kind:?} {n} rounds start {start} >= {w}: {total} cubes, {} not UNSAT {:?} {:.1}s", bad.len(), bad, t.elapsed().as_secs_f64());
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
            for c in 1..d.geo.cells() {
                let mut m = [0i32; 3];
                let (mut rest, mut dim) = (c as u32, 0);
                for (i, &n) in d.geo.dims.iter().enumerate() {
                    m[i] = (rest % n) as i32;
                    rest /= n;
                    dim = i;
                }
                let _ = dim;
                trans.push(m);
            }
            let mut commute = 0;
            for &m in &trans {
                let x: pherohash::eco::State = core::array::from_fn(|_| pherohash::eco::next_rand(&mut seed));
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
            for r in 0..pherohash::eco::RC_ROUNDS {
                let kept = trans.iter().filter(|m| (0..8).all(|i| { let c = pherohash::eco::RC[r][i] & d.geo.mask(); d.geo.mv(c, m) == c })).count();
                worst = worst.max(kept);
            }
            println!("round constants left unchanged by a nonzero translation, any round: {worst} of {} (0 = constants break every translation in every round)", trans.len());
        }
        Some("cnf") => {
            // The CNF `cert` would write, without solving: ROUNDS diff|lin W [DESIGN].
            let n: usize = args[1].parse().unwrap();
            let kind = if args[2] == "lin" { Kind::Linear } else { Kind::Differential };
            let w: usize = args[3].parse().unwrap();
            let d = design(4);
            let start: usize = env::var("ECO_START").map(|s| s.parse().expect("ECO_START")).unwrap_or(0);
            print!("{}", pherohash::eco::cnf_text(&d, n, start, kind, w));
        }
        Some("cert") => {
            // CNF and LRAT proof that every ROUNDS-round trail weighs at
            // least W bits, written to STEM.cnf and STEM.lrat.
            let n: usize = args[1].parse().unwrap();
            let kind = if args[2] == "lin" { Kind::Linear } else { Kind::Differential };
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
            let exp = args[1].clone();
            let iters: usize = args[2].parse().unwrap();
            let mut seed: u64 = args[3]
                .parse::<u64>()
                .unwrap()
                .wrapping_mul(0x9E37_79B9_7F4A_7C15)
                | 1;
            let (fr, geo) = match exp.as_str() {
                "ring" => (
                    Freedoms {
                        ants: false,
                        predators: false,
                    },
                    None,
                ),
                "ants" => (
                    Freedoms {
                        ants: true,
                        predators: false,
                    },
                    None,
                ),
                "predators" => (
                    Freedoms {
                        ants: false,
                        predators: true,
                    },
                    None,
                ),
                "ants+predators" => (
                    Freedoms {
                        ants: true,
                        predators: true,
                    },
                    None,
                ),
                g => (
                    Freedoms {
                        ants: true,
                        predators: true,
                    },
                    Some(Geo::parse(g).expect("experiment")),
                ),
            };
            if !std::path::Path::new(LOG).exists() {
                fs::write(
                    LOG,
                    "kind\texp\trounds\tdiff_lo\tdiff_hi\tlin_lo\tlin_hi\tdesign\n",
                )
                .unwrap();
            }
            let mut log = fs::OpenOptions::new().append(true).open(LOG).unwrap();
            // The filter's reference: v0 scored the same way, logged once.
            let base = match best_logged("v0") {
                Some((s, _)) => s,
                None => {
                    let s = score(&Design::v0(), timeout(), filter());
                    log.write_all(line("base", "v0", &s, &Design::v0()).as_bytes()).unwrap();
                    s
                }
            };
            println!("filter: 3-round found diff >= {}, lin >= {}", base.diff3, base.lin3);
            let (mut best_s, mut best) = match best_logged(&exp) {
                Some(b) => b,
                None => {
                    let d = geo
                        .clone()
                        .map_or_else(Design::v0, |g| Design::random(g, &mut seed));
                    let s = score(&d, timeout(), filter());
                    log.write_all(line("base", &exp, &s, &d).as_bytes())
                        .unwrap();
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
                        let mut c = best.mutate(fr, &mut seed);
                        if pherohash::eco::next_rand(&mut seed) % 2 == 0 {
                            c = c.mutate(fr, &mut seed);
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
                    let pass = s.passes(&base, &best_s);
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
        _ => eprintln!("usage: eco bound ROUNDS [DESIGN] | score [DESIGN] | climb EXP ITERS SEED"),
    }
}
