//! Direct attacks on reduced-round PH-32.unconfirmed: rounds `0..n-1` of the
//! real permutation, same constants. **Every number printed is evidence,
//! never proof**, and holds for PH-32.unconfirmed only.
//!
//! ```text
//! cargo run --release --example attack -- avalanche [LOG2_SAMPLES=16]
//! cargo run --release --example attack -- trail ROUNDS [LOG2_SAMPLES] [EXTRA_K=1] [PER_K] [SLACK] [SECONDS=600]
//! cargo run --release --example attack -- scan [LOG2_SAMPLES=20]     # 2-round differentials, no model
//! cargo run --release --example attack -- zerosum [MAX_DIM=24] [TRIALS=8]
//! cargo run --release --example attack -- preimage [SECONDS=600] [FIRST_ROUNDS=1]
//! cargo run --release --example attack -- collision [SECONDS=600] [FIRST_ROUNDS=1]
//! ```
//!
//! `trail 3` takes about an hour (solver calls of up to SECONDS each); the
//! others take seconds to minutes, the SAT attacks up to SECONDS per call.
//!
//! `ATTACK_THREADS` (default 3) is the number of threads used.
//! `ATTACK_KAPPA=gates` makes the SAT attacks encode κ as gates instead of
//! its truth table; `ATTACK_UNKNOWN=BITS` starts `preimage` at fewer unknown bits.

use pherohash::attack::*;
use pherohash::eco::{Design, Kind, Trail, find_trail};
use pherohash::{RATE, ROWS, State, react, round};
use std::collections::HashMap;
use std::{env, time::Instant};

const NAME: &str = pherohash::NAME;

fn threads() -> usize {
    env::var("ATTACK_THREADS").ok().and_then(|t| t.parse().ok()).unwrap_or(3)
}

/// Run `f(thread index)` on every thread and collect the results.
fn par<T: Send>(f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads()).map(|t| s.spawn({ let f = &f; move || f(t) })).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    })
}

fn arg<T: std::str::FromStr>(i: usize, default: T) -> T {
    env::args().nth(i + 1).and_then(|a| a.parse().ok()).unwrap_or(default)
}

fn hex(s: &State) -> String {
    s.iter().map(|w| format!("{w:04x}")).collect::<Vec<_>>().join(" ")
}

fn xor(a: &State, b: &State) -> State {
    core::array::from_fn(|i| a[i] ^ b[i])
}

fn log2(p: f64) -> String {
    if p > 0.0 { format!("2^{:.2}", p.log2()) } else { "0".into() }
}

// ---------------------------------------------------------------------------
// 1. Avalanche
// ---------------------------------------------------------------------------

fn avalanche() {
    let lg: u32 = arg(1, 16);
    let samples = 1u64 << lg;
    println!("# avalanche, {NAME}, rounds 0..n-1: flip one input bit of a random state, {samples} states per input bit. Evidence, not proof.");
    println!("# p = flip probability of one output bit for one input bit (128 x 128 pairs per n); noise: sigma = {:.5}", 0.5 / (samples as f64).sqrt());
    println!("rounds  mean_p   min_p    max_p    worst|p-1/2|  pairs_never_flipped  mean_flipped_bits");
    let (mut full, mut flat) = (None, None);
    let sigma = 0.5 / (samples as f64).sqrt();
    for n in 1..=8usize {
        let parts = par(|t| {
            let mut count = vec![0u32; 128 * 128];
            let mut seed = 0x1234_5678_9abc_def1u64 ^ ((n as u64) << 32) ^ ((t as u64 + 1) << 48);
            for j in (0..128).filter(|j| j % threads() == t) {
                for _ in 0..samples {
                    let x = rand_state(&mut seed);
                    let mut y = x;
                    y[j / 16] ^= 1 << (j % 16);
                    let (mut a, mut b) = (x, y);
                    permute_n(&mut a, n);
                    permute_n(&mut b, n);
                    for i in 0..ROWS {
                        let mut d = a[i] ^ b[i];
                        while d != 0 {
                            count[j * 128 + i * 16 + d.trailing_zeros() as usize] += 1;
                            d &= d - 1;
                        }
                    }
                }
            }
            count
        });
        let mut count = vec![0u32; 128 * 128];
        for p in &parts {
            for (c, x) in count.iter_mut().zip(p) {
                *c += x;
            }
        }
        let p: Vec<f64> = count.iter().map(|&c| c as f64 / samples as f64).collect();
        let mean = p.iter().sum::<f64>() / p.len() as f64;
        let (min, max) = (p.iter().cloned().fold(1.0, f64::min), p.iter().cloned().fold(0.0, f64::max));
        let worst = p.iter().map(|x| (x - 0.5).abs()).fold(0.0, f64::max);
        let never = count.iter().filter(|&&c| c == 0).count();
        println!("{n:6}  {mean:.5}  {min:.5}  {max:.5}  {worst:.5}       {never:6}               {:.2}", mean * 128.0);
        if never == 0 && full.is_none() {
            full = Some(n);
        }
        // 16384 pairs: the largest of that many deviations is below 5 sigma
        // (probability about 1 - 0.01) when every p is 1/2.
        if worst < 5.0 * sigma && flat.is_none() {
            flat = Some(n);
        }
    }
    println!("first n at which every output bit was seen to depend on every input bit: {full:?} (evidence: a flip seen is a dependence; none seen in {samples} samples is not independence)");
    println!("first n at which every flip probability is within 5 sigma of 1/2: {flat:?} (evidence)");
}

// ---------------------------------------------------------------------------
// 2. The trail model against the real rounds
// ---------------------------------------------------------------------------

/// The weights of one trail in the real rounds.
struct Real {
    /// -log2 of the exact κ probabilities of the rounds before the last.
    kappa: f64,
    /// -log2 of the sampled hunt probabilities, given the κ transitions.
    hunts: f64,
    /// -log2 of the best κ transition of the last round, and its output.
    last: f64,
    out: State,
}

impl Real {
    fn total(&self) -> f64 {
        self.kappa + self.hunts + self.last
    }
}

/// For each active cell of `a`, the values on which κ turns the cell's
/// difference in `a` into the one in `e`.
fn conforming(a: &State, e: &State) -> Vec<(usize, Vec<usize>)> {
    let kappa: Vec<usize> = (0..256u64).map(|x| pherohash::kappa_ring(x, 8) as usize).collect();
    (0..CELLS)
        .filter(|&c| cell(a, c) != 0)
        .map(|c| (c, (0..256).filter(|&x| kappa[x] ^ kappa[x ^ cell(a, c)] == cell(e, c)).collect()))
        .collect()
}

/// A random state whose cells listed in `good` take one of their values.
fn rand_conforming(seed: &mut u64, good: &[(usize, Vec<usize>)]) -> State {
    let mut x = rand_state(seed);
    for (c, values) in good {
        let v = values[(rand(seed) % values.len() as u64) as usize];
        for i in 0..ROWS {
            x[i] = (x[i] & !(1 << c)) | ((((v >> i) & 1) as u16) << c);
        }
    }
    x
}

/// Probability that hunt, leak and spread of round `r` turn difference `e`
/// into `next`, given that κ turned difference `a` into `e`: the active
/// cells take only values on which κ makes that transition (uniformly; the
/// other cells are random), `2^lg` samples. Conditioning matters because a
/// hunt reads the values κ leaves in the active cells.
fn hunts_given_kappa(a: &State, e: &State, next: &State, r: usize, lg: u32) -> f64 {
    let good = conforming(a, e);
    let per = (1u64 << lg) / threads() as u64;
    let hits: u64 = par(|t| {
        let mut seed = 0x51ed_270b_9f3a_c2d1u64 ^ ((t as u64 + 1) << 40) ^ r as u64;
        let mut hits = 0u64;
        for _ in 0..per {
            let x = rand_conforming(&mut seed, &good);
            let (mut p, mut q) = (x, xor(&x, a));
            react(&mut p);
            react(&mut q);
            debug_assert_eq!(xor(&p, &q), *e);
            pheromone(&mut p, r);
            pheromone(&mut q, r);
            hits += (xor(&p, &q) == *next) as u64;
        }
        hits
    })
    .iter()
    .sum();
    hits as f64 / (per * threads() as u64) as f64
}

fn real_weight(t: &Trail, ddt: &[[u16; 256]]) -> Real {
    let n = t.a.len();
    let (mut kappa, mut hunts) = (0.0, 0.0);
    for r in 0..n - 1 {
        for c in 0..CELLS {
            let (a, e) = (cell(&t.a[r], c), cell(&t.e[r], c));
            if a != 0 || e != 0 {
                kappa -= (ddt[a][e] as f64 / 256.0).log2();
            }
        }
        hunts -= hunts_given_kappa(&t.a[r], &t.e[r], &t.a[r + 1], r, 20).log2();
    }
    let (mut last, mut out) = (0.0, [0u16; ROWS]);
    for c in 0..CELLS {
        let a = cell(&t.a[n - 1], c);
        if a != 0 {
            let best = (1..256).max_by_key(|&b| ddt[a][b]).unwrap();
            last -= (ddt[a][best] as f64 / 256.0).log2();
            for i in 0..ROWS {
                out[i] |= (((best >> i) & 1) as u16) << c;
            }
        }
    }
    Real { kappa, hunts, last, out }
}

/// Clauses that keep only trails whose κ transitions `a[t] -> e[t]` are
/// possible in the real κ: every cell gets a value `x` (new variables from
/// `fresh` up) with `κ(x) ^ κ(x ^ a) == e`.
fn ddt_clauses(a: &[Vec<i32>], e: &[Vec<i32>], fresh: i32) -> Vec<Vec<i32>> {
    let mut f = Sat { vars: fresh as u32 - 1, clauses: Vec::new(), gates: false };
    for t in 0..e.len() {
        for c in 0..CELLS {
            let x: Vec<i32> = (0..ROWS).map(|_| f.var()).collect();
            let y: Vec<i32> = (0..ROWS).map(|i| f.xor(x[i], a[t][i * CELLS + c])).collect();
            for i in 0..ROWS {
                let p = f.kappa_bit(core::array::from_fn(|j| x[(i + j) % ROWS]));
                let q = f.kappa_bit(core::array::from_fn(|j| y[(i + j) % ROWS]));
                let d = f.xor(p, q);
                f.equal(d, e[t][i * CELLS + c]);
            }
        }
    }
    f.clauses
}

/// A clause that excludes the trail `t` (its κ inputs and outputs).
fn block(t: &Trail, a: &[Vec<i32>], e: &[Vec<i32>]) -> Vec<i32> {
    let mut cl = Vec::new();
    for (lits, vals) in a.iter().zip(&t.a).chain(e.iter().zip(&t.e)) {
        for (b, &l) in lits.iter().enumerate() {
            cl.push(if (vals[b / CELLS] >> (b % CELLS)) & 1 == 1 { -l } else { l });
        }
    }
    cl
}

fn show(t: &Trail) {
    for r in 0..t.a.len() {
        println!("    round {r}: kappa in  {}  ({} active cells)", hex(&t.a[r]), active(&t.a[r]).count_ones());
        if r < t.e.len() {
            println!("             kappa out {}", hex(&t.e[r]));
        }
    }
}

/// Sampled probability of the differential `input -> out` over the window
/// of `n` rounds, three ways from the same `2^lg` pairs.
struct Measured {
    pairs: f64,
    /// Pairs whose output difference is `out`.
    direct: u64,
    /// The estimate with the last κ layer exact: for each pair, the exact
    /// probability that κ turns the difference before it into `out`. Same
    /// expectation as `direct / pairs`, far less noise.
    mean: f64,
    stderr: f64,
    /// Pairs with a difference before the last κ on the same cells as `out`.
    near: u64,
    /// Pairs with exactly the trail's difference before the last κ.
    via: u64,
}

/// `first = Some((e0, a1))` samples only pairs on which the κ of round 0
/// turns `input` into `e0`, and counts only those whose difference after
/// round 0 is `a1`: the result is then the probability given that κ
/// transition (multiply by its exact probability), through `a1` only.
fn measure(input: &State, before: &State, out: &State, n: usize, lg: u32, ddt: &[[u16; 256]], first: Option<(&State, &State)>) -> Measured {
    let good = first.map(|(e0, _)| conforming(input, e0));
    let per = (1u64 << lg) / threads() as u64;
    let want = active(out);
    let cells: Vec<(usize, usize)> = (0..CELLS).filter(|c| (want >> c) & 1 == 1).map(|c| (c, cell(out, c))).collect();
    let parts = par(|t| {
        let mut seed = 0x0f1e_2d3c_4b5a_6978u64 ^ ((t as u64 + 1) << 44) ^ ((n as u64) << 8) ^ lg as u64;
        let (mut direct, mut near, mut via, mut sum, mut sq) = (0u64, 0u64, 0u64, 0f64, 0f64);
        for _ in 0..per {
            let x = match &good {
                Some(g) => rand_conforming(&mut seed, g),
                None => rand_state(&mut seed),
            };
            let (mut p, mut q) = (x, xor(&x, input));
            round(&mut p, 0);
            round(&mut q, 0);
            if first.is_some_and(|(_, a1)| xor(&p, &q) != *a1) {
                continue;
            }
            for r in 1..n - 1 {
                round(&mut p, r);
                round(&mut q, r);
            }
            let d = xor(&p, &q);
            if active(&d) == want {
                near += 1;
                via += (d == *before) as u64;
                let w: f64 = cells.iter().map(|&(c, o)| ddt[cell(&d, c)][o] as f64 / 256.0).product();
                sum += w;
                sq += w * w;
                react(&mut p);
                react(&mut q);
                direct += (xor(&p, &q) == *out) as u64;
            }
        }
        (direct, near, via, sum, sq)
    });
    let pairs = (per * threads() as u64) as f64;
    let direct = parts.iter().map(|p| p.0).sum();
    let near = parts.iter().map(|p| p.1).sum();
    let via = parts.iter().map(|p| p.2).sum();
    let (sum, sq): (f64, f64) = (parts.iter().map(|p| p.3).sum(), parts.iter().map(|p| p.4).sum());
    let mean = sum / pairs;
    Measured { pairs, direct, mean, stderr: ((sq / pairs - mean * mean).max(0.0) / pairs).sqrt(), near, via }
}

fn trail() {
    let n: usize = arg(1, 2);
    assert!((2..=3).contains(&n), "trail: 2 or 3 rounds");
    let lg: u32 = arg(2, if n == 2 { 30 } else { 32 });
    let extra_k: usize = arg(3, 1);
    let per_k: usize = arg(4, if n == 2 { 48 } else { 4 });
    let slack: usize = arg(5, if n == 2 { 2 } else { 12 });
    let limit: u32 = arg(6, 600);
    let d = Design::pherohash();
    let ddt = kappa_ddt();
    // Bounds checked in Lean (designs/ph-32-certs.tsv): every 2-round
    // differential trail of the model weighs >= 15, every 3-round one >= 26.
    let (proven, known): (usize, &[usize]) = if n == 2 { (15, &[0, 2]) } else { (26, &[0, 2, 15]) };
    println!("# model against reality, {NAME}, differential, {n} rounds starting at round 0. Evidence, not proof.");
    println!("# window: rounds 0..{} and the react of round {} (the last hunt/leak/spread is a public bijection).", n - 2, n - 1);
    println!("# proven before (Lean-checked, model): every {n}-round trail weighs >= {proven} bits.");

    // The lightest trail the model allows, as the tool finds it.
    let t0 = Instant::now();
    let mut k = proven;
    let model = loop {
        match find_trail(&d, n, 0, Kind::Differential, k, known, 900, &|_, _, _| Vec::new()) {
            Ok(Some(t)) => break Some(t),
            Ok(None) => k += 1,
            Err(()) => break None,
        }
    };
    let Some(model) = model else {
        println!("model: timeout at weight {k}");
        return;
    };
    println!("model: lightest trail weighs {} bits ({:.0}s)", model.weight, t0.elapsed().as_secs_f64());
    show(&model);
    let possible = (0..n - 1).all(|r| (0..CELLS).all(|c| ddt[cell(&model.a[r], c)][cell(&model.e[r], c)] > 0));
    println!("  its kappa transitions are {} in the real kappa", if possible { "possible" } else { "IMPOSSIBLE (the model relaxes kappa to active-in iff active-out, so this is allowed; it is not a real trail)" });

    // Trails of the model whose κ transitions are real: down from a loose
    // weight to the lightest the solver gives, then more near it.
    let mut found: Vec<(Trail, Real)> = Vec::new();
    let search = |k: usize, found: &Vec<(Trail, Real)>| {
        find_trail(&d, n, 0, Kind::Differential, k, known, limit, &|a, e, fresh| {
            let mut cl = ddt_clauses(a, e, fresh);
            cl.extend(found.iter().map(|(t, _)| block(t, a, e)));
            cl
        })
    };
    let note = |t: Trail, k: usize, secs: f64, found: &mut Vec<(Trail, Real)>| {
        let real = real_weight(&t, &ddt);
        println!(
            "  trail, model weight {} (asked <= {k}): real weight {} = kappa {:.2} + hunts {} + last kappa {:.2}; cells per round {:?} ({secs:.0}s)",
            t.weight,
            if real.total().is_finite() { format!("{:.2}", real.total()) } else { "above the sampling limit or impossible".into() },
            real.kappa,
            if real.hunts.is_finite() { format!("{:.2}", real.hunts) } else { "(no hit in 2^20 samples)".into() },
            real.last,
            t.a.iter().map(|a| active(a).count_ones()).collect::<Vec<_>>(),
        );
        found.push((t, real));
    };
    let mut k = model.weight + slack;
    let mut lightest = None;
    loop {
        let t1 = Instant::now();
        match search(k, &found) {
            Ok(Some(t)) => {
                let w = t.weight;
                note(t, k, t1.elapsed().as_secs_f64(), &mut found);
                lightest = Some(w);
                if w <= model.weight {
                    break;
                }
                k = w - 1;
            }
            Ok(None) => {
                println!("  no trail with real kappa transitions of model weight <= {k} (solver answer: evidence) ({:.0}s)", t1.elapsed().as_secs_f64());
                break;
            }
            Err(()) => {
                println!("  solver timeout at model weight <= {k} ({limit}s): lighter trails with real kappa transitions are not excluded");
                break;
            }
        }
    }
    if let Some(w) = lightest {
        for _ in 0..per_k {
            let t1 = Instant::now();
            match search(w + extra_k, &found) {
                Ok(Some(t)) => note(t, w + extra_k, t1.elapsed().as_secs_f64(), &mut found),
                _ => break,
            }
        }
    }
    if found.is_empty() {
        println!("no real trail found");
        return;
    }
    println!("{} trails with real kappa transitions enumerated (lightest model weight {}); not exhaustive.", found.len(), lightest.unwrap());
    let mut loud = false;
    for (t, real) in &found {
        if real.total() < t.weight as f64 - 0.3 {
            loud = true;
            println!("!!! MODEL OVERSTATES: a trail of model weight {} has real weight {:.2}", t.weight, real.total());
            show(t);
        }
        if real.total() < proven as f64 - 0.3 {
            println!("!!! CONTRADICTS THE PROVEN BOUND of {proven} bits");
        }
    }
    let (best, real) = found.iter().min_by(|a, b| a.1.total().total_cmp(&b.1.total())).unwrap();
    println!("best real trail found: model weight {}, real weight {:.2} bits (exact kappa probabilities times sampled hunt probabilities given kappa; rounds taken as independent)", best.weight, real.total());
    show(best);
    println!("             output    {}", hex(&real.out));

    // The differential of that trail, measured on the real rounds.
    let t2 = Instant::now();
    let m = measure(&best.a[0], &best.a[n - 1], &real.out, n, lg, &ddt, None);
    println!("differential input -> output, measured on {} random pairs ({:.0}s):", log2(m.pairs), t2.elapsed().as_secs_f64());
    println!("  pairs with the output difference: {} -> probability {}", m.direct, log2(m.direct as f64 / m.pairs));
    println!("  same with the last kappa layer exact: {} +- {} ({} pairs reached the output's cells, {} with the trail's own difference there)", log2(m.mean), log2(m.stderr), m.near, m.via);
    let mut p = m.mean;
    let mut err = m.stderr;
    if n == 3 {
        // Too rare to see directly: fix the first round to the trail's.
        let t3 = Instant::now();
        let first: f64 = (0..CELLS).map(|c| ddt[cell(&best.a[0], c)][cell(&best.e[0], c)] as f64 / 256.0).filter(|&x| x > 0.0).product();
        let c = measure(&best.a[0], &best.a[2], &real.out, n, lg, &ddt, Some((&best.e[0], &best.a[1])));
        println!("through the trail's first round only (kappa output and next difference as in the trail), {} pairs given the first kappa transition ({:.0}s):", log2(c.pairs), t3.elapsed().as_secs_f64());
        println!("  2^{:.2} (first kappa, exact) x {} +- {} = {} ({} pairs reached the output's cells, {} with the trail's own difference there)", first.log2(), log2(c.mean), log2(c.stderr), log2(first * c.mean), c.near, c.via);
        println!("  this is a lower bound on the differential probability (it leaves out every trail with another first round)");
        if m.near == 0 || first * c.mean > p {
            p = first * c.mean;
            err = first * c.stderr;
        }
    }
    if p == 0.0 {
        println!("  no pair came near: the differential probability is below about {} (evidence)", log2(1.0 / m.pairs));
    } else {
        println!("  differential probability {} against 2^-{:.2} for the single trail: factor 2^{:.2} (evidence; above 0 is clustering, below 0 is dependence between rounds)", log2(p), real.total(), p.log2() + real.total());
        println!("  against the model's 2^-{} for its lightest trail: {}", model.weight, if p - 3.0 * err > 0.5f64.powi(model.weight as i32) { "HIGHER (clustering lifts the differential above the single-trail figure; the bound is on single trails)" } else { "not higher" });
        if p - 3.0 * err > 0.5f64.powi(proven as i32) {
            println!("!!! the measured differential probability exceeds 2^-{proven}, the proven single-trail figure. Not a contradiction of the proof (it bounds single trails), but the bound does not bound differentials.");
        }
    }
    println!("model overstates a real trail: {}", if loud { "YES, see above" } else { "no (every enumerated trail weighs at least its model weight in the real rounds)" });
}

/// Two-round differentials found without the model: every one-cell input
/// difference, histogram of the output difference of the window.
fn scan() {
    let lg: u32 = arg(1, 20);
    let ddt = kappa_ddt();
    println!("# 2-round differentials by sampling alone, {NAME}: the 255 input differences in cell 0 (every one-cell difference, by translation), 2^{lg} pairs each. Evidence, not proof.");
    let t0 = Instant::now();
    let parts = par(|t| {
        let mut best: Vec<(u32, usize, State)> = Vec::new();
        let mut seed = 0x3c6e_f372_fe94_f82bu64 ^ ((t as u64 + 1) << 36);
        for a in (1..256usize).filter(|a| a % threads() == t) {
            let din: State = core::array::from_fn(|i| ((a >> i) & 1) as u16);
            let mut h: HashMap<State, u32> = HashMap::new();
            for _ in 0..1u64 << lg {
                let x = rand_state(&mut seed);
                let (mut p, mut q) = (x, xor(&x, &din));
                window(&mut p, 2);
                window(&mut q, 2);
                *h.entry(xor(&p, &q)).or_insert(0) += 1;
            }
            let (out, n) = h.iter().max_by_key(|e| *e.1).unwrap();
            best.push((*n, a, *out));
        }
        best
    });
    let mut all: Vec<_> = parts.into_iter().flatten().collect();
    all.sort_by_key(|e| std::cmp::Reverse(e.0));
    println!("best 5 of 255 ({:.0}s):", t0.elapsed().as_secs_f64());
    let mut top = 0f64;
    for &(count, a, out) in all.iter().take(5) {
        let din: State = core::array::from_fn(|i| ((a >> i) & 1) as u16);
        // The difference before the last κ is not needed here: pass zero.
        let m = measure(&din, &[0; ROWS], &out, 2, 28, &ddt, None);
        println!("  input cell value {a:#04x} -> output {}: {count} of 2^{lg} in the scan; on 2^28 fresh pairs {} hits, probability {} +- {} (evidence)", hex(&out), m.direct, log2(m.mean), log2(m.stderr));
        top = top.max(m.mean);
    }
    println!("highest probability measured: {} against the proven single-trail figure 2^-15: {}", log2(top), if top > 0.5f64.powi(15) * 1.5 { "HIGHER" } else { "not higher" });
}

// ---------------------------------------------------------------------------
// 3. Zero sums
// ---------------------------------------------------------------------------

/// Sums over the cube `base + span(bits)` placed at the input of round `b`:
/// the XOR of the states `b` rounds back (the inputs of round 0) and of the
/// states after each of `f` rounds forward.
fn cube_sums(base: State, bits: &[usize], b: usize, f: usize, inv: &Inverse) -> (State, Vec<State>) {
    let mut x = base;
    let (mut back, mut fwd) = ([0u16; ROWS], vec![[0u16; ROWS]; f]);
    for i in 0..1u64 << bits.len() {
        if i > 0 {
            let j = bits[i.trailing_zeros() as usize];
            x[j / 16] ^= 1 << (j % 16);
        }
        let mut s = x;
        for r in (0..b).rev() {
            inv.round(&mut s, r);
        }
        back = xor(&back, &s);
        let mut s = x;
        for (k, acc) in fwd.iter_mut().enumerate() {
            round(&mut s, b + k);
            *acc = xor(acc, &s);
        }
    }
    (back, fwd)
}

fn zerosum() {
    let max_dim: usize = arg(1, 24);
    let trials: usize = arg(2, 8);
    let fmax = 5;
    let inv = Inverse::new();
    println!("# zero sums, {NAME}: XOR of the states over an affine subspace (a cube of input bits, random other bits), {trials} random offsets each. Evidence, not proof.");
    println!("# 'zero bits' = state bits whose sum was 0 for every offset (a random function gives about {:.2} of 128 by chance; 128 = the whole state sums to zero).", 128.0 / (1u64 << trials) as f64);
    println!("# The cube sits at the input of round b: b rounds are inverted (back to the input of round 0), f rounds run forward; n = b + f.");
    let mut seed = 0x7f4a_7c15_9e37_79b9u64;
    // best[b][f] = (zero bits forward, zero bits backward, dim, cube)
    let mut best: Vec<Vec<(u32, u32, usize, String)>> = vec![vec![(0, 0, 0, String::new()); fmax + 1]; 3];
    for dim in [8usize, 16, 24].into_iter().filter(|&d| d <= max_dim) {
        let mut cubes: Vec<(String, Vec<usize>)> = Vec::new();
        if dim <= 16 {
            for r in 0..8 {
                cubes.push((format!("row {r}, cells 0..{}", dim - 1), (0..dim).map(|c| r * 16 + c).collect()));
            }
        }
        for r in 0..4 {
            let h = dim / 2;
            cubes.push((format!("rows {r} and {}, cells 0..{} of each", r + 4, h - 1), (0..h).flat_map(|c| [r * 16 + c, (r + 4) * 16 + c]).collect()));
        }
        let mut pick: Vec<usize> = Vec::new();
        while pick.len() < dim {
            let j = (rand(&mut seed) % 128) as usize;
            if !pick.contains(&j) {
                pick.push(j);
            }
        }
        cubes.push(("random bits".into(), pick));
        for b in 0..3usize {
            let t0 = Instant::now();
            for (name, bits) in &cubes {
                let parts = par(|t| {
                    let mut seed = 0x2545_f491_4f6c_dd1du64 ^ ((t as u64 + 1) << 52) ^ ((dim as u64) << 20) ^ b as u64;
                    let (mut zb, mut zf) = ([0xffffu16; ROWS], vec![[0xffffu16; ROWS]; fmax]);
                    for _ in (0..trials).filter(|i| i % threads() == t) {
                        let (back, fwd) = cube_sums(rand_state(&mut seed), bits, b, fmax, &inv);
                        for i in 0..ROWS {
                            zb[i] &= !back[i];
                            for k in 0..fmax {
                                zf[k][i] &= !fwd[k][i];
                            }
                        }
                    }
                    (zb, zf)
                });
                let ones = |f: &dyn Fn(usize) -> u16| (0..ROWS).map(|i| f(i).count_ones()).sum::<u32>();
                let back = ones(&|i| parts.iter().fold(0xffff, |a, p| a & p.0[i]));
                for f in 1..=fmax {
                    let fwd = ones(&|i| parts.iter().fold(0xffff, |a, p| a & p.1[f - 1][i]));
                    let e = &mut best[b][f];
                    // Rank by the weaker side: a zero sum needs both.
                    if fwd.min(back) > e.0.min(e.1) || (fwd.min(back) == e.0.min(e.1) && fwd + back > e.0 + e.1) {
                        *e = (fwd, back, dim, name.clone());
                    }
                }
            }
            eprintln!("  (dimension {dim}, b = {b}: {} cubes, {:.0}s)", cubes.len(), t0.elapsed().as_secs_f64());
        }
    }
    println!("rounds n  back b  fwd f  zero bits out  zero bits in  verdict        best cube (dimension)");
    let chance = 8; // far above the 128 / 2^trials expected by chance
    let mut reach = (0, 0);
    for n in 1..=fmax + 2 {
        for b in 0..3usize {
            if n <= b || n - b > fmax {
                continue;
            }
            let (fwd, back, dim, name) = &best[b][n - b];
            let verdict = if *fwd == 128 && *back == 128 {
                reach.0 = reach.0.max(n);
                "zero sum"
            } else if *fwd >= chance && *back >= chance {
                reach.1 = reach.1.max(n);
                "partial"
            } else {
                "none seen"
            };
            println!("{n:8}  {b:6}  {:5}  {fwd:13}  {back:12}  {verdict:13}  {name} ({dim})", n - b);
        }
    }
    println!("largest n with a full zero sum (inputs and outputs both sum to zero on all 128 bits): {} (evidence)", reach.0);
    println!("largest n with at least {chance} zero bits on both sides: {} (evidence); cubes up to dimension {max_dim}, these cube shapes only", reach.0.max(reach.1));
    println!("# with b = 0 the cube is a set of chosen inputs (rows 0 to 3 are the sponge's rate); with b > 0 it is a zero-sum partition of the permutation, found from the inside.");
}

// ---------------------------------------------------------------------------
// 4. SAT attacks on the real rounds
// ---------------------------------------------------------------------------

/// A CNF; `ATTACK_KAPPA=gates` encodes κ as gates, not its truth table.
fn sat() -> Sat {
    let mut f = Sat::new();
    f.gates = env::var("ATTACK_KAPPA").as_deref() == Ok("gates");
    f
}

/// The state after absorbing the padded message `msg` (at most 7 bytes).
fn one_block(msg: &[u8]) -> State {
    let mut b = [0u8; RATE];
    b[..msg.len()].copy_from_slice(msg);
    b[msg.len()] ^= pherohash::DOMAIN_XOF;
    b[RATE - 1] ^= 0x80;
    core::array::from_fn(|i| if i < 4 { u16::from_le_bytes([b[2 * i], b[2 * i + 1]]) } else { 0 })
}

/// Find a 7-byte message whose first 8 output bytes under `n` rounds are
/// those of a secret one, `unknown` of its 56 bits not given. Returns the
/// seconds taken if the solver answered and the answer checks.
fn preimage_once(n: usize, unknown: usize, timeout: u32, seed: &mut u64) -> Option<f64> {
    let secret: Vec<u8> = rand(seed).to_le_bytes()[..7].to_vec();
    let mut target = [0u8; 8];
    xof_n(&secret, &mut target, n);
    let start = one_block(&secret);
    let mut f = sat();
    let mut inp = Sat::constant(&start);
    for b in 0..unknown {
        inp[b] = f.var();
    }
    let out = f.permute_n(&inp, n);
    let want: State = core::array::from_fn(|i| if i < 4 { u16::from_le_bytes([target[2 * i], target[2 * i + 1]]) } else { 0 });
    f.fix(&out, &want, 0..4);
    let t = Instant::now();
    let verdict = f.solve(timeout);
    let secs = t.elapsed().as_secs_f64();
    match verdict {
        Verdict::Sat(val) => {
            let s = Sat::read(&val, &inp);
            let msg = &rate_bytes(&s)[..7];
            let mut got = [0u8; 8];
            xof_n(msg, &mut got, n);
            assert_eq!(got, target, "the solver's message does not hash to the target");
            println!("  n = {n}, {unknown} unknown message bits: SOLVED in {secs:.1}s, {} ({} variables, {} clauses)", if msg == &secret[..] { "the secret message" } else { "another preimage" }, f.vars, f.clauses.len());
            Some(secs)
        }
        Verdict::Unsat => panic!("the secret message is a solution: the encoding is wrong"),
        Verdict::Timeout => {
            println!("  n = {n}, {unknown} unknown message bits: not solved in {timeout}s");
            None
        }
    }
}

fn preimage() {
    let timeout: u32 = arg(1, 600);
    let first: usize = arg(2, 1);
    println!("# SAT preimage, {NAME} sponge with the permutation cut to n rounds: a 7-byte message (one block, 56 unknown bits) from its first 8 output bytes. Evidence, not proof.");
    println!("# Real round function in CNF, CaDiCaL bundled with Lean, 1 thread, limit {timeout}s per call. Guessing costs 2^56 hashes.");
    let mut seed = 0x0bad_5eed_1234_5678u64;
    let mut reach = first - 1;
    for n in first.. {
        let full: usize = env::var("ATTACK_UNKNOWN").ok().and_then(|u| u.parse().ok()).unwrap_or(56);
        if preimage_once(n, full, timeout, &mut seed).is_none() {
            // How much of the message can be unknown at this n?
            for unknown in [40, 32, 24, 16].into_iter().filter(|&u| u < full) {
                if preimage_once(n, unknown, timeout, &mut seed).is_some() {
                    break;
                }
            }
            break;
        }
        reach = n;
    }
    println!("largest n with the preimage found within {timeout}s, {} unknown bits: {reach} (evidence)", env::var("ATTACK_UNKNOWN").unwrap_or("56".into()));
}

fn collision() {
    let timeout: u32 = arg(1, 600);
    let first: usize = arg(2, 1);
    println!("# SAT collision in the capacity, {NAME} with the permutation cut to n rounds: two 8-byte first blocks whose states agree on rows 4 to 7 (64 bits) after n rounds. Evidence, not proof.");
    println!("# Real round function in CNF, CaDiCaL bundled with Lean, 1 thread, limit {timeout}s per call. The birthday attack costs about 2^32 permutation calls at any round count.");
    let mut reach = first - 1;
    for n in first.. {
        let mut f = sat();
        let zero = Sat::constant(&[0; ROWS]);
        let (mut a, mut b) = (zero.clone(), zero);
        for i in 0..4 * CELLS {
            a[i] = f.var();
            b[i] = f.var();
        }
        let (oa, ob) = (f.permute_n(&a, n), f.permute_n(&b, n));
        for i in 4 * CELLS..8 * CELLS {
            f.equal(oa[i], ob[i]);
        }
        let differ: Vec<i32> = (0..4 * CELLS).map(|i| f.xor(a[i], b[i])).collect();
        f.add(&differ);
        let t = Instant::now();
        let verdict = f.solve(timeout);
        let secs = t.elapsed().as_secs_f64();
        match verdict {
            Verdict::Sat(val) => {
                let (x, y) = (Sat::read(&val, &a), Sat::read(&val, &b));
                let (mut p, mut q) = (x, y);
                permute_n(&mut p, n);
                permute_n(&mut q, n);
                assert!(x != y && p[4..] == q[4..], "the solver's pair is not a capacity collision");
                // A second block that cancels the rate difference makes the
                // two 16-byte messages collide on the whole output.
                let (m1, m2): (Vec<u8>, Vec<u8>) = (
                    [rate_bytes(&x), *b"PheroHsh"].concat(),
                    [rate_bytes(&y), core::array::from_fn(|i| b"PheroHsh"[i] ^ rate_bytes(&p)[i] ^ rate_bytes(&q)[i])].concat(),
                );
                let (mut h1, mut h2) = ([0u8; 32], [0u8; 32]);
                xof_n(&m1, &mut h1, n);
                xof_n(&m2, &mut h2, n);
                assert!(m1 != m2 && h1 == h2, "the two messages do not collide");
                let hx = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
                println!("  n = {n}: SOLVED in {secs:.1}s ({} variables, {} clauses)", f.vars, f.clauses.len());
                println!("    messages {} and {} hash to {} under {n} rounds (checked)", hx(&m1), hx(&m2), hx(&h1[..16]));
                reach = n;
            }
            Verdict::Unsat => {
                println!("  n = {n}: UNSAT: no capacity collision between first blocks ({secs:.1}s). Unexpected.");
                break;
            }
            Verdict::Timeout => {
                println!("  n = {n}: not solved in {timeout}s ({} variables, {} clauses)", f.vars, f.clauses.len());
                break;
            }
        }
    }
    println!("largest n with a capacity collision found within {timeout}s: {reach} (evidence)");
}

fn main() {
    match env::args().nth(1).as_deref() {
        Some("avalanche") => avalanche(),
        Some("trail") => trail(),
        Some("scan") => scan(),
        Some("zerosum") => zerosum(),
        Some("preimage") => preimage(),
        Some("collision") => collision(),
        _ => eprintln!("usage: attack avalanche | trail ROUNDS | scan | zerosum | preimage | collision (see the file header)"),
    }
}
