//! Reduced-round distinguisher tests on an `eco` design (default: the
//! candidate). Evidence only: a test that passes proves nothing; a test that
//! fails at R rounds shows R rounds are not enough.
//!
//!   reduced avalanche ROUNDS [START]   single-bit flips: bias of every (in,out) pair
//!   reduced cube ROUNDS DIM [START]    zero-sum over a random DIM-bit cube
//!   reduced cell ROUNDS [START]        flips of a whole cell (8 bits) per output bit
use pherohash::eco::Design;
use pherohash::{State, ROWS};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

fn next(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}
fn rnd(s: &mut u64) -> State {
    let mut x = [0u64; ROWS];
    for r in x.iter_mut() {
        *r = next(s);
    }
    x
}
fn run(d: &Design, mut x: State, start: usize, rounds: usize) -> State {
    for r in 0..rounds {
        d.round(&mut x, start + r);
    }
    x
}
fn design() -> Design {
    let t = std::fs::read_to_string("../hillclimb/candidate.txt").expect("candidate");
    Design::decode(t.trim()).expect("decode")
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let d = design();
    let rounds: usize = a[2].parse().unwrap();
    match a[1].as_str() {
        "avalanche" => avalanche(&d, rounds, a.get(3).map_or(0, |s| s.parse().unwrap())),
        "cell" => cell(&d, rounds, a.get(3).map_or(0, |s| s.parse().unwrap())),
        "cube" => cube(&d, rounds, a[3].parse().unwrap(), a.get(4).map_or(0, |s| s.parse().unwrap())),
        _ => eprintln!("avalanche|cell|cube"),
    }
}

/// For each of 512 input bits and 512 output bits, estimate P(output bit
/// flips) over N random states. Report the worst |p - 1/2| in sigmas
/// (sigma = 1/(2 sqrt N)); with 512*512 pairs, pure noise gives about 4.9.
fn avalanche(d: &Design, rounds: usize, start: usize) {
    const N: u64 = 4096;
    let counts: Vec<AtomicU64> = (0..512 * 512).map(|_| AtomicU64::new(0)).collect();
    std::thread::scope(|sc| {
        for t in 0..10u64 {
            let counts = &counts;
            sc.spawn(move || {
                let mut seed = 0x9E37_79B9_7F4A_7C15u64 ^ (t + 1).wrapping_mul(0xD1B5_4A32_D192_ED03);
                for _ in 0..(N / 10 + 1) {
                    let x = rnd(&mut seed);
                    let y = run(d, x, start, rounds);
                    for ib in 0..512 {
                        let mut x2 = x;
                        x2[ib / 64] ^= 1 << (ib % 64);
                        let y2 = run(d, x2, start, rounds);
                        for r in 0..ROWS {
                            let mut dx = y[r] ^ y2[r];
                            while dx != 0 {
                                let b = dx.trailing_zeros() as usize;
                                dx &= dx - 1;
                                counts[ib * 512 + r * 64 + b].fetch_add(1, Relaxed);
                            }
                        }
                    }
                }
            });
        }
    });
    let n = ((N / 10 + 1) * 10) as f64;
    let sigma = 0.5 / n.sqrt();
    let (mut worst, mut zero, mut tot) = (0f64, 0usize, 0f64);
    for c in &counts {
        let p = c.load(Relaxed) as f64 / n;
        worst = worst.max((p - 0.5).abs() / sigma);
        if c.load(Relaxed) == 0 {
            zero += 1;
        }
        tot += p;
    }
    println!("avalanche rounds={rounds} start={start} samples={n} mean_p={:.4} worst_sigma={worst:.1} never_flip_pairs={zero}", tot / (512.0 * 512.0));
}

/// Flip all 8 bits of one cell (every row, one column): which output bits
/// are biased?
fn cell(d: &Design, rounds: usize, start: usize) {
    const N: u64 = 20000;
    let mut worst_all = 0f64;
    let sigma = 0.5 / (N as f64).sqrt();
    let mut seed = 0x1234_5678_9ABC_DEF1u64;
    for c in 0..64 {
        let mut cnt = vec![0u32; 512];
        for _ in 0..N {
            let x = rnd(&mut seed);
            let mut x2 = x;
            for r in 0..ROWS {
                x2[r] ^= 1 << c;
            }
            let (y, y2) = (run(d, x, start, rounds), run(d, x2, start, rounds));
            for r in 0..ROWS {
                for b in 0..64 {
                    cnt[r * 64 + b] += (((y[r] ^ y2[r]) >> b) & 1) as u32;
                }
            }
        }
        for k in cnt {
            worst_all = worst_all.max(((k as f64 / N as f64) - 0.5).abs() / sigma);
        }
    }
    println!("cell-flip rounds={rounds} start={start} worst_sigma={worst_all:.1} (noise over 32768 pairs ~4.4)");
}

/// Zero-sum: the XOR of the output over all 2^dim points of a cube is zero
/// in every bit if the output degree is below dim. Count nonzero output bits.
fn cube(d: &Design, rounds: usize, dim: usize, start: usize) {
    let mut seed = 0xC0FF_EE00_1234_5678u64 ^ dim as u64;
    let base = rnd(&mut seed);
    let mut pos: Vec<usize> = Vec::new();
    while pos.len() < dim {
        let p = (next(&mut seed) % 512) as usize;
        if !pos.contains(&p) {
            pos.push(p);
        }
    }
    let total = 1u64 << dim;
    let parts = 10u64;
    let acc: Vec<AtomicU64> = (0..ROWS).map(|_| AtomicU64::new(0)).collect();
    std::thread::scope(|sc| {
        for t in 0..parts {
            let (acc, pos) = (&acc, &pos);
            sc.spawn(move || {
                let mut sum = [0u64; ROWS];
                let mut i = t;
                while i < total {
                    let mut x = base;
                    for (k, &p) in pos.iter().enumerate() {
                        if (i >> k) & 1 == 1 {
                            x[p / 64] ^= 1 << (p % 64);
                        }
                    }
                    let y = run(d, x, start, rounds);
                    for r in 0..ROWS {
                        sum[r] ^= y[r];
                    }
                    i += parts;
                }
                for r in 0..ROWS {
                    acc[r].fetch_xor(sum[r], Relaxed);
                }
            });
        }
    });
    let nz: u32 = acc.iter().map(|a| a.load(Relaxed).count_ones()).sum();
    println!("cube rounds={rounds} dim={dim} start={start} nonzero_sum_bits={nz}/512 (random: ~256)");
}
