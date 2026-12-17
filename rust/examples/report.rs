//! Security report for the PheroHash permutation: proven trail bounds,
//! diffusion and a beam search for light trails.
//!
//! ```text
//! cargo run --release --example report            # beam 800
//! PHERO_BEAM=3200 cargo run --release --example report
//! ```

use pherohash::analysis::*;
use pherohash::bounds::{COLUMN_DIFF_BITS, COLUMN_LIN_BITS};
use pherohash::wide;
use std::{env, time::Instant};

fn main() {
    let beam: usize = env::var("PHERO_BEAM")
        .ok()
        .and_then(|b| b.parse().ok())
        .unwrap_or(800);
    let t = Instant::now();
    println!("Proven (wide-trail theorem, per-column bounds):");
    for (name, bits) in [
        ("differential", COLUMN_DIFF_BITS),
        ("linear", COLUMN_LIN_BITS),
    ] {
        let n = wide::proven_rounds(bits, TRAIL_TARGET);
        println!(
            "  {name:12} trails reach {TRAIL_TARGET} bits by round {n} ({} active columns)",
            wide::min_active(n)
        );
    }
    let show = |o: Option<usize>| o.map_or(">8".into(), |r| r.to_string());
    println!("Diffusion (rounds):");
    println!(
        "  structural forward {}, backward {}",
        show(diffusion_rounds(8)),
        show(diffusion_rounds_inv(8))
    );
    println!(
        "  avalanche  forward {}, backward {}",
        show(avalanche_rounds(8, 256, 0x5eed)),
        show(avalanche_rounds_inv(8, 256, 0xbacc))
    );
    let s = Searcher::new();
    println!("Lightest trails found (beam {beam}, upper bounds), rounds 1..5:");
    for (name, lin, bits) in [
        ("differential", false, COLUMN_DIFF_BITS),
        ("linear", true, COLUMN_LIN_BITS),
    ] {
        let w = s.trails(lin, 5, beam, 16);
        let floor: Vec<f64> = (1..=5)
            .map(|r| (wide::min_active(r) as f64 * bits).round())
            .collect();
        println!(
            "  {name:12} {:?}  (proven floor {floor:?})",
            w.iter().map(|x| x.round()).collect::<Vec<_>>()
        );
    }
    println!("({:.1}s)", t.elapsed().as_secs_f64());
}
