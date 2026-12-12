//! Proven lower bounds on differential trail weight (see `src/bounds.rs`).
//!
//! ```text
//! cargo run --release --example bound -- ROUNDS [PARAMS [PARITY]]
//! ```

use pherohash::analysis::Params;
use pherohash::bounds::{min_units, unit_bits, Kind};
use std::{env, time::Instant};

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let rounds: usize = args.first().and_then(|x| x.parse().ok()).unwrap_or(2);
    let p = match args.get(1) {
        Some(t) => Params::decode(t).unwrap(),
        None => Params::default(),
    };
    let scratch = env::temp_dir();
    let parities: Vec<usize> = match args.get(2) {
        Some(x) => vec![x.parse().unwrap()],
        None if p.columns_only => vec![0],
        None => vec![0, 1],
    };
    for parity in parities {
        let kinds: &[Kind] =
            if p.columns_only { &[Kind::Differential, Kind::Linear] } else { &[Kind::Differential] };
        for &kind in kinds {
            let t = Instant::now();
            let u = min_units(&p, rounds, parity, 64 * rounds, kind, &scratch);
            println!(
                "{kind:?}, {rounds} rounds from a {} round: >= {u} active units = {:.1} bits ({:.1}s)",
                if p.columns(parity) { "column" } else { "row" },
                u as f64 * unit_bits(&p, kind),
                t.elapsed().as_secs_f64()
            );
        }
    }
}
