//! Check the spec's proven active-column bounds by SAT (see `src/bounds.rs`).
//!
//! ```text
//! cargo run --release --example bound -- ROUNDS
//! ```

use pherohash::bounds::{COLUMN_DIFF_BITS, COLUMN_LIN_BITS, Kind, min_active};
use pherohash::wide;
use std::{env, time::Instant};

fn main() {
    let rounds: usize = env::args().nth(1).and_then(|x| x.parse().ok()).unwrap_or(2);
    let m = wide::mats();
    for (kind, bits) in [
        (Kind::Differential, COLUMN_DIFF_BITS),
        (Kind::Linear, COLUMN_LIN_BITS),
    ] {
        let t = Instant::now();
        let u = min_active(&m.fwd, &m.tr, rounds, 64 * rounds, kind, &env::temp_dir());
        println!(
            "{kind:?}, {rounds} rounds: >= {u} active columns = {:.1} bits (theorem: {}) ({:.1}s)",
            u as f64 * bits,
            wide::min_active(rounds),
            t.elapsed().as_secs_f64()
        );
    }
}
