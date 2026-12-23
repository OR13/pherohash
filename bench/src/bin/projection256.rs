//! Bounded witness search for the projection multiplicity criterion.
//! This is a diagnostic against the scalar reference, not a proof that
//! a missing witness is impossible, or that a found witness violates
//! the 256-bit endpoint probability target.
#![allow(dead_code)]
#[path = "../ph256.rs"]
mod ph256;
#[cfg(target_arch = "aarch64")]
#[path = "../ph256_neon.rs"]
mod ph256_neon;

use ph256::{State, ROUNDS, ROWS};
use std::collections::HashMap;

const RETAINED: usize = 766;

fn differential(mut s: State, d: State, rounds: usize, start: usize) -> State {
    let mut t = std::array::from_fn(|i| s[i] ^ d[i]);
    for r in start..start+rounds {
        ph256::round(&mut s, r);
        ph256::round(&mut t, r);
    }
    std::array::from_fn(|i| s[i] ^ t[i])
}

/// All inputs have the same retained coordinates (first 766
/// row-major bits), and are pairwise distinct. Search just the zero
/// state and the 258 states with one omitted bit set.
fn probe(rounds: usize, start: usize, diff_bit: usize) -> Option<Vec<usize>> {
    let mut d = [0; ROWS];
    d[diff_bit/64] = 1 << (diff_bit%64);
    let mut labels: HashMap<State, Vec<usize>> = HashMap::new();
    // 1024 is the zero-state sentinel.
    for bit in std::iter::once(1024).chain(RETAINED..1024) {
        let mut s = [0; ROWS];
        if bit != 1024 { s[bit/64] = 1 << (bit%64); }
        let q = labels.entry(differential(s, d, rounds, start)).or_default();
        q.push(bit);
        if q.len() == 5 { return Some(q.clone()); }
    }
    None
}

fn main() {
    println!("rounds\tstart\tdifference-bit\twitness-input-bit-indices (1024 = zero)");
    for rounds in [1,2,3,4,8,16,44] {
        for start in 0..4 {
            if start+rounds > ROUNDS { continue; }
            match probe(rounds, start, 0) {
                Some(xs) => println!("{rounds}\t{start}\t0\t{xs:?}"),
                None => println!("{rounds}\t{start}\t0\tNOT FOUND (259 inputs)"),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn one_round_probe_finds_five_distinct_states() {
        let xs = probe(1, 0, 0).expect("reduced-round witness");
        assert_eq!(xs.len(), 5);
        let mut sorted = xs.clone();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(sorted.len(), 5);
        assert!(xs.iter().all(|&b| b >= RETAINED && b <= 1024));
    }
}
