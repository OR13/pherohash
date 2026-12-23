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

/// A bounded, deterministic two-bit extension of the one-bit search.
/// One fixed sparse nonzero input difference, all pairs of omitted bits.
/// Return actual base states, not just endpoint labels.
fn probe_two_bit(rounds: usize, start: usize) -> Option<(State, Vec<State>)> {
    let mut d = [0u64; ROWS];
    d[0] = 1;
    let mut labels: HashMap<State, Vec<State>> = HashMap::new();
    for i in RETAINED..1024 {
        for j in i+1..1024 {
            let mut s = [0; ROWS];
            s[i/64] ^= 1 << (i%64);
            s[j/64] ^= 1 << (j%64);
            let q = labels.entry(differential(s,d,rounds,start)).or_default();
            q.push(s);
            if q.len() == 5 { return Some((d,q.clone())); }
        }
    }
    None
}

fn write_witness(path: &str, d: State, xs: &[State]) -> std::io::Result<()> {
    let states = std::iter::once(&d).chain(xs.iter()).map(|s| {
        s.iter().map(|w| format!("{w:016x}")).collect::<Vec<_>>().join(" ")
    }).collect::<Vec<_>>().join("\n");
    std::fs::write(path,states + "\n")
}

/// Independent check of model-extracted actual inputs. The file has
/// six whitespace-separated rows of sixteen hexadecimal u64 words:
/// first the common difference, then five base states.
fn verify_witness(rounds: usize, start: usize, d: State, xs: &[State]) -> bool {
    if rounds == 0 || start + rounds > ROUNDS || xs.len() != 5 ||
        d == [0; ROWS] { return false; }
    for (i, x) in xs.iter().enumerate() {
        if xs[..i].contains(x) { return false; }
        for bit in 0..RETAINED {
            if ((x[bit/64] ^ xs[0][bit/64]) >> (bit%64)) & 1 != 0 { return false; }
        }
    }
    let b = differential(xs[0], d, rounds, start);
    xs.iter().all(|x| differential(*x, d, rounds, start) == b)
}

fn verify_file(start: usize, rounds: usize, path: &str) -> bool {
    let Ok(raw) = std::fs::read_to_string(path) else { return false; };
    let Ok(words) = raw.split_whitespace().map(|w| u64::from_str_radix(w, 16))
        .collect::<Result<Vec<_>,_>>() else { return false; };
    if words.len() != 6 * ROWS { return false; }
    let d: State = words[..ROWS].try_into().unwrap();
    let xs: Vec<State> = words[ROWS..].chunks_exact(ROWS)
        .map(|x| x.try_into().unwrap()).collect();
    verify_witness(rounds, start, d, &xs)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let [flag,start,rounds,path] = args.as_slice() {
        if flag == "--two-bit" {
            let Some((s,r)) = start.parse::<usize>().ok().zip(rounds.parse::<usize>().ok()) else {
                std::process::exit(2);
            };
            if r == 0 || s+r > ROUNDS { std::process::exit(2); }
            if let Some((d,xs)) = probe_two_bit(r,s) {
                assert!(verify_witness(r,s,d,&xs));
                write_witness(path,d,&xs).unwrap();
                println!("Verified two-bit projection witness");
            } else { println!("NOT FOUND (33153 two-bit inputs)"); }
            return;
        }
        if flag == "--verify" {
            let ok = start.parse().ok().zip(rounds.parse().ok())
                .is_some_and(|(s,r)| verify_file(s,r,path));
            println!("{}", if ok { "Verified actual five-state witness" } else { "REJECTED" });
            if !ok { std::process::exit(1); }
            return;
        }
    }
    if !args.is_empty() { eprintln!("usage: projection256 [--verify|--two-bit START ROUNDS FILE]"); std::process::exit(2); }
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
    fn solver_extracted_one_round_witness_matches_actual_round() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../designs/ph-256-projection-one-round-witness.txt");
        assert!(verify_file(0, 1, path));
    }

    #[test]
    fn compact_solver_extracted_witness_matches_actual_round() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../designs/ph-256-projection-compact-witness.txt");
        assert!(verify_file(0, 1, path));
    }

    #[test]
    fn one_round_probe_finds_five_distinct_states() {
        let xs = probe(1, 0, 0).expect("reduced-round witness");
        assert_eq!(xs.len(), 5);
        let mut sorted = xs.clone();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(sorted.len(), 5);
        assert!(xs.iter().all(|&b| b >= RETAINED && b <= 1024));
        let mut d = [0; ROWS]; d[0] = 1;
        let states: Vec<State> = xs.iter().map(|&bit| {
            let mut s = [0; ROWS];
            if bit != 1024 { s[bit/64] = 1 << (bit%64); }
            s
        }).collect();
        assert!(verify_witness(1,0,d,&states));
        assert!(!verify_witness(2,0,d,&states));
    }
}
