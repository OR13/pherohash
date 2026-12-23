//! Restricted first-block capacity-map diagnostics for PH-256.
//! A negative search is not a security proof. A witness is checked
//! against the scalar permutation and extended to a hash collision.
#![allow(dead_code)]
#[path = "../ph256.rs"]
mod ph256;
#[cfg(target_arch = "aarch64")]
#[path = "../ph256_neon.rs"]
mod ph256_neon;
use ph256::{ROUNDS, ROWS, State};

fn prefix(mut s: State, rounds: usize) -> State {
    for r in 0..rounds {
        ph256::round(&mut s, r);
    }
    s
}
fn rate_bytes(s: &State) -> Vec<u8> {
    s[..8].iter().flat_map(|w| w.to_le_bytes()).collect()
}
fn state_from_rate(bytes: &[u8]) -> State {
    assert_eq!(bytes.len(), 64);
    let mut s = [0; ROWS];
    for (i, b) in bytes.chunks_exact(8).enumerate() {
        s[i] = u64::from_le_bytes(b.try_into().unwrap());
    }
    s
}
fn absorb128(msg: &[u8], rounds: usize) -> State {
    assert_eq!(msg.len(), 128);
    let mut s = [0; ROWS];
    let mut pad = [0u8; 64];
    pad[0] = 0x1f;
    pad[63] = 0x80;
    for block in msg.chunks_exact(64).chain(std::iter::once(pad.as_slice())) {
        let b = state_from_rate(block);
        for i in 0..8 {
            s[i] ^= b[i];
        }
        s = prefix(s, rounds);
    }
    s
}
fn capacity_witness(s: State, rounds: usize) -> Option<(Vec<u8>, Vec<u8>)> {
    if s == [0; ROWS] || s[8..].iter().any(|&w| w != 0) || rounds == 0 || rounds > ROUNDS {
        return None;
    }
    let a = prefix(s, rounds);
    let b = prefix([0; ROWS], rounds);
    if a[8..] != b[8..] {
        return None;
    }
    let d = std::array::from_fn(|i| a[i] ^ b[i]);
    let mut m = rate_bytes(&s);
    m.extend(rate_bytes(&d));
    let m2 = vec![0u8; 128];
    assert_ne!(m, m2);
    assert_eq!(absorb128(&m, rounds), absorb128(&m2, rounds));
    if rounds == ROUNDS {
        let mut h1 = [0u8; 64];
        let mut h2 = [0u8; 64];
        ph256::xof(&m, &mut h1);
        ph256::xof(&m2, &mut h2);
        assert_eq!(h1, h2);
    }
    Some((m, m2))
}
fn print_state(s: State) {
    println!(
        "{}",
        s.iter()
            .map(|w| format!("{w:016x}"))
            .collect::<Vec<_>>()
            .join(" ")
    );
}
fn verify_file(rounds: usize, path: &str) -> bool {
    let Ok(raw) = std::fs::read_to_string(path) else {
        return false;
    };
    let Ok(words) = raw
        .split_whitespace()
        .map(|w| u64::from_str_radix(w, 16))
        .collect::<Result<Vec<_>, _>>()
    else {
        return false;
    };
    let Ok(s) = words.try_into() else {
        return false;
    };
    capacity_witness(s, rounds).is_some()
}
fn batch(lo: usize, k: usize, n: usize) -> Option<usize> {
    if k == 0 || k > 16 || lo.checked_add(k)? > 512 || n == 0 || n > ROUNDS {
        return None;
    }
    let target = prefix([0; ROWS], n);
    let mut hits = 0;
    for rank in 0..(1u64 << k) {
        let mut s = [0; ROWS];
        for b in 0..k {
            if rank >> b & 1 == 1 {
                let p = lo + b;
                s[p / 64] |= 1 << (p % 64);
            }
        }
        let a = prefix(s, n);
        if a[8..] == target[8..] {
            hits += 1
        }
    }
    Some(hits)
}
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if let [flag, lo, k, n] = args.as_slice() {
        if flag == "--batch" {
            let result = lo
                .parse()
                .ok()
                .zip(k.parse().ok())
                .zip(n.parse().ok())
                .and_then(|((l, k), n)| batch(l, k, n));
            let Some(hits) = result else {
                std::process::exit(2)
            };
            let k: usize = k.parse().unwrap();
            println!(
                "{hits} of {} lanes match zero capacity; only zero: {}",
                1u64 << k,
                hits == 1
            );
            if hits != 1 {
                std::process::exit(1)
            }
            return;
        }
    }
    if let [flag, n, path] = args.as_slice() {
        if flag == "--verify" {
            let ok = n.parse().ok().is_some_and(|r| verify_file(r, path));
            println!(
                "{}",
                if ok {
                    "Verified first-block capacity collision and explicit padded full-state collision"
                } else {
                    "REJECTED"
                }
            );
            if !ok {
                std::process::exit(1)
            }
            return;
        }
    }
    if !args.is_empty() {
        eprintln!("usage: capacity256 [--verify ROUNDS FILE | --batch LO K ROUNDS]");
        std::process::exit(2)
    }
    for n in [1, 2, 3, 4, 8, 16, 44] {
        let z = prefix([0; ROWS], n);
        let mut found = 0;
        let mut min = 512;
        let mut minbit = 0;
        for i in 0..512 {
            let mut s = [0; ROWS];
            s[i / 64] = 1 << (i % 64);
            let a = prefix(s, n);
            let w: usize = a[8..]
                .iter()
                .zip(&z[8..])
                .map(|(&x, &y)| (x ^ y).count_ones() as usize)
                .sum();
            if w < min {
                min = w;
                minbit = i;
            }
            if w == 0 {
                assert!(capacity_witness(s, n).is_some());
                found += 1;
            }
        }
        println!(
            "rounds={n} anchored single-bit capacity collisions={found}/512 minimum distance={min} at bit {minbit}"
        );
        if min == 0 {
            let mut s = [0; ROWS];
            s[minbit / 64] = 1 << (minbit % 64);
            print_state(s);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn first_round_row6_witness_extends_to_padded_collision() {
        let mut s = [0; ROWS];
        s[6] = u64::MAX;
        assert!(capacity_witness(s, 1).is_some());
        assert!(capacity_witness(s, 2).is_none());
    }

    #[test]
    fn anchored_slice_regression() {
        assert_eq!(batch(384, 8, 1), Some(256));
        assert_eq!(batch(384, 8, 2), Some(1));
        assert_eq!(batch(384, 8, 44), Some(1));
    }
}
