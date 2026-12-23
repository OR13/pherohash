//! Tests of the hash: it is the design in `designs/ph-32.txt`, it is a
//! bijection, and it produces the shared test vectors.
use pherohash::eco::{self, Design};
use pherohash::*;

fn design() -> Design {
    let d = Design::decode(include_str!("../../designs/ph-32.txt").trim()).expect("design parses");
    d.check().expect("design is invertible");
    d
}

fn random_state(seed: &mut u64) -> State {
    core::array::from_fn(|_| eco::next_rand(seed) as u16)
}

/// The hash's round function equals the design tool's, which is the one the
/// trail model and its proofs are built from.
#[test]
fn round_is_the_proven_design() {
    let d = design();
    assert_eq!((d.geo.name().as_str(), d.geo.cells()), ("4x4", 16));
    let mut seed = 7;
    for r in 0..ROUNDS {
        let mut s = random_state(&mut seed);
        let mut t = s;
        round(&mut s, r);
        d.round(&mut t, r);
        assert_eq!(t, s, "round {r}");
    }
}

#[test]
fn move_matches_the_cell_definition() {
    let mut seed = 3;
    for _ in 0..500 {
        let w = eco::next_rand(&mut seed) as u16;
        let (a, b) = ((eco::next_rand(&mut seed) % 9) as i32 - 4, (eco::next_rand(&mut seed) % 9) as i32 - 4);
        let mut want = 0u16;
        for y in 0..4 {
            for x in 0..4 {
                if w >> (x + 4 * y) & 1 == 1 {
                    want |= 1 << ((x + a).rem_euclid(4) + 4 * (y + b).rem_euclid(4));
                }
            }
        }
        assert_eq!(mv(w, (a, b)), want);
    }
}

#[test]
fn kappa_is_a_bijection_on_a_cell() {
    let mut seen = [false; 256];
    for x in 0..256u64 {
        seen[kappa_ring(x, 8) as usize] = true;
    }
    assert!(seen.iter().all(|&b| b));
}

#[test]
fn permutation_inverts() {
    let mut seed = 11;
    for _ in 0..200 {
        let x = random_state(&mut seed);
        let mut s = x;
        permute(&mut s);
        assert_ne!(s, x);
        permute_inverse(&mut s);
        assert_eq!(s, x);
    }
}

#[test]
fn incremental_equals_one_shot() {
    let msg: Vec<u8> = (0..100u8).collect();
    for split in [0, 1, 7, 8, 9, 50, 100] {
        let mut h = Hasher::new();
        h.update(&msg[..split]).update(&msg[split..]);
        let mut a = [0u8; 40];
        h.finalize_xof().read(&mut a);
        let mut b = [0u8; 40];
        xof(&msg, &mut b);
        assert_eq!(a, b);
    }
}

#[test]
fn padding_separates_lengths() {
    let zeros = [0u8; 20];
    let mut outs: Vec<[u8; 16]> = (0..20).map(|n| hash(&zeros[..n])).collect();
    outs.sort();
    outs.dedup();
    assert_eq!(outs.len(), 20);
}

/// The vectors shared with the draft and the Lean model.
#[test]
fn vectors() {
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let seq: Vec<u8> = (0..=255u8).collect();
    let mut seen = 0;
    for line in include_str!("../../designs/ph-32-vectors.txt").lines() {
        let (name, want) = line.split_once(' ').unwrap();
        let got = match name {
            "permute_zero" => {
                let mut s: State = [0; ROWS];
                permute(&mut s);
                s.iter().map(|w| format!("{w:04x}")).collect::<Vec<_>>().join(" ")
            }
            _ => {
                let (msg, len): (&[u8], usize) = match name {
                    "xof_empty_32" => (b"", 32),
                    "xof_abc_16" => (b"abc", 16),
                    "xof_seq7_16" => (&seq[..7], 16),
                    "xof_seq8_16" => (&seq[..8], 16),
                    "xof_seq64_16" => (&seq[..64], 16),
                    other => panic!("unknown vector {other}"),
                };
                let mut out = vec![0u8; len];
                xof(msg, &mut out);
                hex(&out)
            }
        };
        assert_eq!(got, want, "{name}");
        seen += 1;
    }
    assert_eq!(seen, 6);
}

/// The constant-phase fast path is the exact 44-round reference.
#[test]
fn optimized_permutation_matches_reference() {
    let mut seed = 0x37b9eac540faef2d;
    for _ in 0..10_000 {
        let mut fast = random_state(&mut seed);
        let mut reference = fast;
        permute(&mut fast);
        for r in 0..ROUNDS {
            round(&mut reference, r);
        }
        assert_eq!(fast, reference);
    }
}
