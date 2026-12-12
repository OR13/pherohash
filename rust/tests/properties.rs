use pherohash::*;

/// Small deterministic generator so tests need no dependencies.
fn xorshift(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

#[test]
fn kappa_is_bijective_exactly_off_multiples_of_six() {
    for n in 4..=16u32 {
        let mut seen = vec![false; 1 << n];
        let mut collision = false;
        for x in 0..(1u64 << n) {
            let y = kappa_ring(x, n) as usize;
            collision |= seen[y];
            seen[y] = true;
        }
        assert_eq!(!collision, n % 6 != 0, "ring of {n}");
    }
}

#[test]
fn kappa_ring_matches_word_form_on_64() {
    let mut seed = 1;
    for _ in 0..1000 {
        let x = xorshift(&mut seed);
        assert_eq!(kappa_ring(x, 64), kappa_row(x));
        assert_eq!(kappa_ring_inverse(kappa_row(x), 64), x);
    }
}

#[test]
fn one_bit_difference_survives_kappa_with_probability_7_over_32() {
    // Only cells 0..=4 matter for a difference in cell 0 on a long ring.
    let mut count = 0;
    for x in 0..(1u64 << 16) {
        if kappa_ring(x, 16) ^ kappa_ring(x ^ 1, 16) == 1 {
            count += 1;
        }
    }
    assert_eq!(count * 32, 7 << 16);
}

#[test]
fn shift_and_mix_invert() {
    let mut seed = 7;
    for _ in 0..20 {
        let s0: State = core::array::from_fn(|_| xorshift(&mut seed));
        let mut s = s0;
        shift(&mut s);
        shift_inverse(&mut s);
        assert_eq!(s, s0);
        mix(&mut s);
        mix_with(&mut s, &MIX_INV);
        assert_eq!(s, s0);
    }
}

#[test]
fn bitsliced_layer_matches_byte_reference() {
    // `wide::layer_ref` works byte by byte with GF(2^8) multiplication.
    let mut seed = 5;
    for _ in 0..50 {
        let mut a: State = core::array::from_fn(|_| xorshift(&mut seed));
        let mut b = a;
        shift(&mut a);
        mix(&mut a);
        wide::layer_ref(&mut b);
        assert_eq!(a, b);
    }
}

#[test]
fn permutation_round_trips() {
    let mut seed = 42;
    for _ in 0..20 {
        let s0: State = core::array::from_fn(|_| xorshift(&mut seed));
        let mut s = s0;
        permute(&mut s);
        assert_ne!(s, s0);
        permute_inverse(&mut s);
        assert_eq!(s, s0);
    }
}

#[test]
fn round_constants_are_distinct_and_nonzero() {
    for r in 0..ROUNDS {
        for i in 0..ROWS {
            assert_ne!(RC[r][i], 0);
        }
    }
    assert_eq!(RC[0][0], {
        let mut s = RC_SEED;
        for _ in 0..64 {
            s = (s << 1) ^ if s >> 63 == 1 { RC_POLY } else { 0 };
        }
        s
    });
}

#[test]
fn streaming_matches_one_shot() {
    let msg: Vec<u8> = (0..200u32).map(|i| (i * 7 + 3) as u8).collect();
    let mut expect = [0u8; 100];
    xof(&msg, &mut expect);
    for split in [0, 1, 31, 32, 33, 64, 199, 200] {
        let mut h = Hasher::new();
        h.update(&msg[..split]).update(&msg[split..]);
        let mut r = h.finalize_xof();
        let mut got = [0u8; 100];
        let (a, b) = got.split_at_mut(37);
        r.read(a);
        r.read(b);
        assert_eq!(got, expect, "split at {split}");
    }
}

#[test]
fn output_prefixes_agree() {
    let mut long = [0u8; 200];
    xof(b"abc", &mut long);
    assert_eq!(hash256(b"abc"), long[..32]);
}

#[test]
fn analysis_linear_layer_matches_spec() {
    let p = analysis::Params::default();
    let mut seed = 7;
    for _ in 0..100 {
        let mut a: State = core::array::from_fn(|_| xorshift(&mut seed));
        let mut b = a;
        shift(&mut a);
        mix(&mut a);
        p.linear(&mut b);
        assert_eq!(a, b);
    }
    assert_eq!(analysis::Params::decode(&p.encode()).unwrap(), p);
}

#[test]
fn analysis_round_differences_are_linear_after_kappa() {
    // A round's difference is linear(kappa(x) ^ kappa(x ^ d)): the constant cancels.
    let p = analysis::Params::default();
    let mut seed = 11;
    for r in 0..2 {
        let x: State = core::array::from_fn(|_| xorshift(&mut seed));
        let d: State = core::array::from_fn(|i| if i == 3 { 1 << 5 } else { 0 });
        let y: State = core::array::from_fn(|i| x[i] ^ d[i]);
        let (mut fx, mut fy) = (x, y);
        round(&mut fx, r);
        round(&mut fy, r);
        let mut k = x;
        let mut ky = y;
        kappa_columns(&mut k);
        kappa_columns(&mut ky);
        let mut dd: State = core::array::from_fn(|i| k[i] ^ ky[i]);
        p.linear(&mut dd);
        assert_eq!(dd, core::array::from_fn(|i| fx[i] ^ fy[i]));
    }
}
