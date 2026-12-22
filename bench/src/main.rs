//! Speed and memory of PH-256.unconfirmed against SHAKE256 (and PH-32 for
//! reference). Not part of the hash, not built in CI.
//!
//!     cargo run --release            # checks, then the timing table
//!     cargo run --release -- rss ALG # one workload, for /usr/bin/time -l
mod keccak;
mod openssl;
mod ph256;
mod ph256_neon;

use std::hint::black_box;
use std::time::Instant;

type Alg = fn(&[u8], &mut [u8]);

fn ph32(m: &[u8], o: &mut [u8]) {
    pherohash::xof(m, o)
}

/// Median of 7 runs of nanoseconds per call, each run at least 0.3 s.
fn time(f: &mut dyn FnMut()) -> f64 {
    let mut iters = 1u64;
    loop {
        let t = Instant::now();
        for _ in 0..iters {
            f();
        }
        if t.elapsed().as_secs_f64() > 0.3 {
            break;
        }
        iters *= 2;
    }
    let mut v: Vec<f64> = (0..7)
        .map(|_| {
            let t = Instant::now();
            for _ in 0..iters {
                f();
            }
            t.elapsed().as_secs_f64() * 1e9 / iters as f64
        })
        .collect();
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[3]
}

fn checks() {
    // Portable SHAKE256 agrees with OpenSSL.
    let mut o = openssl::Shake256::new();
    for len in [0usize, 1, 135, 136, 137, 1000, 5000] {
        let m: Vec<u8> = (0..len).map(|i| (i * 7 + 3) as u8).collect();
        let (mut a, mut b) = ([0u8; 300], [0u8; 300]);
        keccak::shake256(&m, &mut a);
        o.xof(&m, &mut b);
        assert_eq!(a, b, "portable SHAKE256 differs from OpenSSL at length {len}");
    }
    // FIPS 202 / NIST example: SHAKE256("") starts 46b9dd2b0ba88d13.
    let mut e = [0u8; 8];
    keccak::shake256(b"", &mut e);
    assert_eq!(e, [0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13]);
    // PH-256's round is a bijection: its inverse undoes it.
    let mut s = [0u64; ph256::ROWS];
    for (i, w) in s.iter_mut().enumerate() {
        *w = 0x9E37_79B9_7F4A_7C15u64.wrapping_mul(i as u64 + 1);
    }
    let s0 = s;
    for r in 0..ph256::ROUNDS {
        ph256::round(&mut s, r);
    }
    for r in (0..ph256::ROUNDS).rev() {
        ph256::round_inverse(&mut s, r);
    }
    assert_eq!(s, s0, "PH-256 round inverse");
    // Incremental and one-shot PH-256 agree.
    let m: Vec<u8> = (0..1000).map(|i| i as u8).collect();
    let (mut a, mut b) = ([0u8; 200], [0u8; 200]);
    ph256::xof(&m, &mut a);
    let mut h = ph256::Hasher::<ph256::Scalar>::new();
    for c in m.chunks(37) {
        h.update(c);
    }
    h.finalize(&mut b);
    assert_eq!(a, b);
    // The NEON permutation is the scalar one: random states, and the XOF.
    let mut x = 0x0123_4567_89AB_CDEFu64;
    for _ in 0..10_000 {
        let mut s = [0u64; ph256::ROWS];
        for w in s.iter_mut() {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            *w = x;
        }
        let mut t = s;
        ph256::permute(&mut s);
        ph256_neon::permute(&mut t);
        assert_eq!(s, t, "NEON permutation differs");
    }
    for len in [0usize, 1, 63, 64, 65, 1000, 5000] {
        let m: Vec<u8> = (0..len).map(|i| (i * 13 + 5) as u8).collect();
        let (mut a, mut b) = ([0u8; 300], [0u8; 300]);
        ph256::xof_with::<ph256::Scalar>(&m, &mut a);
        ph256::xof_with::<ph256::Neon>(&m, &mut b);
        assert_eq!(a, b, "NEON XOF differs at length {len}");
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut ossl = openssl::Shake256::new();
    let algs: Vec<(&str, Box<dyn FnMut(&[u8], &mut [u8])>)> = vec![
        ("PH-256 scalar", Box::new(|m: &[u8], o: &mut [u8]| ph256::xof(m, o))),
        ("PH-256 NEON", Box::new(|m: &[u8], o: &mut [u8]| ph256::xof_with::<ph256::Neon>(m, o))),
        ("SHAKE256 portable Rust", Box::new(|m: &[u8], o: &mut [u8]| keccak::shake256(m, o))),
        ("SHAKE256 OpenSSL", Box::new(move |m: &[u8], o: &mut [u8]| ossl.xof(m, o))),
        ("PH-32.unconfirmed", Box::new(|m: &[u8], o: &mut [u8]| (ph32 as Alg)(m, o))),
    ];
    if args.get(1).map(|s| s.as_str()) == Some("rss") {
        let pick = args.get(2).cloned().unwrap_or_default();
        let msg = vec![0xA5u8; 1 << 20];
        let mut out = [0u8; 64];
        for (name, mut f) in algs {
            if name.starts_with(&pick) {
                for _ in 0..4 {
                    f(&msg, &mut out);
                }
                println!("{name}: {:02x?}", &out[..8]);
            }
        }
        return;
    }
    checks();
    println!("{}: checks passed; OpenSSL: {}", ph256::NAME, openssl::version());
    println!("state: PH-256 {} B, SHAKE256 200 B, PH-32 16 B; hasher object: PH-256 {} B",
             std::mem::size_of::<ph256::State>(), std::mem::size_of::<ph256::Hasher<ph256::Neon>>());
    let mut s = [0u64; ph256::ROWS];
    let p256 = time(&mut || ph256::permute(black_box(&mut s)));
    let p256n = time(&mut || ph256_neon::permute(black_box(&mut s)));
    let mut s2 = [1u64; ph256::ROWS];
    let p256n2 = time(&mut || ph256_neon::permute2(black_box(&mut s), black_box(&mut s2)));
    {
        let (mut a, mut b, mut c, mut d) = ([7u64; 16], [9u64; 16], [7u64; 16], [9u64; 16]);
        ph256_neon::permute2(&mut a, &mut b);
        ph256::permute(&mut c);
        ph256::permute(&mut d);
        assert_eq!((a, b), (c, d), "interleaved NEON permutation differs");
    }
    println!("two PH-256 NEON permutations interleaved: {p256n2:.0} ns for both");
    let mut a = [0u64; 25];
    let pk = time(&mut || keccak::keccak_f(black_box(&mut a)));
    let mut s32 = [0u16; 8];
    let p32 = time(&mut || pherohash::permute(black_box(&mut s32)));
    println!("permutation call: PH-256 scalar {p256:.0} ns ({:.1} ns/round), PH-256 NEON {p256n:.0} ns ({:.1} ns/round), Keccak-f[1600] portable {pk:.0} ns, PH-32 {p32:.0} ns",
             p256 / ph256::ROUNDS as f64, p256n / ph256::ROUNDS as f64);
    let long = vec![0x5Au8; 1 << 20];
    println!("{:<24} {:>14} {:>16} {:>16}", "", "1 MiB (MB/s)", "64 B in (ns)", "1 KiB in (ns)");
    for (name, mut f) in algs {
        let mut out = [0u8; 64];
        let t_long = time(&mut || f(black_box(&long), &mut out));
        let short = [0x33u8; 64];
        let t_short = time(&mut || f(black_box(&short), &mut out));
        let kib = [0x44u8; 1024];
        let t_kib = time(&mut || f(black_box(&kib), &mut out));
        println!("{name:<24} {:>14.1} {:>16.0} {:>16.0}", (1 << 20) as f64 / t_long * 1e3, t_short, t_kib);
    }
}
