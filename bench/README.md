# PH-256 benchmark

PH-256 is the larger PheroHash research instance. It matches SHAKE256's
512-bit capacity, but its security target is not established. The current
design is in [`designs/ph-256.txt`](../designs/ph-256.txt). It has no
instance-specific Lean security proofs and is not specified by the draft
or built in the project's CI.

| | PH-256 | SHAKE256 |
|---|---:|---:|
| State | 1024 bits (128 bytes) | 1600 bits (200 bytes) |
| Rate | 512 bits (64 bytes) | 1088 bits (136 bytes) |
| Capacity | 512 bits | 512 bits |
| Rounds | 44 | 24 |

## Current results (2026-12-22)

Apple M1 Max, macOS 27.2.1, rustc 1.100.1 (release, LTO), OpenSSL 4.1.1.
Single thread; median of seven runs of at least 0.3 seconds each.
All outputs are 64 bytes. This is a single repeat of the benchmark after the naming cleanup; the previous measurement remains in Git history.

| Implementation | 1 MiB input | 64-byte input | 1 KiB input | Permutation |
|---|---:|---:|---:|---:|
| PH-256, NEON | 58.3 MB/s | 2.232 µs | 18.702 µs | 1097 ns |
| PH-256, scalar reference | 37.0 MB/s | 3.512 µs | 29.461 µs | 1736 ns |
| PH-32 | 6.5 MB/s | 19.770 µs | 168.447 µs | 1228 ns |
| SHAKE256, portable Rust | 611.1 MB/s | 0.262 µs | 1.816 µs | 219 ns |
| SHAKE256, OpenSSL | 914.2 MB/s | 0.232 µs | 1.271 µs | — |

PH-256's NEON implementation is approximately 10.5 times slower than
portable SHAKE256 and 15.7 times slower than OpenSSL. The permutation
cost, number of rounds, and narrower rate all contribute. The working
state is 36% smaller; the observed peak resident process memory for
the 1 MiB workload was the same (4.9 MB).

## Implementations and reproducibility

Both PH-256 implementations are bit-sliced. The scalar version provides
the reference; the NEON implementation processes two rows in each
128-bit vector. The benchmark checks agreement on 10,000 random
permutation states and several XOF message lengths, and checks the
portable SHAKE256 against OpenSSL and a NIST example. PH-32 computes its
moves at runtime, so it is not a comparable optimization baseline.

## Current solver evidence (2026-12-22)

The current PH-256 parameters are the best candidate found by a search
over 264 designs using the two-round trail model. The search ran for
two hours using eight workers.

| Differential trail model | Current design |
|---|---:|
| Minimum two-round weight, all eight start rounds | 16 bits |
| Lightest three-round trail found | 45 bits |

The two-round result is exact for this solver model (SAT at 16 and UNSAT
below 16). The three-round result is only an upper bound: the solver
timed out when testing the next lower weight. Neither is Lean-checked or
a security result for PH-256. The generic encoder reproduces PH-32's
existing model formulas for the tested two- and three-round instances.

The earlier random baseline and solver trial remain in Git history.
Only the searched design is the current PH-256 instance.

## Run

```sh
cd bench
cargo run --release
/usr/bin/time -l target/release/pherohash-bench rss PH-256
```

`OPENSSL_DIR` points at OpenSSL (default `/opt/homebrew/opt/openssl`).
