# PH-256 benchmark

PH-256 is the larger PheroHash research instance. It matches SHAKE256's
512-bit capacity, but its security target is not established. The current
design is in [`designs/ph-256.txt`](../designs/ph-256.txt).
Its [Lean reference model](../lean/PheroHash/General/PH256.lean) checks
permutation injectivity, padding and the full-state collision condition.
Five shared vectors match the scalar and ARM64 NEON implementations;
CI builds the Lean model, checks the scalar vectors and tests model
phase alignment. The NEON benchmark is tested locally, not on x86 CI.
No cryptographic security level follows from these structural results.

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

The model must reset drift every four rounds, as both executable
implementations do. The previous generic solver advanced drift with the
unbounded round number and thus evaluated different windows across the
3→0 transition. The actual hash parameters and outputs are unchanged.
The solver now matches the four-phase schedule, with regression tests.

A bounded recheck on the current design gave:

| Differential trail model | Result |
|---|---|
| Two rounds, every actual start phase (0–3), weight ≤16 | SAT at all four |
| Two rounds, weight ≤15 | Inconclusive on all four (90 s each) |
| Three rounds, start zero, weight ≤45 | Prior solver result; same CNF after correction, not rerun |

The former two-round formulas for phases 0–3 are unchanged; the earlier
search reported a minimum of 16, but the fresh bounded run does not
establish that lower bound. The earlier eight-phase description is not
the actual implementation schedule. Three-round minimality was never
established. See the [recorded recheck](results/2026-12-22-phase-recheck.json)
for command, solver version, formula hashes, exit codes and time limits.
These are SAT solver observations, not Lean-verified trail or security
results.

## Run

```sh
cd bench
cargo run --release
cargo test --release --bin trail
cargo run -q --release --bin vectors256 | diff - ../designs/ph-256-vectors.txt
/usr/bin/time -l target/release/pherohash-bench rss PH-256
```

`OPENSSL_DIR` points at OpenSSL (default `/opt/homebrew/opt/openssl`).
