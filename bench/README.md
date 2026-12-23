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

## Current results (2026-12-23)

Apple M1 Max, macOS 27.2.1, rustc 1.100.1 (release, LTO), OpenSSL 4.1.1.
Single thread; median of seven runs of at least 0.3 seconds each.
All outputs are 64 bytes. This is the closeout benchmark after specializing PH-32 to its four fixed drift phases; previous measurements remain in Git history.

| Implementation | 1 MiB input | 64-byte input | 1 KiB input | Permutation |
|---|---:|---:|---:|---:|
| PH-256, NEON | 57.3 MB/s | 2.279 µs | 19.041 µs | 1123 ns |
| PH-256, scalar reference | 36.3 MB/s | 3.567 µs | 29.957 µs | 1780 ns |
| PH-32 | 9.5 MB/s | 13.296 µs | 113.405 µs | 821 ns |
| SHAKE256, portable Rust | 607.9 MB/s | 0.263 µs | 1.825 µs | 223 ns |
| SHAKE256, OpenSSL | 893.1 MB/s | 0.236 µs | 1.277 µs | — |

PH-256's NEON implementation is approximately 10.6 times slower than
portable SHAKE256 and 15.6 times slower than OpenSSL. The permutation
cost, number of rounds, and narrower rate all contribute. The working state is 36% smaller; measured peak resident
process memory was effectively the same (4.65 MB PH-32, 4.65 MB
PH-256 scalar, 4.67 MB PH-256 NEON, 4.64 MB portable SHAKE256 and
4.70 MB OpenSSL). The measurement includes the executable and input
buffer. State size is not total process memory.

## Implementations and reproducibility

Both PH-256 implementations are bit-sliced. The scalar version provides
the reference; the NEON implementation processes two rows in each
128-bit vector. The benchmark checks agreement on 10,000 random
permutation states and several XOF message lengths, and checks the
portable SHAKE256 against OpenSSL and a NIST example. PH-32 now specializes the
same round to four fixed drift phases with fixed row indices. The
10,000-state comparison against the straightforward round reference
passes, as do the unchanged shared vectors. An isolated 1 MiB,
64-byte-output before/after check using release/LTO measured
6.36 to 9.42 MB/s, with the same 16-byte state and 32-byte hasher.
Neither the benchmarking nor the conformance checks prove optimality
or establish a security strength.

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
