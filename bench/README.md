# PH-256.unconfirmed against SHAKE256: speed and memory

PH-256.unconfirmed is PheroHash scaled to SHAKE256's capacity, built only to
compare speed and memory. **Nothing about it is proven or analysed for
security** (one solver trial below checks only that the tools scale). Its parameters (`../designs/ph-256.txt`) were drawn at random
from a fixed seed, not searched or analysed, and it keeps PH-32's 44 rounds.
It is not in the draft, the Lean model or CI.

| | PH-256.unconfirmed | SHAKE256 |
|---|---|---|
| State | 1024 bits: 8 by 8 cells, 16 chemicals | 1600 bits |
| Rate | 512 bits (64 bytes) | 1088 bits (136 bytes) |
| Capacity | 512 bits | 512 bits |
| Rounds | 44 (not analysed) | 24 |

## Results (2026-12-21)

Apple M1 Max, macOS 27.2.1, rustc 1.100.1 (release, LTO), OpenSSL 4.1.1.
Single thread; each figure is the median of 7 runs of at least 0.3 s.
Output is 64 bytes in every case.

| | 1 MiB message | 64-byte message | 1 KiB message | One permutation |
|---|---|---|---|---|
| PH-256.unconfirmed, scalar | 34.7 MB/s | 3.68 µs | 30.8 µs | 1836 ns (41.7 ns a round) |
| PH-256.unconfirmed, NEON | 44.0 MB/s | 2.94 µs | 24.1 µs | 1448 ns (32.9 ns a round) |
| SHAKE256, portable Rust | 601 MB/s | 0.27 µs | 1.87 µs | 228 ns |
| SHAKE256, OpenSSL | 892 MB/s | 0.24 µs | 1.29 µs | |
| PH-32.unconfirmed (for scale) | 6.3 MB/s | 20.1 µs | 169 µs | 1281 ns |

- **Speed.** With NEON, PH-256 is about 14 times slower than a plain
  SHAKE256 and 20 times slower than OpenSSL's (which uses the processor's
  SHA-3 instructions; `openssl speed` gives 901 MB/s). Without NEON it was
  17 and 26 times slower. Three things multiply: a PH-256 round costs
  about 3.5 times a Keccak round (33 against 9.5 ns), it runs 44 rounds
  against 24, and it takes 64 bytes per permutation against 136. At 24
  rounds the NEON version would still be about 7 times slower than
  portable SHAKE256.
- **Memory.** The working state is 128 bytes for PH-256 and 200 for
  SHAKE256; PH-256's whole incremental hasher, buffer included, is 200
  bytes. Peak process memory for hashing a 1 MiB message was the same for
  all of them (4.9 MB resident, the message and program dominating).

## The two PH-256 implementations

Both are bit-sliced: each of the 16 chemicals is one 64-bit word holding
that chemical for all 64 cells, so React works on every cell at once and
a move is a rotation of a word. The scalar version has every move
compiled in as a constant. The NEON version holds two rows per 128-bit
vector: a move is a rotation of each byte and a byte shuffle, on both
rows at once, and two hunts, two leak steps or two spread rows run per
vector instruction. It gives the same output: the benchmark checks it
against the scalar version on 10,000 random states and on the hash of
messages of several lengths.

NEON gains only about 25 %. The round is bound by its own chain of
dependent steps (the hunts run in order, the leak in two dependent
groups, each NEON instruction taking 2 to 3 cycles), not by the number
of instructions: two independent permutations interleaved take 2214 ns,
not twice 1448. A single message cannot use that, since each
permutation needs the one before. Fewer constant loads (immediate shifts
where both rows rotate alike) changed nothing measurable.

The portable SHAKE256 is a textbook Keccak in the same style, checked
against OpenSSL and the FIPS 202 example. PH-32's code computes its
moves at run time, so its figures are not comparable per bit.

## Solver trial (2026-12-21): does the trail solver cope with 1024 bits?

`src/bin/trail.rs` is the differential trail model of `../rust/src/eco.rs`
for any grid and number of chemicals. For PH-32.unconfirmed it writes
byte for byte the CNF that `eco cnf` writes (checked for 2 rounds and for
3 rounds at three start rounds). On PH-256.unconfirmed's 2-round model
(55,000 variables, 120,000 clauses, under 1 MB) each CaDiCaL call took 2
to 37 s and at most 70 MB of memory, for every one of the 8 start rounds
of the drift period; the UNSAT answer at start round 0 with an LRAT proof
took 37 s and wrote a 975 MB proof. The model's lightest 2-round trail
weighed 12 bits at every start round. This is a solver trial, not a
result: the proof was not checked by Lean, PH-256.unconfirmed has no Lean
model, and no security statement rests on it.

```sh
cargo run --release --bin trail -- cnf ../designs/ph-256.txt 2 12 > f.cnf  # "a 2-round trail of <= 11 bits"
```

## Run

```sh
cd bench
cargo run --release                          # checks (NEON = scalar), then the table
/usr/bin/time -l target/release/pherohash-bench rss PH-256   # peak memory
```

`OPENSSL_DIR` points at OpenSSL (default `/opt/homebrew/opt/openssl`).
