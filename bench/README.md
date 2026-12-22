# PH-256.unconfirmed against SHAKE256: speed and memory

PH-256.unconfirmed is PheroHash scaled to SHAKE256's capacity, built only to
compare speed and memory. **Nothing about it is proven or analysed for
security** (the solver trial below checks only that the tools scale). Its
parameters (`../designs/ph-256.txt`) were first drawn at random from a fixed
seed, then tuned by a search on the trail model (below); it keeps PH-32's 44
rounds.
It is not in the draft, the Lean model or CI.

| | PH-256.unconfirmed | SHAKE256 |
|---|---|---|
| State | 1024 bits: 8 by 8 cells, 16 chemicals | 1600 bits |
| Rate | 512 bits (64 bytes) | 1088 bits (136 bytes) |
| Capacity | 512 bits | 512 bits |
| Rounds | 44 (not analysed) | 24 |

## Results (2026-12-22, searched design)

Apple M1 Max, macOS 27.2.1, rustc 1.100.1 (release, LTO), OpenSSL 4.1.1.
Single thread; each figure is the median of 7 runs of at least 0.3 s.
Output is 64 bytes in every case.

| | 1 MiB message | 64-byte message | 1 KiB message | One permutation |
|---|---|---|---|---|
| PH-256.unconfirmed, scalar | 36.6 MB/s | 3.54 µs | 29.7 µs | 1742 ns (39.6 ns a round) |
| PH-256.unconfirmed, NEON | 57.9 MB/s | 2.25 µs | 18.9 µs | 1105 ns (25.1 ns a round) |
| SHAKE256, portable Rust | 608 MB/s | 0.26 µs | 1.83 µs | 221 ns |
| SHAKE256, OpenSSL | 909 MB/s | 0.23 µs | 1.28 µs | |
| PH-32.unconfirmed (for scale) | 6.4 MB/s | 19.9 µs | 170 µs | 1234 ns |

- **Speed.** With NEON, PH-256 is about 10 times slower than a plain
  SHAKE256 and 16 times slower than OpenSSL's (which uses the processor's
  SHA-3 instructions; `openssl speed` gives 901 MB/s). Without NEON it is
  17 and 25 times slower. Three things multiply: a PH-256 round costs
  about 2.7 times a Keccak round (25 against 9.2 ns), it runs 44 rounds
  against 24, and it takes 64 bytes per permutation against 136. At 24
  rounds the NEON version would still be about 6 times slower than
  portable SHAKE256.
- **The search changed the speed.** On the same day the first, random
  design took 1812 ns (scalar) and 1423 ns (NEON) per permutation; the
  searched design takes 1742 and 1105 ns. Why the NEON version gained
  more was not looked into. (The first design's figures of 2026-12-21:
  34.7 and 44.0 MB/s.)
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

NEON saves about 37 % of the time. With the first, random design it
saved only 21 %: that round was bound by its own chain of dependent
steps (the hunts run in order, the leak in two dependent groups, each
NEON instruction taking 2 to 3 cycles), and two independent permutations
interleaved took 2214 ns, not twice 1448. With the searched design they
take 2105 ns, almost twice 1105, so its round is closer to being bound by
the number of instructions instead. A single message could not use
interleaving anyway, since each permutation needs the one before. Fewer
constant loads (immediate shifts where both rows rotate alike) changed
nothing measurable.

The portable SHAKE256 is a textbook Keccak in the same style, checked
against OpenSSL and the FIPS 202 example. PH-32's code computes its
moves at run time, so its figures are not comparable per bit.

## Solver trial (2026-12-21): does the trail solver cope with 1024 bits?

`src/bin/trail.rs` is the differential trail model of `../rust/src/eco.rs`
for any grid and number of chemicals. For PH-32.unconfirmed it writes
byte for byte the CNF that `eco cnf` writes (checked for 2 rounds and for
3 rounds at three start rounds). On the first, random PH-256 design's
2-round model
(55,000 variables, 120,000 clauses, under 1 MB) each CaDiCaL call took 2
to 37 s and at most 70 MB of memory, for every one of the 8 start rounds
of the drift period; the UNSAT answer at start round 0 with an LRAT proof
took 37 s and wrote a 975 MB proof. The model's lightest 2-round trail
weighed 12 bits at every start round. This is a solver trial, not a
result: the proof was not checked by Lean, PH-256.unconfirmed has no Lean
model, and no security statement rests on it.

```sh
cargo run --release --bin trail -- cnf ../designs/ph-256.txt 2 16 > f.cnf  # "a 2-round trail of <= 15 bits"
```

## Design search (2026-12-22): heavier lightest trails in the model

A hill climb (2 hours, 8 workers, 264 candidates) changed leak and spread
moves, hunt rows and moves, and the jump of the random design, keeping
every rule the design tool checks (prey differs from predator and from
the other row, each spread an even number of distinct moves in every
round of the drift period, the hunt pairing rule). It scored each
candidate by the model's lightest 2-round trail at start round 0, then
kept the best. Model weights in bits, start round 0 unless stated:

| | Random design | Searched design (now in `designs/ph-256.txt`) |
|---|---|---|
| Lightest 2-round trail, all 8 start rounds | 12 | 16 |
| Lightest 3-round trail found | 38 | 45 |

The 2-round figures are exact for the model (UNSAT one bit below, SAT at
the figure). The 3-round figures are only weights of trails the solver
found: the next call down ran out its hour in both cases, so the
lightest 3-round trail may be lighter. Like the trial above, this is
evidence about the model, not a security result.

## Run

```sh
cd bench
cargo run --release                          # checks (NEON = scalar), then the table
/usr/bin/time -l target/release/pherohash-bench rss PH-256   # peak memory
```

`OPENSSL_DIR` points at OpenSSL (default `/opt/homebrew/opt/openssl`).
