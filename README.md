![PheroHash](docs/pherohash-banner.jpg)

PheroHash is an experimental family of sponge hash functions built from a
cellular automaton and pheromones. It provides a research target for
designing, formally analysing and attacking a hash without targeting
deployed cryptography.

**Research only. Neither instance has established security. Do not use
PheroHash to protect data.**

| | PH-32 | PH-256 |
|---|---:|---:|
| Grid | 4 × 4 | 8 × 8 |
| Chemicals per cell | 8 | 16 |
| Internal state | 128 bits | 1024 bits |
| Rate | 64 bits | 512 bits |
| Capacity | 64 bits | 512 bits |
| Rounds | 44 | 44 |
| Collision-resistance target | 32 bits | 256 bits |
| Status | Lean-checked structural and trail results | Benchmarked; preliminary solver evidence |

The number in each name is half the sponge capacity: a collision-resistance
target, not a claim that the instance achieves it.

## PH-32: formal analysis

Each round reacts the chemicals inside each cell, moves them between
cells, and adds a round constant. The draft specifies PH-32; the Rust
implementation and Lean model agree on the test vectors.

The strongest Lean-checked results are:

- The permutation is bijective; padding is injective.
- Every four consecutive rounds have differential trail weight at least
  40 bits and linear trail weight at least 38 bits in the model.
- Over 44 rounds, the corresponding model weights are at least 440 and
  418 bits. Interpreting these weights as probabilities requires
  additional assumptions; these are not collision-resistance bounds.
- Two distinct messages that leave the sponge in the same state must
  encounter a capacity collision or a return to the starting state.
- Four-round zero-sum partitions exist. The division-property analysis
  finds no integral distinguisher on seven or more rounds; that does not
  exclude other methods.

The 64-bit capacity limits the generic collision-resistance target to
32 bits even with an ideal permutation. No overall security claim follows
from the theorems above.

**[Read the editor's draft](https://OR13.github.io/pherohash/draft-steele-pherohash.html)**

## PH-256: scaling and performance

PH-256 uses the same family construction at a larger size and matches
SHAKE256's 512-bit capacity. Its current searched design has a minimum
two-round differential trail weight of 16 bits in the solver model;
a three-round trail with weight 45 was found but minimality is unknown.
The PH-32 proofs do not transfer to PH-256, and the PH-256 solver evidence
has not been formally verified.

Latest benchmark (Apple M1 Max, single thread, 1 MiB input, 64-byte output):

| Implementation | Throughput |
|---|---:|
| PH-32 | 6.5 MB/s |
| PH-256, NEON | 58.3 MB/s |
| SHAKE256, portable Rust | 611.1 MB/s |
| SHAKE256, OpenSSL | 914.2 MB/s |

PH-256's internal state is 128 bytes compared with SHAKE256's 200 bytes.
See the [benchmark and solver methodology](bench/README.md).

## Reproduce

[Build, test and verification instructions](AGENTS.md) ·
[Research plan](PLAN.md) ·
[SHAKE256 standard (FIPS 202)](https://csrc.nist.gov/pubs/fips/202/final)
