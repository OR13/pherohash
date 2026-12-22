# PH-256.unconfirmed against SHAKE256: speed and memory

PH-256.unconfirmed is PheroHash scaled to SHAKE256's capacity, built only to
compare speed and memory. **Nothing about it is proven or tested for
security.** Its parameters (`../designs/ph-256.txt`) were drawn at random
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
| PH-256.unconfirmed | 34.6 MB/s | 3.70 µs | 30.8 µs | 1822 ns (41.4 ns a round) |
| SHAKE256, portable Rust | 584 MB/s | 0.28 µs | 1.89 µs | 229 ns |
| SHAKE256, OpenSSL | 882 MB/s | 0.24 µs | 1.31 µs | |
| PH-32.unconfirmed (for scale) | 6.3 MB/s | 20.3 µs | 173 µs | 1287 ns |

- **Speed.** PH-256 is about 17 times slower than a plain SHAKE256 in
  the same style of code, and 25 times slower than OpenSSL's (which uses
  the processor's SHA-3 instructions; `openssl speed` gives 901 MB/s). Two
  things add up: each PH-256 round costs about 4 times a Keccak round
  (41 against about 9.5 ns: leak updates the rows one after another, so
  little runs in parallel), it runs 44 rounds against 24, and it takes
  64 bytes per permutation against 136. Rounds are the lever: at 24 rounds
  PH-256 would still be about 9 times slower than portable SHAKE256.
- **Memory.** The working state is 128 bytes for PH-256 and 200 for
  SHAKE256; PH-256's whole incremental hasher, buffer included, is 200
  bytes. Peak process memory for hashing a 1 MiB message was the same for
  all of them (4.9 MB resident, the message and program dominating).
- **What is compared.** The PH-256 code has every move as a constant and
  no hand tuning beyond that; the portable SHAKE256 is a textbook Keccak
  in the same style, checked against OpenSSL and the FIPS 202 example.
  PH-32's code computes its moves at run time, so its figures are not
  comparable per bit.

## Run

```sh
cd bench
cargo run --release                          # checks, then the table
/usr/bin/time -l target/release/pherohash-bench rss PH-256   # peak memory
```

`OPENSSL_DIR` points at OpenSSL (default `/opt/homebrew/opt/openssl`).
