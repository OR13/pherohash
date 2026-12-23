![PheroHash](docs/pherohash-banner.jpg)

# PheroHash

An experimental family of sponge hash functions built from a cellular
automaton and pheromones, for studying cryptographic design and formal
verification in the open.

**Research only. Neither instance has established cryptographic security.
Do not use PheroHash to protect data.**

| | PH-32 | PH-256 |
|---|---:|---:|
| Grid | 4 × 4 | 8 × 8 |
| Chemicals per cell | 8 | 16 |
| Internal state | 128 bits | 1024 bits |
| Rate | 64 bits | 512 bits |
| Capacity | 64 bits | 512 bits |
| Rounds | 44 | 44 |
| Classical collision-resistance target | 32 bits | 256 bits |

The number in each name is half the capacity, not a demonstrated
security strength. Both instances produce extendable outputs.
For an ideal-permutation sponge, the generic collision target is
`min(output_bits/2, capacity/2)`: PH-256 requires at least a
64-byte output to target 256-bit collision resistance. The
actual fixed permutations have not been proven to achieve these targets.

**[Read the Internet-Draft](https://OR13.github.io/pherohash/draft-steele-pherohash.html)**
(complete specification and test vectors for both instances).

## What is proven

- Both reference permutations are bijective, their padding is injective
  and their sponge structure is machine-checked.
- PH-32 has checked four-round differential and linear model weights of
  at least 40 and 38, respectively; 44-round model weights are at least
  440 and 418.
- PH-256 has a checked 44-round differential model weight of at least
  220, local exact counts, signed linear composition and structural
  word-model refinement.
- Exact local counting and composition results do not assume independent
  round probabilities. Summed model weights are not actual
  fixed-permutation probability exponents.
- PH-256 has conditional generic sponge bounds under an ideal permutation
  and a real-to-ideal transfer with an explicit unproved distinguishing
  advantage premise.

The principal fixed-design audit checks **74 named theorems** against
Lean's standard logical axiom allowlist. Actual multi-round aggregate
bounds sufficient to establish numerical hash security remain open.
Rust and ARM64 NEON conformance is tested, not compiler-verified.

See [the fixed-design research summary](docs/fixed-design-security-summary.md)
and the draft's detailed proof appendices for theorem scope, reproducibility
and limitations.

## Performance

Apple M1 Max, one thread, 1 MiB input, 64-byte output:

| Implementation | Throughput |
|---|---:|
| PH-32 | 9.5 MB/s |
| PH-256, scalar | 36.3 MB/s |
| PH-256, ARM64 NEON | 57.3 MB/s |
| SHAKE256, portable Rust | 607.9 MB/s |
| SHAKE256, OpenSSL | 893.1 MB/s |

Working state sizes: PH-32 16 bytes, PH-256 128 bytes, SHAKE256 200
bytes. Peak process memory was comparable; state size is not total
memory. [Benchmark methodology](bench/README.md).

## Reproduce

The specification, original design files and verification code use the
same two fixed instances.

- [PH-32 parameters](designs/ph-32.txt) · [vectors](designs/ph-32-vectors.txt)
- [PH-256 parameters](designs/ph-256.txt) · [vectors](designs/ph-256-vectors.txt)

PH-32 is the Rust library and CLI; PH-256's scalar and NEON implementations
are in the benchmark crate. Run:

```sh
python3 tools/gen.py --check
python3 tools/check_draft.py
(cd rust && cargo test --release)
(cd lean && lake build PheroHash.Security.TranscriptAudit)
(cd bench && cargo run --release)
```

[Build and verification instructions](AGENTS.md) · [Research plan](PLAN.md) ·
[SHAKE256 standard (FIPS 202)](https://csrc.nist.gov/pubs/fips/202/final)


## License

The original implementation, Lean proofs, benchmarks, and associated
repository documentation are available under the [MIT License](LICENSE.md).
The Internet-Draft retains its applicable IETF copyright and legal notices;
third-party materials retain their own licensing terms. See
[CONTRIBUTING.md](CONTRIBUTING.md).
