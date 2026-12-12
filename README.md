# PheroHash

An experimental extendable-output hash function: a sponge whose 512-bit
permutation is a wide-trail design on an 8 by 64 grid of bits: the degree-3
cellular automaton rule κ acts as an 8-bit S-box on every column, followed by
a column shift and an MDS mix over GF(2^8). Its differential and linear trail
bounds are proven (512 bits by 12 and 16 rounds); that is not a proof of
security.

**Do not use this to protect real data.** It has had no public cryptanalysis.

| Directory | What |
|---|---|
| [`draft-steele-pherohash.md`](draft-steele-pherohash.md) | The specification, as an Internet-Draft (kramdown-rfc) |
| [`rust/`](rust) | Rust implementation, CLI and known-answer tests |
| [`lean/`](lean) | Lean 4 reference model, proofs and exercises |
| [`PLAN.md`](PLAN.md) | What is proven, what is not, and the next steps |

The Rust tests, the Lean `Vectors.lean` checks and the draft's appendix share
the same test vectors, so the three must agree.

## The draft

* [Editor's Copy](https://OR13.github.io/pherohash/#go.draft-steele-pherohash.html)
* [Individual Draft](https://datatracker.ietf.org/doc/html/draft-steele-pherohash) (not yet submitted)
* [Compare Editor's Copy to Individual Draft](https://OR13.github.io/pherohash/#go.draft-steele-pherohash.diff)

Build locally with:

```sh
make          # draft-steele-pherohash.html and .txt
open draft-steele-pherohash.html
```

The first `make` clones [i-d-template](https://github.com/martinthomson/i-d-template)
into `lib/`. Pushing to `main` updates the editor's copy on GitHub Pages
(enable Pages for the `gh-pages` branch once it exists).

## Rust

```sh
cd rust
cargo test --release
cargo run --release --example vectors
cargo run --release --example report          # proven bounds, diffusion, trail search
cargo run --release --example bound -- 2      # SAT check of the 2-round bound
echo -n abc | cargo run --release -q            # PheroHash-256
cargo run --release -q -- -l 64 some-file       # 64 bytes of XOF output
```

## Lean

Install [elan](https://github.com/leanprover/elan) (the Lean version
manager), then:

```sh
cd lean
lake build                     # spec, proofs, and test vectors via native_decide
lake exe pherohash abc         # PheroHash-256 from the Lean model
```

Open the `lean` folder in VS Code with the `lean4` extension to step through
proofs. `PheroHash/Exercises.lean` holds the next theorems to prove, roughly
easiest first.
