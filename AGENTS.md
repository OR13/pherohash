# Working on PheroHash

How to build, test and run the project. Layout, invariants and the rules for
what may change are in [`CLAUDE.md`](CLAUDE.md); the road map is
[`PLAN.md`](PLAN.md).

## Drafts

```sh
make          # builds the .html and .txt of both drafts
```

The first `make` clones
[i-d-template](https://github.com/martinthomson/i-d-template) into `lib/`.
Pushing to `main` updates the editor's copies on GitHub Pages (the
`gh-pages` branch):

- <https://OR13.github.io/pherohash/draft-steele-pherohash.html> (specification)
- <https://OR13.github.io/pherohash/draft-steele-pherohash-analysis.html> (analysis)

Neither draft has been submitted to the IETF datatracker.

## Rust

```sh
cd rust
cargo test --release
cargo run --release --example vectors         # regenerate the test vectors
cargo run --release --example report          # proven bounds, diffusion, trail search
cargo run --release --example bound -- 2      # SAT check of the 2-round bound
echo -n abc | cargo run --release -q          # PheroHash-256
cargo run --release -q -- -l 64 some-file     # 64 bytes of XOF output
```

The SAT tests run the CaDiCaL bundled with the Lean toolchain (found under
`~/.elan/toolchains`, or set `CADICAL`), so install Lean first.

## Lean

Install [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake build                     # spec, proofs, and test vectors via native_decide
lake exe pherohash abc         # PheroHash-256 from the Lean model
```

`PheroHash/Exercises.lean` holds theorems for the project owner to prove; it
is not imported by the build. Do not fill in its `sorry`s unasked.

## Certificates

```sh
lean/certify.sh ROUNDS diff|lin W DESIGN_FILE OUT_DIR   # one certificate per start round
lean/certify3.sh START...                               # 3-round differential, per start
```

A 3-round start needs about 180 GB of free disk, 26 GB of memory and 2.3
hours. Checked results are in `hillclimb/certs.tsv` and
`hillclimb/certs3.tsv`; the proofs themselves (`lean/certs/`) are not kept
in git.

## Test vectors

The draft appendix, `rust/tests/vectors.rs` and
`lean/PheroHash/Vectors.lean` hold the same vectors. A change to the
permutation, constants or padding must update all three.
