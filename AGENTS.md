# Working on PheroHash

PheroHash has two instances: **PH-32**, the formally studied instance,
and **PH-256**, the larger benchmark instance. Their names indicate
collision-resistance targets, not established security. Layout and
invariants are in [`CLAUDE.md`](CLAUDE.md); the road map is
[`PLAN.md`](PLAN.md).

## Draft

```sh
make          # builds draft-steele-pherohash.html and .txt
```

The first `make` clones
[i-d-template](https://github.com/martinthomson/i-d-template) into `lib/`.
Pushing to `main` updates the editor's copy on GitHub Pages:
<https://OR13.github.io/pherohash/draft-steele-pherohash.html>. Nothing has
been submitted to the IETF datatracker.

## Rust

```sh
cd rust
cargo test --release
echo -n abc | cargo run --release -q          # 32 bytes of PheroHash output
cargo run --release -q -- -l 64 some-file     # 64 bytes of output
```

The SAT tests run the CaDiCaL bundled with the Lean toolchain (found under
`~/.elan/toolchains`, or set `CADICAL`), so install Lean first.

## Lean

Install [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake build                     # model, proofs, security identities, vectors
lake build General             # size-independent theorems and PH-32/PH-256 instances
lake build PheroHash.General.PH256 # PH-256 structural model and five vectors (also CI)
lake build Bounds              # trail bounds, sponge, degree and integral facts (Bound.lean,
                               # LinBound.lean, Sponge.lean, Degree.lean, InsideOut.lean, Integral.lean,
                               # Bound/Four.lean, Bound/LinFour.lean);
                               # not a default target, not in CI. Without the 4-round
                               # files: a few minutes, about 4 GB of proofs under .lake.
                               # The 4-round files (Bound/Four0, Four1b, Four2, Four3)
                               # each take about 35 minutes and 43 GB of memory and store
                               # 6 to 7 GB: build them first, one at a time, with
                               # lake build PheroHash.Bound.Four0 (and so on). The linear
                               # ones (Bound/LinFour0, LinFour1, LinFour2, LinFour3c) take
                               # about 10 minutes, 16 GB of memory and 2 GB each
lake exe pherohash abc         # 16 bytes of PheroHash from the Lean model
```

`Tables.lean` takes about 5 minutes; it depends only on `Kappa.lean`, so
changes to the specification do not rebuild it.

## Changing the design

The design lives in `designs/ph-32.txt` and `designs/ph-32-rounds.txt`. After
changing either:

```sh
python3 tools/gen.py --no-draft                                        # tables into Rust and Lean
(cd rust && cargo run -q --release --example vectors > ../designs/ph-32-vectors.txt)
python3 tools/gen.py                                                   # vectors and tables everywhere
(cd rust && cargo test --release) && (cd lean && lake build) && make
```

`python3 tools/gen.py --check` fails if any generated block is stale.
After a design change, also rerun `python3 tools/integral.py` (about 10 minutes on all
cores): it rewrites the division trails in `lean/PheroHash/Integral/Witness.lean`.
`python3 tools/check_draft.py` re-implements the hash from the draft's text
alone and compares it with the vectors; run it after any change to the
draft's specification sections. CI runs both. Any change to the design invalidates `designs/ph-32-certs.tsv`: redo the
certificates.

## The design tool

```sh
cd rust
D=$(cat ../designs/ph-32.txt)
cargo run --release --example eco -- bound 2 "$D"       # exact 2-round bounds
cargo run --release --example eco -- symmetry "$D"
cargo run --release --example eco -- windows 3 diff "$D" # exact bounds up to 3 rounds
cargo run --release --example attack -- avalanche       # reduced-round experiments (evidence only):
                                                        # avalanche, trail 2, trail 3, scan, zerosum, preimage, collision
```

## Certificates

```sh
lean/certify.sh ROUNDS diff|lin W designs/ph-32.txt lean/certs/ph-32 [START...]
```

builds each formula in Lean (`gencnf`), has CaDiCaL write an LRAT proof per
start round, checks each proof in Lean against the Lean-built formula and
appends a line to `lean/certs/ph-32/manifest.tsv`; copy the checked lines
into `designs/ph-32-certs.tsv`. Certificates use the plain model: `ECO_KNOWN` affects only the search
commands (`windows`, `prove`), not `cert` or `cnf`. Proofs (`lean/certs/`) are not kept in git.

## Benchmark (PH-256 against SHAKE256)

`bench/` is a crate of its own. CI checks the model schedule and scalar
vectors; the NEON timing benchmark runs on ARM64. It links OpenSSL's
libcrypto (`OPENSSL_DIR`, default `/opt/homebrew/opt/openssl`).

```sh
cd bench && cargo run --release
```

Results and caveats are in `bench/README.md`.
Run `cargo test --release --bin trail` and
`cargo run -q --release --bin vectors256 | diff - ../designs/ph-256-vectors.txt`
from `bench/` for phase alignment and the shared vectors; the vector tool
also tests NEON on ARM64.
