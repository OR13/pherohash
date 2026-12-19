# Working on PheroHash

How to build, test and change the project. Layout and invariants are in
[`CLAUDE.md`](CLAUDE.md); the road map is [`PLAN.md`](PLAN.md).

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
lake build                     # model, proofs, and test vectors via native_decide
lake exe pherohash abc         # 16 bytes of PheroHash from the Lean model
```

`Tables.lean` takes about 5 minutes; it depends only on `Kappa.lean`, so
changes to the specification do not rebuild it.

## Changing the design

The design lives in `designs/pherohash.txt` and `designs/rounds.txt`. After
changing either:

```sh
python3 tools/gen.py --no-draft                                        # tables into Rust and Lean
(cd rust && cargo run -q --release --example vectors > ../designs/vectors.txt)
python3 tools/gen.py                                                   # vectors and tables everywhere
(cd rust && cargo test --release) && (cd lean && lake build) && make
```

`python3 tools/gen.py --check` fails if any generated block is stale.
`python3 tools/check_draft.py` re-implements the hash from the draft's text
alone and compares it with the vectors; run it after any change to the
draft's specification sections. CI runs both. Any change to the design invalidates `designs/certs.tsv`: redo the
certificates.

## The design tool

```sh
cd rust
D=$(cat ../designs/pherohash.txt)
cargo run --release --example eco -- bound 2 "$D"       # exact 2-round bounds
cargo run --release --example eco -- score "$D"
cargo run --release --example eco -- symmetry "$D"
cargo run --release --example eco -- climb 4x4 ITERS SEED   # search; appends to ../hillclimb/eco.tsv
```

## Certificates

```sh
lean/certify.sh ROUNDS diff|lin W designs/pherohash.txt lean/certs/small [START...]
```

writes one CNF and LRAT proof per start round, checks each in Lean and
appends a line to `lean/certs/small/manifest.tsv`; copy the checked lines
into `designs/certs.tsv`. Set `ECO_KNOWN=2,W2` to add the proven 2-round bound `W2`
as extra clauses (needed for 3-round certificates to finish quickly). Proofs (`lean/certs/`) are not kept in git.

`lean/certify3.sh START...` is the 3-round driver for the 512-bit scale-up
design (about 180 GB of disk and 2.3 hours per start round).
