# PheroHash

A learning project (Internet-Draft writing, Lean 4, Rust): one small
experimental hash function built from a cellular automaton (the rule κ,
reacting the 8 chemicals inside each cell) and a pheromone layer (hunt,
leak and spread between the 16 cells of a 4 by 4 torus). Nothing here is
for real use. Build, test and run commands are in `AGENTS.md`; the road map
is `PLAN.md`.

The project has one algorithm. It is kept small (128-bit state) so that it
can be tested and proven thoroughly. Do not scale it up, add variants or
reintroduce components from deployed designs unless the user asks.

## Layout

- `draft-steele-pherohash.md`: the only draft. It specifies the algorithm
  and reports what is proven about it (kramdown-rfc, i-d-template; `make`
  builds the `.html` and `.txt`; `lib/` is the cloned template).
- `designs/pherohash.txt`: the design (moves, drifts, hunts) in the one-line
  form the tools read. `designs/rounds.txt`: the round count.
  `designs/vectors.txt`: the test vectors. `designs/certs.tsv`: the checked
  certificates.
- `tools/gen.py`: writes the parameter tables and test vectors into the
  Rust source, the Lean model and the draft from the `designs/` files.
  `tools/check_draft.py` re-implements the hash from the draft's text
  alone and compares it with the vectors.
  Never edit a block between `BEGIN TABLES`/`END TABLES` or
  `BEGIN VECTORS`/`END VECTORS` by hand.
- `rust/src/lib.rs`: the hash (permutation, inverse, sponge).
  `rust/src/eco.rs`: the design-space tool (generic designs on 16 or 64
  cells, the trail model, the SAT encoder, the search); not part of the
  hash. `rust/tests/pherohash.rs` checks that the hash's round function is
  the design the tool proves things about.
- `lean/`: Lean 4.36.0, no Mathlib. `PheroHash/Spec.lean` is the reference
  model, `Vectors.lean` checks the shared vectors (`native_decide`),
  `Kappa.lean`, `Proofs.lean` and `Tables.lean` hold κ and its exhaustive
  facts, `Certs.lean` with the `checkcert` and `checkcubes` executables
  checks LRAT proofs of SAT bounds. `lean/certify.sh` regenerates and checks
  one certificate per start round.
- `designs/scaleup-8x8.txt` with its `-certs*.tsv` files: a 512-bit design
  of the same kind and its Lean-checked bounds, kept as the starting point
  for a later, larger version. It is not a hash and has no round count.
- `hillclimb/`: the search log (`eco.tsv`) and lab journal (`JOURNAL.md`).
  They include earlier designs that are no longer in the tree.

## Invariants

- One algorithm, three descriptions: the draft, `rust/src/lib.rs` and
  `lean/PheroHash/Spec.lean` must agree. Change the design only through
  `designs/`, then run `tools/gen.py`, regenerate the vectors and rebuild
  all three (see `AGENTS.md`).
- Nothing taken from deployed designs (AES, Whirlpool, Keccak, Ascon, ...).
- Every security statement is either proven (Lean, or a SAT bound whose
  LRAT proof Lean checked) or labelled as evidence. Searched trail weights
  are upper bounds, never proofs. Proven bounds are for single trails.
- A Lean check of a certificate covers only "this CNF is unsatisfiable";
  the CNF encoding of the trail model is trusted Rust (tested, not proven)
  until `PLAN.md` step B is done.
- Toolchain: Lean, Rust, and the CaDiCaL bundled with Lean. No new solvers.
- Security over speed: rounds may grow as far as proofs need.
- Nothing is submitted to the IETF datatracker until the user says so; the
  editor's copy on GitHub Pages is the publication.
