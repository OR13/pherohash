# PheroHash

A learning project (Internet-Draft writing, Lean 4, Rust): one small
experimental hash function built from a cellular automaton (the rule κ,
reacting the 8 chemicals inside each cell) and a pheromone layer (hunt,
leak and spread between the 16 cells of a 4 by 4 torus). Nothing here is
for real use. Build, test and run commands are in `AGENTS.md`; the road map
is `PLAN.md`.

The family has two instances: **PH-32** (128-bit state) and **PH-256**
(1024-bit state). The number is a collision-resistance target, half the
sponge capacity, not an established security level. Every result must
identify its instance. Do not add variants or reintroduce components
from deployed designs unless the user asks.

PH-32 is specified in the draft and checked against the Rust and Lean
models. PH-256 has scalar and NEON implementations in `bench/` and
its own structural Lean model in `lean/PheroHash/General/PH256.lean`.
Both implementations use four drift phases; the solver must match that
schedule. Its five shared vectors are checked, but cross-language
equivalence and cryptographic security are not established.

## Layout

- `bench/`: PH-256 (`designs/ph-256.txt`, parameters drawn
  from a fixed seed, then tuned by a search on the trail model) and the speed and memory comparison with SHAKE256
  (`bench/README.md`). A crate of its own, outside CI.

- `draft-steele-pherohash.md`: the only draft. It specifies the algorithm
  and reports what is proven about it (kramdown-rfc, i-d-template; `make`
  builds the `.html` and `.txt`; `lib/` is the cloned template).
- `designs/ph-32.txt`: PH-32's design (moves, drifts, hunts)
  in the one-line form the tools read. Files of an instance are prefixed
  with its name in lower case. `designs/ph-32-rounds.txt`: the round count.
  `designs/ph-32-vectors.txt`: the test vectors. `designs/ph-32-certs.tsv`: the checked
  certificates.
- `tools/gen.py`: writes the parameter tables and test vectors into the
  Rust source, the Lean model and the draft from the `designs/` files.
  `tools/check_draft.py` re-implements the hash from the draft's text
  alone and compares it with the vectors.
  Never edit a block between `BEGIN TABLES`/`END TABLES` or
  `BEGIN VECTORS`/`END VECTORS` by hand.
- `rust/src/lib.rs`: the hash (permutation, inverse, sponge).
  `rust/src/attack.rs` and `rust/examples/attack.rs`: reduced-round
  attack experiments (evidence only, reported in the draft's Evidence
  section).
  `rust/src/eco.rs`: the design tool (the trail model of a design and the
  SAT encoder that proves bounds on it); not part of the hash. `rust/tests/pherohash.rs` checks that the hash's round function is
  the design the tool proves things about.
- `lean/`: Lean 4.36.0, no Mathlib. `PheroHash/Spec.lean` is the reference
  model, `Vectors.lean` checks the shared vectors (`native_decide`),
  `Kappa.lean`, `Proofs.lean` and `Tables.lean` hold κ and its exhaustive
  facts, `Bijection.lean` and `Inverse.lean` prove the permutation a bijection,
  `Linear.lean` and `Masks.lean` that leak and spread are exact on
  differences and on linear masks, `Dependence.lean` that hunt gates of
  different hunts can be dependent (the model charges such a tied pair
  as one gate), `ReactCells.lean` that React is κ on each cell, `Trail.lean` what a
  differential trail and its weight are and that every real pair follows a
  valid one, `LinTrail.lean` the same for masks (a refused step has
  correlation zero), `Bound.lean` and `LinBound.lean` the differential and linear 2-round and
  3-round trail bounds as theorems about those definitions,
  `Bound/Four.lean` and `Bound/LinFour.lean` the differential and linear
  4-round bounds the same way (about 26 GB and 8 GB of stored proofs;
  build their files one at a time), `Sponge.lean`
  that padding is one-to-one and that a collision of sponge states needs
  a collision in the capacity part, `Degree.lean` an upper bound on the
  algebraic degree of one and two rounds (zero sums that certainly exist;
  not a lower bound), `InsideOut.lean` zero sums over 4 rounds built from
  the middle (2 rounds each way, sets of 2^42), `HuntCost.lean` the exact differential cost of Hunt
  (tied gates included), `ReactCost.lean` the differential cost of React
  cell by cell, `Rounds.lean`
  the round-count arithmetic, `Constants.lean` that the constants break
  every translation, `Gates.lean` the cost of a hunt gate, `Encoder.lean` builds the trail-model formulas (`gencnf`),
  `Integral.lean` that the division property finds no integral
  distinguisher on 7 rounds (trails from `tools/integral.py` in
  `Integral/Witness.lean`, checked by `native_decide`), and
  `Certs.lean` with the `checkcert` executable checks LRAT proofs against
  them. `General/` (library `General`) states invertibility, the degree
  rules and the sponge facts for any grid side, number of chemicals and
  design; `General/PH32.lean` shows PH-32 is an instance
  (`enc_permute`) and re-derives its facts from the general theorems.
  `General/PH256.lean` proves PH-256 structural injectivity, padding,
  full-state collision consequences and checks five shared vectors.
  `Security/` proves exact differential and linear summation identities,
  a counterexample to literal full-trail weight probabilities, and XOF
  semantics. `lean/certify.sh` regenerates and checks
  one certificate per start round.

## Invariants

- PH-32 has three descriptions: the draft, `rust/src/lib.rs` and
  `lean/PheroHash/Spec.lean` must agree. PH-256 retains its scalar
  reference and fastest NEON implementation in `bench/`. Change the design only through
  `designs/`, then run `tools/gen.py`, regenerate the vectors and rebuild
  all three (see `AGENTS.md`).
- Nothing taken from deployed designs (AES, Whirlpool, Keccak, Ascon, ...).
- Every security statement is either proven (Lean, or a SAT bound whose
  LRAT proof Lean checked) or labelled as evidence. Searched trail weights
  are upper bounds, never proofs. Proven bounds are for single trails.
- The differential and linear 2-round, 3-round and 4-round bounds are Lean theorems
  about the trail definitions (`Bound.lean`, `LinBound.lean`, proven by
  `bv_decide`; with `Sponge.lean`, `Degree.lean`, `InsideOut.lean`, `Integral.lean` and the files under
  `lean/PheroHash/Bound/` they are a library of their own, `Bounds`,
  because the stored proofs are too large to compile into the executables).
  `Bounds` and `General` are not default targets. CI explicitly builds
  `PheroHash.General.PH256`; `Bounds` is not built in CI.
  After a semantic change to `Trail.lean`, `LinTrail.lean`, the sponge
  or the design, run `lake build Bounds` locally and relevant General
  checks. Do not interpret fixed-permutation model weights as actual
  probability exponents.
- A Lean check of a certificate covers "the formula `Encoder.lean` builds
  is unsatisfiable". That the formula says what the trail model means is
  not proven, so the certificates are only a second check: the argument
  rests on the direct theorems above. The Rust encoder is not trusted,
  only compared (`lean/check_encoder.sh`).
- Toolchain: Lean, Rust, and the CaDiCaL bundled with Lean. No new solvers.
- Security over speed: rounds may grow as far as proofs need.
- Nothing is submitted to the IETF datatracker until the user says so; the
  editor's copy on GitHub Pages is the publication.
