# PheroHash

A learning project: a new experimental hash function (Design A, "κ grid
sponge") from the design doc "New hash function from overlooked math"
(claude.ai artifact 5d3e23a5-f308-4b23-bd84-58006fca8b82). The goal is to
learn Internet-Draft writing, Lean 4 and Rust; nothing here is for real use.

Build, test and run commands are in `AGENTS.md`.

## Layout

- `draft-steele-pherohash-analysis.md`: the results report (informational
  I-D: candidate permutation, proven bounds, limits, future work).
  `HANDOFF.md` says how to complete the remaining 3-round
  certificates (`lean/certify3-rest.sh`) and finalize the report.
- `draft-steele-pherohash.md`: the spec (kramdown-rfc, i-d-template). `make`
  builds `draft-steele-pherohash.html`. `lib/` is the cloned i-d-template; its
  Python venv was created with `uv venv --seed lib/.venv` because the uv-managed
  Python lacks ensurepip.
- `rust/`: implementation, CLI, tests (`cargo test --release`).
- Analysis (not part of the spec): `rust/src/wide.rs` (byte-level reference
  of shift and mix, GF(2) matrices, MDS check, proven bounds),
  `rust/src/analysis.rs` (diffusion, avalanche, beam trail search),
  `rust/src/bounds.rs` (SAT active-column bounds via the CaDiCaL bundled with
  Lean). `examples/report.rs` prints the security summary, `examples/bound.rs`
  checks bounds by SAT. `PLAN.md` is the road map.
- History: commit 391991c holds the first design (v0: alternating κ, leak,
  spread), the offset hill-climb and its journal; they were removed after.
- `lean/`: Lean 4.36.0 model, no Mathlib yet. `lake build` checks proofs and
  the test vectors (`native_decide`). `PheroHash/Exercises.lean` is the
  user's to work through (not imported by the build); help them learn rather
  than filling in every `sorry` unasked. `PheroHash/Certs.lean` and the
  `checkcert` executable check SAT bounds' LRAT proofs from
  `eco cert` (files in `lean/certs/`, ignored by git: they are large).
  `lean/certify.sh ROUNDS diff|lin W DESIGN_FILE OUT_DIR` regenerates and
  checks one certificate per start round; the checked results are kept in
  `hillclimb/certs.tsv`. `eco cubes` and `checkcubes` do the same per cube
  for 3-round bounds (coverage enumerated in Lean). The current candidate is `hillclimb/candidate.txt`
  (E4 8x8 best). A Lean check covers only "this CNF is UNSAT"; the CNF
  encoding the trail model is trusted Rust (tested, not proven).

## Invariants

- End state (PLAN.md): 128-bit security; nothing taken from deployed designs
  (AES, Whirlpool, Keccak, Ascon, ...); novel math combining the automaton
  (κ) with the pheromone (leak and spread); every security claim proven or
  labelled as evidence; security over speed. The current AES/Whirlpool-style
  shift and mix is a temporary baseline to replace.

- The draft appendix, `rust/tests/vectors.rs` and `lean/PheroHash/Vectors.lean`
  hold the same test vectors. Any change to the permutation, constants or
  padding must update all three (`cargo run --release --example vectors`).
- Parameters (κ on columns, shift, the MDS mix coefficients, round constants
  LFSR, padding with domain byte 0x1F, little-endian rate bytes in rows 0-3)
  are defined in the draft; Rust and Lean follow it.
- Toolchain: Lean, Rust, and the CaDiCaL bundled with Lean (LRAT proofs
  checked in Lean). No new solvers; Tamarin/ProVerif only for protocols that
  use the hash. Rounds may grow as far as proofs need: speed is not a goal.
- Searched trail weights are upper bounds, never proofs; only `wide.rs` and
  `bounds.rs` results are proven, and only for single trails.
