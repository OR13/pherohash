# PheroHash

A learning project: a new experimental hash function (Design A, "κ grid
sponge") from the design doc "New hash function from overlooked math"
(claude.ai artifact 5d3e23a5-f308-4b23-bd84-58006fca8b82). The goal is to
learn Internet-Draft writing, Lean 4 and Rust; nothing here is for real use.

## Layout

- `draft-steele-pherohash.md`: the spec (kramdown-rfc, i-d-template). `make`
  builds `draft-steele-pherohash.html`. `lib/` is the cloned i-d-template; its
  Python venv was created with `uv venv --seed lib/.venv` because the uv-managed
  Python lacks ensurepip.
- `rust/`: implementation, CLI, tests (`cargo test --release`).
- `rust/src/analysis.rs`, `rust/examples/score.rs`: design scoring and the
  offset hill-climb (not part of the spec). `hillclimb/` holds its log, best
  variant and journal; `PLAN.md` is the road map; `/loop /hillclimb` drives it.
- `rust/src/bounds.rs` (SAT trail bounds via the CaDiCaL bundled with Lean,
  `examples/bound.rs`) and `rust/src/wide.rs` (byte-level reference of the
  shift and mix, matrices, proven bounds).
- `lean/`: Lean 4.36.0 model, no Mathlib yet. `lake build` checks proofs and
  the test vectors (`native_decide`). `PheroHash/Exercises.lean` is the
  user's to work through (not imported by the build); help them learn rather
  than filling in every `sorry` unasked.

## Invariants

- The draft appendix, `rust/tests/vectors.rs` and `lean/PheroHash/Vectors.lean`
  hold the same test vectors. Any change to the permutation, constants or
  padding must update all three (`cargo run --release --example vectors`).
- Parameters (κ on columns, shift, the MDS mix coefficients, round constants
  LFSR, padding with domain byte 0x1F, little-endian rate bytes in rows 0-3)
  are defined in the draft; Rust and Lean follow it. The wide-trail design
  replaced v0 (alternating κ, leak, spread) on 2026-12-12; v0's files are in
  `archive/v0/` and v0 remains available as `analysis::Params::v0()`.
  Spec.lean keeps v0's leak/spread definitions for the user's exercises.
