# Fixed PheroHash design: closing research summary

**Status, 2026-12-23:** PH-32 and PH-256 are complete as reproducible,
experimental fixed designs. Their names denote classical collision-resistance
targets, not demonstrated security strengths. Neither is suitable for
protecting data. This summary closes the current fixed-design proof
programme at its checked frontier; it is not a claim that cryptanalysis is
exhausted or that all future research is complete.

The final fixed-design proof checkpoint is
[576a582](https://github.com/OR13/pherohash/commit/576a582662b2033b60d08b1695f1697a957ce132):
74 principal Lean theorems passed the logical-axiom audit; hosted
[Rust and Lean CI](https://github.com/OR13/pherohash/actions/runs/51364746173)
and the [editor draft](https://or13.github.io/pherohash/draft-steele-pherohash.html)
deployment passed. The subsequent parameterized research is archived in Git history and is not part of either fixed instance.

## Frozen experimental instances

| Property | PH-32 | PH-256 |
|---|---:|---:|
| Grid × chemicals | 4 × 4 × 8 | 8 × 8 × 16 |
| State, rate, capacity (bits) | 128, 64, 64 | 1024, 512, 512 |
| Rounds | 44 | 44 |
| Comparison digest | 64 bytes | 64 bytes |
| Classical collision target from capacity | 32 bits | 256 bits |
| Concrete security strength | Not established | Not established |

Normative parameters remain in `designs/ph-32.txt` and
`designs/ph-256.txt`. The original vectors and mathematical algorithms are unchanged;
implementation-only optimization is checked against the reference.

## What is established

- **Functional and mathematical correctness.** Injective padding, bijective
  permutations, exact model-level absorption and XOF semantics. The PH-256
  permutation is bijective with a kernel-checked React graph certificate,
  independent of a native solver axiom; the complete word model refines the
  mathematical XOF for every message and output length. Scalar Rust matched
  1,220 full-state and 104 XOF synthetic fixtures, including streaming chunk
  checks. Shared vectors also cover NEON, but Rust and its compiler are not
  formally verified by that result.
- **Conditional ideal-permutation security.** Exact finite lazy-sampling
  reductions cover forward and inverse fresh primitive queries, collision,
  preimage and second-preimage winning events. At most 2^254 fresh queries
  gives at most 1/8 ideal-model success in the proved conservative bounds.
  For the concrete covered transcript, an explicit assumed monitor
  distinguishing advantage of at most 1/8 then gives at most 1/4 success.
  The actual fixed permutation has **not** been shown to satisfy that
  advantage assumption.
- **Trail and aggregate bounds.** PH-32 four-round differential and linear
  model weights are at least 40 and 38 bits, respectively. PH-256 has
  checked reduced-window model bounds, exact local count and composition
  results, and 44-round model weight bounds. A model weight is not a
  probability exponent for the actual hash. No full multi-round
  actual differential/linear hull bound establishes the security target.
- **Restricted actual results.** Full-round capacity fingerprints on the
  union of 32 disjoint 16-bit first-block slices separate all 2,097,121
  inputs in that union. For the two-round row-6 plane, 2,080 verified
  one-/two-bit direction certificates give a radius-one packing bound:
  every capacity fiber has at most floor(2^64/65) members. This is not
  a full-round hash bound. A separate uniform-target preimage theorem
  proves success at most 2^-256 for any precommitted range of at most
  2^256 candidates; arbitrary computational strategies are excluded.
- **Limits of the security definition.** An unrestricted universal
  computational lower bound for a single public compressing function
  cannot be true when arbitrary literal-output programs are allowed to
  contain precomputed answers. The counting proof does not compute
  colliding messages or constitute a practical break. A meaningful
  concrete work estimate requires a specified adversarial model and
  evidence or a justified hardness assumption.

## What remains expressly unproved

- A 256-bit classical collision, preimage or second-preimage work factor
  against the actual PH-256 public fixed permutation.
- Indistinguishability of the actual permutation from a uniform permutation,
  general multi-round differential/linear hull bounds strong enough to
  imply full sponge security, and an exhaustive assessment of other
  cryptanalytic approaches.
- A source-language/assembly/compiler refinement proof for Rust and NEON.
- Quantum security levels. These require their own model.

These are honest residual research questions, not findings of practical
full-round collision or preimage methods.

## Implementation closeout

- PH-32 is the portable Rust library and CLI. The optimized path evaluates
  the same four drift phases with fixed row indices. A 10,000-state
  independent reference comparison and all original vectors pass.
- PH-256 retains the portable scalar reference and ARM64 NEON optimized
  implementation in the benchmark crate. The benchmark verifies agreement
  on 10,000 deterministic test states and multiple XOF boundary cases.
- No change to the specified permutations, padding, rounds, rate,
  capacity, or vectors. The state sizes are 16 and 128 bytes respectively.
- State size is not the entire process footprint; measured throughput and
  resident memory are reported separately in the [benchmark](../bench/README.md).
- The primary fixed proof audit retains all 74 principal theorems.
  No finite list of tested implementations establishes global speed
  optimality or a compiler-refinement theorem.

## Publication and follow-up

The editor draft may be retained as a record of the construction and
machine-checked analysis. Do not label either fixed design as a recommended
production hash, or claim demonstrated numerical strength. No Datatracker
submission is authorized by this summary. If a draft review proceeds,
external cryptanalysis and reproducibility review would be appropriate.

The exploratory constructions have been removed from the active source
tree, build, benchmark and draft. The separate mathematical research
is reproducible at the historical Git checkpoint
[7263df9](https://github.com/OR13/pherohash/commit/7263df975018122b1b50ac19bfcf6b47845126ac);
no candidate was adopted. Only PH-32 and PH-256 remain in the maintained
project. This preserves the original proof and implementation results
without implying that any abandoned alternative is supported.
