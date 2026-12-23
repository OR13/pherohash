![PheroHash](docs/pherohash-banner.jpg)

PheroHash is an experimental family of sponge hash functions built from a
cellular automaton and pheromones. It provides a research target for
designing, formally analysing and attacking a hash without targeting
deployed cryptography.

**Research only. Neither instance has established security. Do not use
PheroHash to protect data.**

| | PH-32 | PH-256 |
|---|---:|---:|
| Grid | 4 × 4 | 8 × 8 |
| Chemicals per cell | 8 | 16 |
| Internal state | 128 bits | 1024 bits |
| Rate | 64 bits | 512 bits |
| Capacity | 64 bits | 512 bits |
| Rounds | 44 | 44 |
| Collision-resistance target | 32 bits | 256 bits |
| Status | Lean-checked structural and trail results | Lean-checked structure; benchmarks and solver evidence |

The number in each name is half the sponge capacity: a collision-resistance
target, not a claim that the instance achieves it.

The fixed-design proof programme is summarized at its checked frontier
in [Fixed PheroHash design: closing research summary](docs/fixed-design-security-summary.md).
Parameterized construction research proceeds separately; no established
security level is claimed for the fixed instances.

## PH-32: formal analysis

Each round reacts the chemicals inside each cell, moves them between
cells, and adds a round constant. The draft specifies PH-32; the Rust
implementation and Lean model agree on the test vectors.

The strongest Lean-checked results are:

- The permutation is bijective; padding is injective.
- Every four consecutive rounds have differential trail weight at least
  40 bits and linear trail weight at least 38 bits in the model.
- Over 44 rounds, the model weights are at least 440 and 418 bits.
  A concrete three-round trail weighs 164, but its actual probability
  is at least 2^-128. Model weights therefore cannot be treated as
  literal fixed-permutation probability exponents.
- Exact uniform-state React differential counts factor across cells;
  Hunt differential counts are exactly `2^(128-huntWeight)` for valid
  steps. Every realized multi-round trail count is bounded by each
  local count, without assuming independence.
- Actual React signed linear correlations also factor across cells;
  their absolute normalized magnitude is at most `2^-k` for k active
  input-mask cells. The entire Hunt layer also factors into local
  signed coefficients; the bound matches half its model weight and
  tied-mask violations cancel the whole-Hunt coefficient.
- Lean proves the exact partition of endpoint differential counts and
  the exact signed Walsh composition identity for linear correlations.
  These identities require no round-independence assumption; bounds
  on multi-round aggregate sums remain open. A one-round differential
  hull has probability at most `(144/256)^k` for k active cells, now
  checked in Lean.
- Two distinct messages that leave the sponge in the same state must
  encounter a capacity collision or a return to the starting state.
- Four-round zero-sum partitions exist. The division-property analysis
  finds no integral distinguisher on seven or more rounds; that does not
  exclude other methods.

The 64-bit capacity limits the generic collision-resistance target to
32 bits even with an ideal permutation. No overall security claim follows
from the theorems above.

**[Read the editor's draft](https://OR13.github.io/pherohash/draft-steele-pherohash.html)**

## PH-256: scaling and performance

PH-256 uses the same family construction at a larger size and matches
SHAKE256's 512-bit capacity. Its own Lean model verifies permutation
injectivity, padding and the full-state collision condition. Five shared
known-answer vectors agree across Lean, scalar Rust and ARM64 NEON,
including padding and squeeze boundaries. The Lean table evaluator is
proven equivalent to the structural sponge output for every message
and length; XOF length, prefix consistency, first-rate-block bit
serialization, and the 64-byte digest/capacity collision decomposition
are verified in `Security/PH256Goals.lean`. These are not hardness bounds.
Its React layer has a
separate Lean proof of exact 64-cell differential count factorization
and a uniform-state probability bound of `2^(-2k)` for k active
cells, using a certified eight-bit projected table rather than
extrapolating the PH-32 constants. The actual ordered Hunt layer
has exact uniform-input gate-trace probabilities `2^-h` for realized
traces, where h is active gates minus tied pairs; all five tie types
are covered. Its signed React correlation factorizes across cells
and has absolute magnitude at most `2^-k` for k active input masks.
These new proofs establish local costs, not their product across
rounds. PH-256 also has actual full-trace bounds by each local
population, an unconditional one-round endpoint differential bound
`(3/4)^k`, exact signed Walsh composition and exact whole-Hunt signed
factorization and magnitudes: zero or `2^-Q` for the selected-edge
forest matching cost Q. PH-256 now has a semantic coverage theorem
for every nonzero real differential trace window, including the
initial-cell normalization and exact local charge convention.
Twelve concrete normalized trace witnesses satisfy the Rust CNF
clauses; universal Rust-to-Lean/DIMACS equivalence remains open.
The exact multi-round endpoint count is the sum of realized full-trace
fibers, with an upper bound summing each fiber's minimum local
population. This bound is not yet numerically useful for the full
permutation; multi-round security remains open.

The actual cut partition bounds a multi-round endpoint hull by a sum
of minima of prefix and suffix marginal counts. Certified partial
cuts can reduce an endpoint bound without enumerating every difference.
The projection-multiplicity theorem gives a separate explicit
sufficient target: absence of five distinct inputs sharing 766
retained bits and producing the same endpoint difference implies
actual endpoint probability at most 2^-256. The exclusion is not
proved for full rounds. A one-round counterexample to the sufficient
criterion is checked in Lean; run the bounded scalar diagnostic with
`cd bench && cargo run --release --bin projection256`.
An actual-state CNF compiler now has verified satisfying-extension
theorems for arbitrary round prefixes and the true endpoint
difference. A concrete five-state query accepts the known pinned
one-round witness and rejects those particular inputs at two rounds
with a checked LRAT certificate. Reproduce with
`sh lean/check_projection256.sh`. The complete unpinned query coverage theorem now composes all
constraints with the exact actual derivative circuits. A checked
unpinned UNSAT certificate would establish the conditional endpoint
probability target; no full-round exclusion certificate exists. The lossless ordered and
compact variants canonically sort omitted bits, use adjacent
comparators and share the common retained bits. The compact
one-round query reduces 129024 variables to 119852 and 470011
clauses to 442477 while preserving the verified certificate
implication. The unpinned two-round search remains inconclusive.
No hash security level follows from these conditional theorems.

The trail solver now matches the implementation's four-phase drift
schedule. A concrete Lean PH-256 DIMACS encoder matches Rust byte for
byte on 24 parameter combinations. Twelve two-round UNSAT certificates
for model weight below 8, 9 and 10 (all four starts) were generated with CaDiCaL
and checked against the Lean-generated formulas using the sound LRAT
checker. Reproduce with `sh lean/check_encoder256.sh --certify`.
The whole-window theorem transfers these certificates to the model
weight of every nonzero realized two-round difference trace. This is
not a 2^-10 differential probability bound. The verified additive
composition (PH256WindowBounds.realized_full44_bound10) uses the four
start-phase certificates and nonzero preservation through bijective
prefixes, proving an accumulated model weight of at least 220 over
44 rounds (22 disjoint two-round windows). The cut Hunt charges
are nonnegative and discarded by this lower bound. No independence
assumption or full-hash security claim is made. The separate
certified_trace_population theorem transports the strongest guaranteed
local exponent, not the sum; the threshold of 10 yields a conservative
1/16 upper probability bound on a specified realized full trace,
not on the total endpoint differential. An earlier bounded
recheck found two-round trails of model weight at most 16 at all four
phases; checks for weight at most 15 timed out.

The actual Lean encoder's free-variable allocation, arbitrary OR/XOR
gadgets, relaxed gate, tied-reader charge, and PH-256 initial/state
activity constructions now have universal satisfying-extension proofs.
Those witnesses connect to the same CNF semantics as the LRAT checker.
The full sequential cardinality counter now has an exact iff theorem:
a satisfying extension exists precisely when the input count is at
most the bound, including signed or repeated literals and boundary
cases. Every ordered PH-256 Leak and Spread row update now has a
universal satisfying extension with the exact propagated difference,
and these compose across the complete linear tail. The actual 64
React activity equality pairs have an exact iff proof, and their
duplicated cost literals count exactly twice the active cells.
The full PH-256 Hunt encoder now has a universal witness for every
admitted gate trace. The static repeated-read schedule is checked
against the aligned gate graph and exact charge; all eight gates and
64 cells compose to the correct Hunt endpoint and total cost. The
post-React composition theorem joins the generated Hunt and linear
results. The full window construction now proves that every admitted
semantic trace has a satisfying assignment to the actual Lean formula
whenever its model weight is at or below the encoded cap. Consequently any checked
LRAT certificate excludes realized traces below its threshold for any
round window (PH256WindowWitness.actual_weight_lower_bound). This is
a one-way coverage proof for the Lean generator, not an exhaustive
Rust equivalence proof or a multi-round probability bound. The refactoring
preserved all 24 PH-32 recorded CNFs and all checked PH-256 CNFs exactly.

The earlier three-round result at start zero (weight at most 45) is
historical model evidence, not a proven minimum. Neither structural
proofs nor solver evidence establish a security level.

Latest benchmark (Apple M1 Max, single thread, 1 MiB input, 64-byte output):

| Implementation | Throughput |
|---|---:|
| PH-32 | 6.5 MB/s |
| PH-256, NEON | 58.3 MB/s |
| SHAKE256, portable Rust | 611.1 MB/s |
| SHAKE256, OpenSSL | 914.2 MB/s |

PH-256's internal state is 128 bytes compared with SHAKE256's 200 bytes.
See the [benchmark and solver methodology](bench/README.md).

## Reproduce

[Build, test and verification instructions](AGENTS.md) ·
[Research plan](PLAN.md) ·
[SHAKE256 standard (FIPS 202)](https://csrc.nist.gov/pubs/fips/202/final)

### Generic sponge security model

`PheroHash.Security.PH256Transcript` proves deterministic reductions for
64-byte collisions, second preimages, and fixed-target preimages. In an
explicit uniform, fresh-forward-output sampling model with q outputs,
collision and covered second-preimage probability is bounded by
q(q+1)2^512/(2^1024-q+1); fixed-target preimage probability is bounded by
q2^512/(2^1024-q+1). The collision bound is at most 1/8 for q ≤ 2^254.
These are generic ideal-model counting results, not a proof of security
of the actual PH-256 permutation.

`PH256MixedTranscript` extends the argument to adaptive fresh forward
and inverse queries. `PH256Completions` verifies the equal completion
counts and unique consistent branch of lazy ideal permutation sampling.
The collision and covered second-preimage bound remains the same; the
fixed-target preimage bound adds q2^512 to the numerator, giving at most
1/8 for q ≤ 2^254. These are ideal-query-model results, not security
bounds for the fixed public permutation.

`PH256CapacityBridge` gives an explicit real-construction attack
reduction: equal capacities after two distinct first rate blocks
can be merged with a compensating second block and identical padding
to yield a full-state collision. It does not exhibit such a collision
for the actual full-round permutation.

### Restricted actual capacity analysis

Lean proves that the one-round capacity map is constant on the full
64-bit row-6 input plane; after two rounds its rows 8 and 9 remain
constant. The exact anchored SAT encoder excludes all nonzero row-6
inputs from the zero anchor's capacity fiber after two rounds, with a
checked UNSAT certificate; a one-bit slice also has a checked
full-44-round certificate. A verified batched evaluator and independent
scalar Rust check all 32 disjoint 16-bit input slices (2,097,120 distinct
nonzero first blocks) at 44 rounds, finding no zero-capacity-anchor match.
These are restricted anchored checks, not exclusion of arbitrary
capacity collisions. Run `sh lean/check_capacity256.sh --full-slices`
to regenerate the certificates and repeat the exhaustive checks.

The arbitrary-pair encoder no longer fixes either input to zero. A
checked two-round UNSAT certificate covers all pairs on an eight-bit
row-6 slice; 44-round certificates cover pairs on one-bit slices. A
verified sorted-fingerprint checker also tests pairs across the union
of all 32 disjoint 16-bit slices: 2,097,121 states, including zero once,
have distinct values of physical capacity row 8 in both Lean's
compiled evaluator and the independent scalar Rust implementation.
This separates every pair in that restricted union without testing
pairs one by one. Run `sh lean/check_capacity_pair256.sh --full-slices`
to reproduce the full-union check.

The optional `gencapacitypair256 --cut` mode eliminates the final
linear tail except for the row-0 leak into row 15. Lean proves this
is an exact equivalence for capacity equality, not a relaxation;
the original pair CNF is unchanged.

The `--folded` exact pair generator propagates fixed bits, constants
and signed-literal aliases before allocating gates. A shared-base
differential query additionally uses the same variables for two
single-bit neighbors. All 64 direction certificates exclude capacity
collisions for every one-bit neighbor in the two-round row-6 plane
(2^69 distinct unordered pairs); a restricted two-bit-domain,
one-bit-direction certificate also passes through all 44 rounds.
Run `sh lean/check_capacity_diff256.sh` to regenerate these proofs.
These are reduced-round or restricted-domain results, not a
full-round security proof.

The generalized mask differential encoder also supports multi-bit
directions. Lean proves disjoint-neighborhood packing: if every
one- and two-bit direction is collision-free on the two-round
row-6 plane, each capacity fiber contains at most
floor(2^64 / 65) inputs. The ordered uniform-input pair bound
is at most 1/65, not an adversarial security bound. All 2016 unordered two-bit premises were checked locally;
reproduce the sweep with
`python3 tools/check_capacity_packing.py` after building
`gencapacitydiff256` and the Rust `capacity256` executable.

PH-256 React injectivity is now verified by a 256-node local
paired-window graph certificate checked in the Lean kernel.
A non-diagonal closed walk advances a phase modulo six and cannot
have length 16. The entire 44-round permutation bijection and
full-state sponge collision implication pass the logical axiom audit.
A separate verified 64-bit word model implements exactly the
reference XOF for every message and output length; 1220 full-state
and 104 XOF fixtures also match the generated scalar Rust code.
This verifies mathematical refinement and cross-language conformance,
not the Rust compiler, cryptographic security, or the NEON implementation.

The concrete security scope is now explicit: an unrestricted
non-uniform strategy could contain a hardwired collision for any
fixed compressing digest (a counting theorem; no collision values
computed). The conditional real-to-ideal bridge bounds a covered
collision, second preimage, or fixed-target preimage by the ideal
monitor bound plus an explicit, unproved computational advantage.
At at most 2^254 fresh queries and monitor advantage <= 1/8, the
covered success probability is <= 1/4. This is not a concrete 256-bit
security proof; the adversary model must count all computation and
precomputation, not just oracle queries.

PH-256's actual 512-bit digest has an unconditional uniform-target
success bound of 2^-256 in the explicitly restricted game where the
candidate range is committed before the target and contains at most
2^256 messages. A general runtime bound does not imply this restriction.
The new work-model theorem also proves why charging code and output
cannot justify a universal lower bound for one fixed hash: an
unrestricted constant program may already contain a collision.
No such collision was computed. A genuine randomized public family
can change the quantification, but is not a new PH-256 design or proof.

A separate parameterized proof programme is documented in
[parameterized SIS research](docs/parameterized-sis-research.md).
It does not change the fixed designs. Lean proves a conditional same-key
SIS reduction for arbitrary byte messages, with optional PH-256 bijective
preprocessing, canonical framing, and full digest output. The literature-anchored Module-SIS reference now has a checked conditional
256-bit work/success theorem and a published 291-bit heuristic hardness
estimate for its assumption. It has a 6048-byte digest and 102816-byte
public parameter. A separate compact binary-input reference uses the
2026 MiNTT module dimensions, with a 544-byte full digest and 36992-byte
public parameter, and a checked conditional 256-bit theorem. The published
heuristics do not establish the concrete hardness premises. Independent
security assessment and practical deployment remain open.
