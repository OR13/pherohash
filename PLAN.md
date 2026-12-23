# Plan

## Goal

One hash function built only from a cellular automaton (κ, reacting inside
each cell) and pheromones (hunt, leak and spread between cells), understood
well enough that every statement about its strength is either proven or
labelled as evidence. Learning Internet-Draft writing, Lean 4 and Rust on
the way. Not for real use.

## Names

The family is PheroHash. Its two instances are **PH-32** and **PH-256**.
The number is the target collision resistance (half the sponge capacity),
not an established security level. Results name their instance and do not
automatically transfer.

## Fixed-design closeout (2026-12-23)

The fixed research checkpoint is `576a582`; hosted CI and the editor
deployment passed. The [closing summary](docs/fixed-design-security-summary.md)
records proven results, assumptions, scope and outstanding security gaps.
The open items below are retained as a research record, not silently
claimed complete. Further research now concerns a separate public-parameter
construction; PH-32/PH-256 and their vectors remain unchanged.

## Method: small first

PH-32 is small: 16 cells of 8 chemicals, a 128-bit state.
Small is what makes proofs and exhaustive tests practical on one machine
(10 cores, 64 GB RAM). The larger PH-256 is implemented and benchmarked;
the next goal is its own checked formal results.

Rules:

- Two instances. PH-32's draft, Rust code and Lean model agree, generated
  from `designs/` by `tools/gen.py`. PH-256's scalar and NEON versions
  implement the same current design in `designs/ph-256.txt`.
- Nothing from deployed designs (AES, Whirlpool, Keccak, Ascon, ...).
- Proven or labelled evidence. A searched trail weight is an upper bound,
  never a proof. Proven bounds are for single trails.
- Security over speed. Rounds grow as far as proofs need.
- No datatracker submission until the project is ready; the editor's copy
  on GitHub Pages is the publication.

## What "prove its security" can mean

Security proofs are relative to a specified adversarial model and hypotheses. What can be established:

| Layer | What we can establish | Strength |
|---|---|---|
| Mode | A sponge is indifferentiable from a random oracle up to about 2^(c/2) queries if the permutation is ideal (Bertoni et al.). With c = 64 that is 2^32, and with c = 512 it is 2^256. | Theorem, conditional |
| Implementation | Rust and Lean match the draft; the permutation is a bijection; padding is injective. | Machine-checked |
| Permutation, known attack classes | Lower bounds for differential and linear trails, and what can be said about clustering, degree, integrals and symmetry. | A proof per class, checked in Lean where possible |
| Everything else | Nobody breaks it after public scrutiny. | Evidence, never proof |

## Security contract

Use the winning predicates in `lean/PheroHash/Security/Goals.lean`.
For collision resistance the adversary supplies distinct messages with
equal output; for preimage resistance it receives a specified target
digest; for second-preimage resistance it receives a challenge message
and must find a different message with the same output. Specify the
challenge distribution and message length when reporting a preimage
or second-preimage experiment.

The intended comparison uses 64-byte (512-bit) outputs, so output
truncation does not reduce the collision-resistance targets of PH-32
and PH-256. PH-32 is an intentionally small research target. All
security levels here are classical goals, not demonstrated guarantees.

The ideal-permutation sponge argument must state the adversary's total
primitive-query budget, including absorption, squeezing, and direct
forward/inverse permutation calls. Its generic birthday term is on
the order of q² / 2^c, in addition to the finite-output collision term;
that does not bound attacks exploiting the actual fixed permutation.
A proof must retain any idealization as an explicit hypothesis. Quantum
adversaries require a separate model and analysis.

## Where we are (2026-12-21)

PH-32 is the 4x4 design in `designs/ph-32.txt`, found by a short
automated search (11 steps) scored by exact 2-round bounds; the search
code and its log are no longer in the tree. 44 rounds, rate 8
bytes, capacity 64 bits. The draft's argument is the trail bound, stated
in its Security Claims section with what is proven, assumed and tested.

| Claim | Status |
|---|---|
| Draft, Rust and Lean describe the same function | checked: shared vectors, generated tables, and an implementation written from the draft alone (`tools/check_draft.py`) |
| **Differential trails:** every trail the model allows weighs ≥ 15 bits over 2 rounds, ≥ 26 over 3 and ≥ 40 over 4, every start round; every real pair's trail through the 44 rounds weighs ≥ 440 | **Lean theorem** about the trail definitions, no encoder (`two_rounds`, `three_rounds`, `Bound.lean`; `four_rounds`, `permutation_bound4`, `Bound/Four.lean`); all tight |
| **Linear trails:** every linear trail the model allows weighs ≥ 12 bits over 2 rounds, ≥ 26 over 3 and ≥ 38 over 4, every start round; through the 44 rounds ≥ 418 | **Lean theorem** about the trail definitions, no encoder (`lin_two_rounds`, `lin_three_rounds`, `LinBound.lean`; `lin_four_rounds`, `lin_permutation_bound4`, `Bound/LinFour.lean`); all tight |
| **Sponge:** padding is one-to-one; two messages with the same state after absorbing had an inner collision (same capacity part, different states) or a return to the starting state | **Lean theorem** (`pad_injective`, `message_collision`, `Sponge.lean`), for any bijective permutation |
| The same six trail bounds, as SAT certificates | **Lean-checked** LRAT proofs of formulas Lean builds (`Encoder.lean`, `Certs.lean`); a second, independent check, no longer needed by the argument |
| Every pair of inputs follows a differential trail the model allows | **Lean theorem** (`real_trail`, `Trail.lean`) |
| A linear trail round the model refuses has a step with correlation zero | **Lean theorem** (`refused`, `LinTrail.lean`); the tied-gate clause excepted |
| The differential cost of each step: React (each active cell at most 56 of 256 values), Hunt (exactly `huntWeight` bits fixed, tied gates included) | **Lean theorem** (`react_follows_iff`, `cell_count`, `ReactCost.lean`; `follows_iff`, `fixed_count`, `HuntCost.lean`) |
| Literal exponent interpretation of differential model weights | **refuted** for the fixed permutation: a realized trail has probability at least 2^-128; concrete witness weights 164 (3 rounds), 3356 (44 rounds). |
| Conditional count composition; actual differential fiber partition and signed Walsh composition | **Lean theorems**, `Security/Differential.lean`, `Security/LinearComposition.lean`. No independence assumption. |
| Exact local differential counts; fixed-trail bounds by individual local counts | **Lean theorems**, `Security/LocalCounts.lean`. |
| Exact signed React and whole-Hunt correlation products, magnitude bounds, tied-mask cancellation | **Lean theorems**, `Security/LinearLocal.lean`. |
| One-round differential hull probability at most (144/256)^k for k active cells | **Lean theorem**, `one_round_any_hull_bound`, covering all intermediate differences. |
| Stronger conditional counts and aggregate multi-round differential and linear hull bounds | **open** (A1–A3). |
| 44 rounds | kept from the 2-round figure (2·22) as margin; the 3-round rule would allow 30 (decided 2026-12-19) |
| The permutation is a bijection | **Lean theorem**, with an explicit inverse (`permuteInv_permute`, `permute_permuteInv`) |
| Leak, spread and add constant pass differences and linear masks through exactly | **Lean theorem** (`Linear.lean`, `Masks.lean`) |
| Round constants break all 15 translations in every round | **Lean theorem** (`constants_break_translations`) |
| Degree | upper bounds only, **Lean theorem** (`Degree.lean`): 12 after one round, 108 after two, then the trivial 127; zero sums over 109 directions exist for 2 rounds (`two_rounds_zero_sum`); from the middle, zero-sum partitions of 4 rounds over 2^42 states (`InsideOut.lean`, `inside_out`: 2 rounds forwards at degree 41, 2 backwards at 35). No lower bound: proves nothing about the true degree |
| Integral distinguishers | the division property finds none on 7 or more rounds (`integral_seven`); zero sums seen up to 4 rounds in tests, proven for 4 from the middle |
| Any security level | **not claimed** |

The `Bounds` library (all trail bounds, sponge and degree facts) is not
built in CI. Built locally it stores about 35 GB of proofs; the 4-round
files must be built one at a time (`AGENTS.md`).

## Next steps

### A. One checked description (done)

- [x] The hash's round function is the design the tool proves things
      about (`rust/tests/pherohash.rs`).
- [x] The Lean model reproduces the Rust test vectors (`Vectors.lean`).
- [x] Tables and vectors in the draft, Rust and Lean are generated from
      `designs/` (`tools/gen.py`; CI checks they are current).
- [x] An independent implementation written from the draft alone
      reproduces the vectors, permutation and sponge
      (`tools/check_draft.py`; CI runs it).

### B. Remove the trusted base (done, up to the assumptions)

Exit, met 2026-12-21: one Lean theorem stating the trail bound for the
full round count, assuming only the definitions in `Spec.lean` and
`Trail.lean` (`permutation_bound4`, and `lin_permutation_bound4` for
masks).

- [x] **The permutation is a bijection** (`Bijection.lean`,
      `Inverse.lean`).
- [x] **Trails and their weights are defined in Lean** (`Trail.lean`,
      `LinTrail.lean`), tied hunt gates included; every real pair follows
      a valid differential trail (`real_trail`), and a round the linear
      model refuses has a step with correlation zero (`refused`).
- [x] **The trail bounds are Lean theorems about those definitions**,
      proven by `bv_decide` with no encoder in between: 2, 3 and 4
      rounds, differential and linear, every start round
      (`Bound.lean`, `LinBound.lean`, `Bound/Four.lean`,
      `Bound/LinFour.lean`). So "the formula means the model" no longer
      needs proving: the certificates are only a second check.
- [x] **The differential cost of each step** (`ReactCost.lean`,
      `HuntCost.lean`, `Dependence.lean`).
- [x] **Sponge facts** (`Sponge.lean`) and **degree upper bounds**
      (`Degree.lean`); the draft's Security Claims section.

What is left is not trusted code but assumptions, harder to prove:

- [x] **Fixed-permutation probability correction (A1)**: exact finite
      count semantics, mathematical packed-state enumeration, and a
      concrete three-round witness refuting literal weight exponents.
      Conditional count inequalities compose (`conditional_compose`).
- [x] **Exact uniform local differential counts (A1)**: explicit
      state-coordinate bijections, product count, and whole-trail
      upper bounds by each local count, checked in `LocalCounts.lean`.
- [ ] **Actual conditional counts (A1)**: bound the population
      conditioned on previous trail steps with more than the minimum
      local-count bound. Do not multiply unconditional probabilities.
- [x] **Exact signed composition (A2)**: `ph32_exact_walsh_comp` proves
      the Walsh composition identity on the complete PH-32 state space.
      `ph32_refused_basic_zero` proves zero contribution for basic-invalid
      paths.
- [x] **React contribution magnitude (A2)**: exact signed product and
      normalized magnitude bound for all masks (`LinearLocal.lean`).
- [x] **Hunt grouped linear contribution magnitudes (A2)**: exact
      whole-Hunt product, model-weight magnitude bound and tied-mask
      cancellation (`hunt_exact`, `hunt_model_bound`,
      `hunt_model_tied_cancel`). This is a grouped coefficient, not
      the product bound for each individual internal mask.

### C. Other attack families and stronger statements

- [x] **Integral distinguishers**: in the conventional bit-based
      division property, a 7-round trail joins every 127-bit cube to
      every output bit, for every start round (`Integral.lean`,
      `integral_seven`; trails from `tools/integral.py`, checked by
      `native_decide`). A limit of the method only: exact monomial
      counting and other cubes are not covered.
- [x] **Exact hull summation (A3)**: `differential_is_sum_of_full_fibers`
      proves that the differential count is the sum of distinct realized
      trail fibers; `ph32_exact_walsh_comp` establishes the signed linear
      sum. There is no aggregate upper bound yet.
- [x] **One-round differential hull (A3)**: Lean-checked bound over
      every trail (`one_round_any_hull_bound`). The four unchanged
      Hunt rows yield at most 144 of 256 values per active cell
      (2^-0.83), against 56 (2^-2.19) for one trail.
- [ ] **Multi-round differential and linear hull bounds (A3)**: The linear
      version (row 4 keeps its mask) gives nothing. Over two or more
      rounds, a differential of an unkeyed permutation is a count over
      2^128 states with dependent rounds; the usual proofs assume
      independent round keys, which PH-32 has not, and core
      Lean previously lacked the necessary counting framework.
      The exact composition theorems now provide that foundation;
      A3 remains open. The measurements at 2 and 3 rounds (evidence)
      did not reveal clustering.
- [ ] Trail bounds over 5 rounds: probably out of reach (the 4-round
      differential statements already need 43 GB of memory each).
- [x] Round constants break the translation symmetry (`Constants.lean`).

### D. Evidence, labelled as such

- [x] Reduced-round attacks with the SAT solver: collision and preimage
      solved at 1 round, not at 2 in 600 s (`rust/examples/attack.rs`).
- [x] Statistical tests on reduced rounds: full dependence at 2 rounds,
      zero sums up to 4 rounds, nothing at 5.
- [x] Model against real rounds: no real trail lighter than the model.
- [ ] Finish the 3-round real-trail search (weights 26 to 36 are open).

### E. PH-256: scale up and verify

- [x] Current parameter search and benchmark, with matching scalar and
      NEON implementations (`bench/README.md`).
- [x] Correct the PH-256 solver's drift schedule to four phases, with
      regression tests for the reset boundary. Bounded recheck finds
      weight ≤16 over two rounds at all four actual starts; weight ≤15
      timed out. The earlier start-zero three-round result (weight ≤45)
      used an unchanged formula, but was not rerun.
- [x] Instantiate the size-independent Lean model for PH-256: verified
      kappa16 injectivity, permutation injectivity, padding and full-state
      collision consequence. Five shared vectors agree with both scalar
      and NEON Rust implementations. This is test-based cross-language
      agreement, not a universal equivalence theorem.
- [x] PH-256 table XOF equals the structural sponge stream prefix for
      arbitrary input/output lengths, including empty output. Exact
      length, prefix consistency, 64-byte rate serialization, concrete
      winning predicates and digest-plus-capacity equality
      (`Security/PH256Goals.lean`). A digest collision alone does not
      imply a full-state collision.
- [x] Remove the native Boolean solver axiom from PH-256 permutation
      bijectivity using a kernel-checked 256-node paired-window graph.
      Check 1024 possible edges: monotone rank and modulo-six phase
      exclude non-diagonal closed walks of length 16. The structural
      full-state sponge collision implication is now axiom-audited.
- [x] Prove exact PH-256 word-model refinement for all states, messages
      and output lengths (masked moves, little-endian absorption,
      byte extraction, entire permutation and XOF). Independently check
      all 1220 synthetic full-state and 104 XOF fixtures against the
      generated scalar Rust implementation, including streaming updates.
- [ ] Prove source-language/compiler equivalence for Rust/NEON and PH-32.
      The Lean-to-Lean refinement and cross-language fixtures are not a
      proof of the Rust compiler or streaming implementation.
- [x] PH-256 exact local React differential counts: product over all
      64 cells, nonzero 16-bit cell difference probability at most 1/4
      using a certified 8-bit projected table and a bijective split
      into two 8-bit windows (`Security/PH256React.lean`). Applies to
      uniformly chosen React input, not conditional or full-round
      probabilities. The local 2-bit React model cost is justified.
- [x] PH-256 exact ordered Hunt differential gate-trace counts:
      verified seen-coordinate change, aligned three paths, reversible
      shears, active-charge minus all five tie types, necessary tie
      signs and endpoint determinism (`Security/PH256Hunt.lean`). A
      realized trace has probability `2^-h` for uniform Hunt input;
      impossible traces have count zero. The result does not sum
      over all gate traces with one endpoint or prove the encoder.
- [x] PH-256 exact signed React coefficient and magnitude: 64-cell
      factorization, analytic four-point cancellation for masks with
      a two-bit transition, three complete periodic-mask spectra via
      checked fast Walsh transform, yielding `2^-k` for k active
      input-mask cells (`Security/PH256Linear.lean`).
- [x] PH-256 actual arbitrary-length trace count bounded by every
      local event; realized traces cannot have literal exponents above
      1024 (`Security/PH256Trace.lean`). No independent-round premise.
- [x] PH-256 actual one-round endpoint hull bound `(3/4)^k`, covering
      all intermediate traces, from nine untouched Hunt rows and a
      projected κ derivative table (`Security/PH256Hull.lean`).
- [x] PH-256 exact signed Walsh composition with orthogonality over
      the safe symbolic 1024-bit enumeration, and whole-Hunt signed
      cell factorization (`Security/PH256Composition.lean`,
      `Security/PH256HuntLinear.lean`).
- [x] PH-256 whole-Hunt signed spectrum: exact per-cell and whole-layer
      absolute magnitude when nonzero, by 11-read/5-free-bit projection
      and a certified Walsh spectrum for all 256 edge selections and
      2048 masks (`hunt_spectrum`). Cost is selected-edge matching on
      three actual paths, not differential subtraction of ties.
- [x] PH-256 semantic trace coverage, including exact normalization and
      cost convention, elementary Boolean CNF gadgets and a constructive
      sequential counter assignment (`Security/PH256Model.lean`).
      Twelve normalized concrete traces cover all four drift phases;
      Rust clause witnesses checked including exact propagated input
      bits, charges and sparse exact-weight counter cases. Production
      CNFs unchanged in 24 byte comparisons.
- [x] PH-256 exact full-fiber partition and sum-of-minimum-local-population
      aggregate bound for arbitrary round count (`Security/PH256Fibers.lean`).
      The realized labels are defined symbolically. No independence
      or practicable enumeration is asserted.
- [x] Concrete PH-256 Lean CNF encoder and sound LRAT checker
      (`Security/PH256Encoder.lean`); 24 Rust/Lean byte comparisons.
      Four all-start two-round formulas excluding weight below 8 have
      verified UNSAT certificates; full hashes in
      `designs/ph-256-certs.tsv`, bounded regeneration in CI.
- [x] Universal satisfying-extension witnesses for actual shared
      encoder free-variable allocation, OR, XOR chain, relaxed gate,
      tied-reader charge and PH-256 1024-bit state/64-cell activity
      construction (`Security/CnfWitness.lean`,
      `Security/PH256CnfWitness.lean`). Witnesses imply satisfaction of
      the exact zero-based CNF checked by LRAT. Refactored constructors
      preserve all 24 PH-32 hashes and checked PH-256 DIMACS bytes.
- [x] Exact actual sequential counter semantics
      (`Security/CounterWitness.lean`, `atMost_exact`): any bounded
      satisfying assignment has an extension iff the count of true
      signed literals (with multiplicity) is at most k. Covers zero
      and oversized k. All PH-32 hashes and PH-256 certificates unchanged.
- [x] Whole PH-256 linear-tail witness
      (`Security/PH256LinearWitness.lean`, `linearTail_witness`):
      each row's XOR chains use the pre-update source, then all outputs
      are installed together; arbitrary existing satisfying assignments
      extend through the ordered Leak and Spread sequence to the exact
      structural linear difference. Checked formulas retain identical bytes.
- [x] The actual 64 React activity equality pairs are satisfied
      iff their Boolean flags agree (`matchActivity_exact`), and
      duplicating the flags gives exactly twice the active cell
      count (`react_charge_weight`).
- [x] Universal whole-Hunt CNF witness (`Security/PH256HuntWitness.lean`,
      `symHunt_witness`, `symHunt_count`): static five-tie history schedule
      agrees with aligned coordinates, tied signs, and cost. Per-cell
      witnesses compose to eight rows including row 15 write-before-read
      and row 12's two writes. The actual post-React forward composition
      theorem joins witnesses for the generated Hunt and linear results
      (`symForward_witness`).
- [x] Complete semantic-to-CNF coverage for arbitrary windows
      (`Security/PH256WindowWitness.lean`): initial anchor, exact accumulated
      cost, next-state propagation, final round convention and counter.
      `actual_weight_lower_bound` transfers a checked Lean-generated
      LRAT certificate to all nonzero realized differential traces.
      This is not a probability bound; universal Rust/Lean equivalence
      remains open.
- [x] Additive full-round model-weight bound from independently certified
      two-round windows (`Security/PH256WindowBounds.lean`,
      `realized_full44_bound`): rebasing, nonzero preservation, phase
      periodicity and nonnegative omitted boundary Hunt charges yield
      weight at least 176 over 44 rounds from the four checked
      threshold-8 certificates. Not a probability exponent.
- [x] Threshold-9 two-round model certificates for all four start
      phases; lower bound 198 over 44 rounds (`realized_full44_bound9`).
      `certified_trace_population` transports a guaranteed local
      exponent to the whole-trace population, not the sum. Threshold 9
      implies at most 1/8 of the input states follow any specified
      realized trace. No endpoint hull or security claim.
- [x] Threshold-10 two-round certificates for all four phases, raising
      the full-round bound to 220 (`realized_full44_bound10`).
      Conservative actual specified-trace probability upper bound
      1/16 (`certified_trace_sixteenth`), not an endpoint hull bound.
- [ ] Improve stronger short-window minima with bounded solver runs.
- [x] Actual intermediate-difference cut partition
      (`Security/PH256Cut.lean`): sum minima of prefix/suffix marginals
      without independence; partial certified cut deficits can reduce
      an endpoint population bound without covering every cut.
- [x] Sufficient explicit 256-bit endpoint differential target
      (`Security/PH256Projection.lean`): if no five distinct base
      states with identical 766-bit projection yield the same
      differential for a nonzero input difference, the endpoint
      population is at most 2^768 of 2^1024. The exclusion is unproved
      at full rounds. A one-round five-state witness is Lean-checked
      (`one_round_five_witness`); a 259-input scalar probe finds none
      at sampled longer round windows, which is not proof.
- [x] Exact actual-state Boolean circuits (`Security/ExactCircuit.lean`,
      `Security/PH256Exact.lean`) with constructive satisfying-extension
      proofs for the Boolean expression compiler, full React/Hunt/linear
      tail/constants, arbitrary prefixes, and state XOR.
- [x] Actual derivative subcircuit and concrete five-state query
      (`Security/PH256ProjectionEncoder.lean`): exact
      `endpoint_witness` for two actual permutation evaluations.
      `sh lean/check_projection256.sh` validates the known pinned
      one-round SAT witness against every clause and checks an LRAT
      certificate rejecting those particular inputs at two rounds.
- [x] Complete unpinned five-state query semantic-to-CNF coverage
      (`Security/PH256ProjectionWitness.lean`, `five_formula_sat`):
      six actual state allocations, nonzero shared difference,
      pairwise distinctness, equality of 766 projection bits and
      all actual endpoint bits, with witnesses for every emitted
      constraint. `endpoint_target256_certificate` turns a checked
      unpinned UNSAT certificate into the 2^-256 actual endpoint
      differential probability bound. No full-round certificate exists.
- [x] One-round unpinned SAT model: all generated clauses and all
      five actual witness inputs independently verified by the
      scalar Rust permutation (`tools/check_projection_model.py`,
      `projection256 --verify`). This rejects the sufficient
      criterion for one round only.
- [x] Bounded two-round diagnostic: 128 MiB LRAT artifact cap hit;
      non-certifying 60-second follow-up inconclusive. All 33153
      omitted two-bit input combinations at each phase found no
      witness for the fixed bit-zero input difference. Non-exhaustive.
- [x] Sound symmetry breaking and input aliasing for the exact
      projection query (`Security/PH256ProjectionOrder.lean`). Sort
      omitted ranks of all five witnesses, constrain adjacent ranks
      strictly, and replace pairwise distinctness with those four
      comparisons. Reuse one shared 766-bit projection instead of
      five allocations. Ordered and compact variants have full
      unpinned coverage and checked-UNSAT-to-endpoint theorems.
      Compact one-round variables 129024 -> 119852 and clauses
      470011 -> 442477; all modes pass pinned SAT/LRAT regression.
      Unpinned one-round compact witness independently verified;
      two-round proof-producing searches still inconclusive. A separate
      bounded search with shared difference fixed to bit zero also
      did not establish SAT or UNSAT.
- [x] Exact deterministic sponge transcript reduction and ideal-forward
      probability bounds (`Security/UniformSampler.lean`,
      `Security/PH256Transcript.lean`). Uniform ordered sampling without
      replacement has equal prefix completion counts. Any covered
      64-byte collision or second preimage entails a return to the
      initial state or a rate/capacity match between distinct states.
      Each half-state projection class has exactly 2^512 states.
      The ideal-forward collision bound is q(q+1)2^512/(2^1024-q+1);
      the fixed-target preimage bound is q2^512/(2^1024-q+1).
      Through 2^254 fresh outputs collision probability is at most 1/8.
      These are finite counting theorems for the explicit uniform
      forward-output model, not bounds on the fixed PH-256 permutation.
      An identity-permutation sponge collision is a checked counterexample
      to inferring security from bijectivity alone.
- [x] Extend the ideal model to adaptive fresh forward/inverse
      oracle transcripts (`Security/AdaptiveSampler.lean`,
      `Security/PH256MixedTranscript.lean`). Track only sampled
      endpoints, not chosen endpoints, in the projection monitor.
      A reachable sponge prefix cannot use an inverse-created edge
      before a sampled capacity hit. Covered collision/second-preimage
      events retain the same q(q+1)2^512/(2^1024-q+1) bound; the
      conservative fixed-target preimage bound adds q2^512 to the
      numerator. Both collision and preimage bounds are at most 1/8
      for q <= 2^254. Policies choose fresh queries; reuse of a
      cached entry does not count as a new sample.
- [x] Finite lazy-permutation completion justification
      (`Security/PH256Completions.lean`): valid partial bijections
      admit exactly falling(N-k,N-k) distinct completion codes,
      each encoding a unique bijection extending the transcript;
      every compatible total permutation belongs to exactly one
      next branch, and every fresh response branch has identical
      completion cardinality. The mixed bounds are for this
      ideal query model, not arbitrary attacks on the public fixed
      PH-256 permutation.
- [x] Constructive bridge to actual hash collisions
      (`Security/PH256CapacityBridge.lean`): a collision of capacities
      after two distinct first 64-byte blocks gives a full-state
      collision by adding one explicit compensating rate block, then
      identical padding. Thus a capacity-independent permutation
      is insufficient even if bijective. No actual full-round
      capacity collision is known from this theorem.
- [x] CI axiom audit (`Security/TranscriptAudit.lean`) checks 39 principal
      transcript/completion/capacity theorems against only propext,
      Classical.choice and Quot.sound, with no native computation or
      unproved axiom. Replaced padding XOR native proof with cancellation.
- [x] Actual restricted capacity-map analysis
      (`Security/PH256CapacitySupport.lean`): the one-round capacity is
      constant on the entire 64-bit row-6 plane; any distinct inputs
      in that plane yield a padded collision of the one-round hash.
      Two rounds leave capacity rows 8 and 9 constant on that plane
      (128 bits); the conservative dependency mask saturates at three
      rounds, giving no full-round security bound.
- [x] Exact zero-anchored capacity SAT query with arbitrary contiguous
      rate slice (`Security/PH256CapacityEncoder.lean`). Semantic-to-CNF
      coverage and checked-UNSAT transfer, using a verified cached
      prefix evaluator. One-round full row-6 SAT model independently
      validated, including the explicit padded collision. Checked
      two-round UNSAT over all 64 bits in row 6 (zero anchor only);
      checked full 44-round UNSAT for one free rate bit (bit 384).
      A full-round eight-bit query hit the 128 MiB artifact cap;
      inconclusive, not evidence of collision absence.
- [x] Verified bit-sliced finite checker (`Security/PH256Batched.lean`):
      lane-by-lane actual permutation semantics, every state in a
      declared slice encoded, a mask of 1 proves no nonzero lane
      shares the zero anchor's capacity. Executed checked evaluator
      and independent scalar Rust over 32 disjoint 16-bit slices,
      2,097,120 distinct nonzero inputs, all 44 rounds: no matches.
      Kernel reduction of the concrete 8-bit checker result timed
      out (40 seconds); large checks use the verified compiled
      evaluator, not a closed kernel-only numeric theorem. All
      transfer theorems passed the standard axiom audit.
- [x] Actual arbitrary-pair exact capacity query
      (`Security/PH256CapacityPair.lean`): two independently
      allocated inputs, distinctness, separately declared slices,
      two exact round circuits and equality of output capacity.
      One-round row-6 SAT pair independently checked and extended
      to a padded collision. Two-round arbitrary-pair UNSAT
      checked over an eight-bit row-6 slice; at 44 rounds checked
      certificates for both same and different one-bit slices.
      Two-round entire 64-bit row-6 arbitrary-pair proof hit the
      128 MiB artifact cap; no result.
- [x] Verified arbitrary-pair finite separation without quadratic
      enumeration (`Security/PH256CapacityFingerprint.lean`).
      A physical 64-bit capacity row is a sufficient fingerprint:
      distinct rows imply distinct complete capacities. Lean
      verifies the projection, sorted uniqueness check, full lane
      coverage and cross-slice implication. Compiled verified
      evaluator and scalar Rust independently found no repeated
      fingerprint in the union of 32 disjoint 16-bit slices at
      44 rounds, 2,097,121 states including zero once; all
      2,198,957,195,760 distinct pairs in that union are separated
      by capacity row 8. This is a finite restricted-domain
      checker execution, not a proof for unrestricted inputs.
- [x] Lossless last-tail simplification
      (`Security/PH256CapacityTail.lean`): capacity equality after the
      last constants, spread and ordered leak is equivalent to equality
      of the post-Hunt capacity with only row 15 adjusted by the
      row-0 leak. The exact cut encoder omits all other final tail gates.
      At two rounds the same eight-bit pair query falls from 44,032
      variables/156,657 clauses to 36,096/124,913. Original CNF bytes
      unchanged. Checked one-round SAT witnesses, two-round eight-bit
      and 44-round one-bit cross-slice UNSAT in both modes; the
      entire 64-bit two-round row-6 pair cut query still hit the
      128 MiB proof limit. No unrestricted certificate yet.
- [x] Exact constant-folded Boolean compiler
      (`Security/FoldedCircuit.lean`, `Security/PH256Folded.lean`):
      known false/true signed aliases and equal/opposite-literal
      identities simplify AND/XOR without new variables, preserving
      satisfying witnesses. Full React/Hunt/leak/spread/constants
      semantics, prefix and final cut coverage proved. Alias all
      fixed slice bits to one false literal while retaining the
      original model-input allocation for independent checking.
- [x] Folded arbitrary-pair query (`PH256FoldedPair.lean`):
      the two-round eight-bit pair query falls to 4,391 variables
      and 11,808 clauses; the 44-round one-bit cross-slice query
      to 3,073 variables and 7,168 clauses. Original and cut
      generators match historical query bytes. One-round SAT
      witness independently verified; both restricted UNSAT
      regressions pass. Two-round whole-row-6 arbitrary-pair
      and full-round eight-bit arbitrary-pair folded searches
      still hit the 128 MiB proof cap.
- [x] Shared-base single-bit capacity differential query
      (`PH256FoldedDiff.lean`): arbitrary base over a slice and
      companion sharing all variable literals except a signed
      alias at one specified bit. One-round SAT witness independently
      verified. All 64 direction-specific two-round row-6
      certificates independently checked (largest 183,314 bytes):
      every one-bit neighbor anywhere in the 64-dimensional row-6
      plane has a different capacity, covering 2^69 unordered
      pairs (not arbitrary pairs). Full 44-round certificate also
      checked for the bit-384 direction on the two-bit slice
      384..385. No unrestricted differential bound follows.
- [x] Generalize the exact shared-base query to finite masks and
      prove that mask order leaves the CNF unchanged. Prove in Lean
      that disjoint radius-one Hamming neighborhoods turn one- and
      two-bit exclusions into a bound on every row-6 capacity fiber;
      the same count bounds ordered uniform-input collisions.
      All 2016 unordered two-bit LRAT premises checked locally
      (two bounded ranges, 1714 + 302); CI regenerates every proof.
- [x] State the concrete computational security obligation exactly.
      Prove the finite-output collision existence theorem and
      nonuniform-advice obstruction (no collision values computed).
      Prove rational game transfer and seeded real-to-ideal collision,
      second-preimage and fixed-target preimage bounds, conditional on
      a stated upper bound on monitor advantage.
- [x] Specify the abstract work interface charging description,
      preparation, execution and output. Prove the fixed-instance
      obstruction for any such machine that permits literal-output
      programs with bounded overhead. Formalize the public-parameter
      family quantifier; singleton or dummy parameters do not help.
- [x] Prove unconditional fixed-function uniform-target security
      <=2^-256 for a precommitted range of at most 2^256 candidate
      messages, including independent randomized seed selection.
      Prove the uniform-challenge second-preimage range bound under
      explicit fiber-size premises, and instantiate it for the
      restricted two-round row-6 capacity packing theorem.
- [ ] Decide whether the research goal is a conditional proof for
      the existing deterministic PH-256 design, restricted
      computational classes, or a genuine parameterized construction
      with a specified hardness assumption. A universal fixed-instance
      work bound is impossible in a literal-capable machine;
      a concrete general computational advantage bound remains open.
      Do not change the design just to satisfy the definition.
- [ ] Further constructive structural separation and aggregate
      probability bounds, subject to the chosen adversary model.
      The radius-one packing bound is only 65-fold on the restricted
      uniform domain; it is not an adversarial work bound.
- [ ] Generalize restricted capacity-map bounds to arbitrary inputs
      and reachable transcripts. Develop scalable symbolic or
      decomposition bounds without treating adversarially chosen
      inputs as uniform.
      A strong endpoint differential bound alone does not establish
      sponge security.
- [ ] Find a tractable unpinned projection exclusion certificate
      or a different, sound probability-bounding method, starting
      with reduced rounds and justified abstractions.
- [ ] Find a tractable strong aggregate multi-round differential and
      linear hull bound; independently review the security assumptions.

- [x] **Size-independent proofs** (`lean/PheroHash/General/`, library
  `General`; CI builds the PH-256 model): for any torus side `n`, any number of chemicals
  `c` and any design, every step is invertible under stated conditions
  (spread: `n` a power of two and an even number of moves per row, since
  `n` applications give the row back; React: κ injective on `c` bits,
  checked per `c`), the degree rules of one round, padding is one-to-one
  for any rate, and a collision of sponge states needs an inner collision
  or a return to the start. `General/PH32.lean` proves PH-32's
  reference model equal to the general permutation with its design and
  re-derives its invertibility, its degree bounds 12 and 108 and its
  sponge fact from the general theorems. The trail bounds stay per design:
  no size-independent active-cell bound strong enough to use is known.

## Caveats

- Trail-model bounds alone are not a security proof. The transcript
  probability bounds are conditional on the ideal uniform fresh-response
  model, not bounds on the actual fixed permutation.
- A 128-bit state with a 64-bit capacity can never give more than 32 bits
  of collision resistance. The small algorithm is a research object.
- Results on the small algorithm are evidence about a larger one, not
  proofs of it.

## Separate parameterized provable-security exploration (selected 2026-12-23)

Keep deterministic PH-32/PH-256 untouched. See
[parameterized SIS research](docs/parameterized-sis-research.md).
- [x] Prove the same-key SIS reduction for binary compression including
      optional injective PH-256 preprocessing; exact nonzero ternary relation
      and squared Euclidean norm bound. Uniform matrices and seed counts
      are machine-checked.
- [x] Prove the arbitrary-length byte-message reduction via injective
      framing, domain-separated tree encoding and a constructive
      hypothetical-collision witness transformer.
- [x] Prove separate same-matrix collision, uniform-message second-preimage
      and random-message preimage success-count relations. Explicitly
      exclude arbitrary uniform-target preimage claims absent a proof of
      output distribution.
- [x] Verify 8 toy independent Lean/Rust fixtures, including empty, leaf
      padding and multichunk boundaries; prove cached word/digest/tree evaluator
      refinement (uncached prototype timed out; cached fixtures passed).
- [ ] Improve balanced/streaming framing and reduction resource accounting;
      benchmark realistic dimensions separately.
- [ ] Quantitatively assess dense SIS and structured alternatives, key/digest
      size and runtime against a 256-bit classical target. No parameter
      choice solely on output bit length; no truncation without new proof.
- [ ] Decide whether retaining PH-256 as an injective preprocessor is worth
      the extra cost (it preserves the reduction but does not strengthen it).

### Structured alternative and balanced-tree progress

- [x] Prove negacyclic matrix expansion and its Ring-SIS relation
      reduction for arbitrary-byte messages over uniform public polynomials.
      Distinct assumption from dense SIS, with smaller parameter storage.
- [x] Prove balanced canonical tree injection, exact node count, logarithmic
      dependency height, cached evaluator and same-key balanced Ring-SIS
      reduction, including uniform-message preimage and second-preimage.
- [x] Conformance: eight synthetic balanced byte-message fixtures agree
      across Lean expansion, Rust direct convolution and Rust NTT;
      Fermat-form modular multiplication, radix-two value-level identity
      and illustrative root conditions checked in Lean.
- [ ] Complete the NTT inverse/orthogonality and stage-order refinement;
      the optimized Rust transform is not yet machine-refined.
- [ ] Pin independent Ring-SIS parameter estimates, no security claim from
      modulus or digest width. Benchmark larger realistic dimensions from
      such an assessment. Distinguish structured versus dense assumptions.
