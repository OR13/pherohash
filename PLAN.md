# Plan

## Goal

One hash function built only from a cellular automaton (κ, reacting inside
each cell) and pheromones (hunt, leak and spread between cells), understood
well enough that every statement about its strength is either proven or
labelled as evidence. Learning Internet-Draft writing, Lean 4 and Rust on
the way. Not for real use.

## Names

The family is PheroHash. An instance is `PH-<strength>`, the strength in
bits it aims for (half its sponge capacity), with `.unconfirmed` on the end
until that strength is confirmed. The only instance is **PH-32.unconfirmed**.
Every result names its instance, and no result carries over to another
instance. What it takes to drop `.unconfirmed` is not decided yet.

## Method: small first

PH-32.unconfirmed is small: 16 cells of 8 chemicals, a 128-bit state.
Small is what makes proofs and exhaustive tests practical on one machine
(10 cores, 64 GB RAM). Only when the small algorithm has the proofs listed
below does the project consider a larger version.

Rules:

- One algorithm. The draft, the Rust code and the Lean model describe the
  same thing, generated from `designs/` by `tools/gen.py`.
- Nothing from deployed designs (AES, Whirlpool, Keccak, Ascon, ...).
- Proven or labelled evidence. A searched trail weight is an upper bound,
  never a proof. Proven bounds are for single trails.
- Security over speed. Rounds grow as far as proofs need.
- No datatracker submission until the project is ready; the editor's copy
  on GitHub Pages is the publication.

## What "prove its security" can mean

No one can prove a concrete hash function secure. What can be established:

| Layer | What we can establish | Strength |
|---|---|---|
| Mode | A sponge is indifferentiable from a random oracle up to about 2^(c/2) queries if the permutation is ideal (Bertoni et al.). With c = 64 that is 2^32. | Theorem, conditional |
| Implementation | Rust and Lean match the draft; the permutation is a bijection; padding is injective. | Machine-checked |
| Permutation, known attack classes | Lower bounds for differential and linear trails, and what can be said about clustering, degree, integrals and symmetry. | A proof per class, checked in Lean where possible |
| Everything else | Nobody breaks it after public scrutiny. | Evidence, never proof |

## Where we are (2026-12-19)

PH-32.unconfirmed is the 4x4 design in `designs/ph-32.txt`, found by a short
automated search (11 steps) scored by exact 2-round bounds; the search
code and its log are no longer in the tree. 44 rounds, rate 8
bytes, capacity 64 bits. The draft presents one argument: the 3-round
trail bound.

| Claim | Status |
|---|---|
| Draft, Rust and Lean describe the same function | checked: shared vectors, generated tables, and an implementation written from the draft alone (`tools/check_draft.py`) |
| **Main result, differential:** every trail the model allows weighs ≥ 15 bits over 2 rounds, ≥ 26 over 3 and ≥ 40 over 4, every start round; every real pair's trail through the 44 rounds weighs ≥ 440 | **Lean theorem** about the trail definitions, no encoder (`two_rounds`, `three_rounds`, `permutation_bound`, `Bound.lean`; `four_rounds`, `permutation_bound4`, `Bound/Four.lean`) |
| **Main result, linear:** every linear trail the model allows weighs ≥ 12 bits over 2 rounds, ≥ 26 over 3 and ≥ 38 over 4, every start round; through the 44 rounds ≥ 418 | **Lean theorem** about the trail definitions, no encoder (`lin_two_rounds`, `lin_three_rounds`, `lin_permutation_bound`, `LinBound.lean`; `lin_four_rounds`, `lin_permutation_bound4`, `Bound/LinFour.lean`) |
| **Sponge:** padding is one-to-one; two messages with the same state after absorbing had an inner collision (same capacity part, different states) or a return to the starting state | **Lean theorem** (`pad_injective`, `message_collision`, `Sponge.lean`), for any bijective permutation |
| 4-round differential ≥ 40 bits and linear ≥ 38 bits, all 4 start rounds; so the 44 rounds weigh ≥ 418 | **Lean-checked** (certificates), now also direct Lean theorems (above); tight |
| 2-round differential ≥ 15 bits and linear ≥ 12 bits, all 4 start rounds | **Lean-checked**, independent of the 3-round certificates |
| If every 3 rounds weigh ≥ 26 bits, the 44 rounds weigh ≥ 364 and any 15 more than 128 | **Lean theorem** (`weight_44`, `weight_15`) |
| The certificate formulas are built by Lean, not by Rust | done (`Encoder.lean`, `lean/check_encoder.sh`) |
| Every pair of inputs follows a differential trail the model allows | **Lean theorem** (`real_trail`, `Trail.lean`) |
| A linear trail round the model refuses has a step with correlation zero | **Lean theorem** (`refused`, `LinTrail.lean`); the tied-gate clause excepted |
| The differential cost of React (each active cell at most 56 of 256 values) | **Lean theorem** (`react_follows_iff`, `cell_count`, `ReactCost.lean`) |
| The steps' costs multiply into a trail's weight; the linear weights | **not proven** |
| Hunt gates of different hunts can be tied | **Lean theorem** for one case (`hunt_dependence`); the certified model charges a tied pair as one gate. The rule is a **Lean theorem** for differences (`follows_iff`, `fixed_count`, `HuntCost.lean`) and **not proven** for masks (derived by hand, checked by sampling) |
| 44 rounds | kept from the 2-round figure (2·22) as margin; the 3-round rule would allow 30 (decided 2026-12-19) |
| The permutation is a bijection | **Lean theorem**, with an explicit inverse (`permuteInv_permute`, `permute_permuteInv`) |
| Leak, spread and add constant pass differences and linear masks through exactly | **Lean theorem** (`Linear.lean`, `Masks.lean`) |
| Round constants break all 15 translations in every round | **Lean theorem** (`constants_break_translations`) |
| Degree | upper bounds only, **Lean theorem** (`Degree.lean`): 12 after one round, 108 after two, then the trivial 127; zero sums over 109 directions exist for 2 rounds (`two_rounds_zero_sum`). No lower bound: proves nothing about the true degree |
| Any security level | **not claimed** |

## Next steps

### A. One checked description

- [x] The hash's round function is the design the tool proves things
      about (`rust/tests/pherohash.rs`).
- [x] The Lean model reproduces the Rust test vectors (`Vectors.lean`).
- [x] Tables and vectors in the draft, Rust and Lean are generated from
      `designs/` (`tools/gen.py`; CI checks they are current).
- [x] An independent implementation written from the draft alone
      reproduces the vectors, permutation and sponge
      (`tools/check_draft.py`; CI runs it).

### B. Remove the trusted base

Each item is tested today and should become a Lean theorem about
`Spec.lean`.

- [x] **The permutation is a bijection** (`Bijection.lean`,
      `Inverse.lean`): every step is injective and has an explicit
      inverse, for every round.
- [x] **The differential 2-round and 3-round bounds are Lean theorems
      about the trail definitions** (`Bound.lean`, 2026-12-20), proven by
      `bv_decide` with no encoder in between: `two_rounds` (15 bits),
      `three_rounds` (26 bits), every start round, and
      `permutation_bound` (every real pair's trail through the 44
      rounds weighs at least 379 bits).
- [x] **The same for linear trails** (`LinBound.lean`, 2026-12-20):
      `lin_two_rounds` (12 bits), `lin_three_rounds` (26 bits),
      `lin_permutation_bound` (376 bits through the 44 rounds). They need
      only `LBasic`, not the tied-gate clause.
- [x] **Sponge facts** (`Sponge.lean`, 2026-12-20): `pad_injective`,
      `absorb_collision`, `message_collision`.
- [x] **Degree upper bound and the claims page** (`Degree.lean`,
      2026-12-20): `one_round` (12), `two_rounds_degree` (108),
      `zero_sum`, `two_rounds_zero_sum`; the draft's Security Claims
      section separates proven, assumed and tested.
- [x] **The differential 4-round bound as a direct theorem**
      (`Bound/Four.lean`, 2026-12-21): `four_rounds` (40 bits, every
      start round) and `permutation_bound4` (440 bits through the 44
      rounds). Each start round takes about 35 minutes and 43 GB of
      memory and stores a proof of 6 to 7 GB.
- [x] **The linear 4-round bound as a direct theorem**
      (`Bound/LinFour.lean`, 2026-12-21): `lin_four_rounds` (38 bits,
      every start round) and `lin_permutation_bound4` (418 bits through
      the 44 rounds). Each start round takes about 8 to 10 minutes and
      13 to 16 GB of memory and stores a proof of about 2 GB. No bound
      rests on certificates alone any more.
- [ ] **The model lower-bounds real trails.** Per component: an active κ
      cell costs at least 2 bits (in `Tables.lean`), an active AND at
      least 1 bit (differential) or 2 (linear) (done, `Gates.lean`), and
      the linear steps propagate differences exactly (done,
      `Linear.lean`) and masks exactly (done, `Masks.lean`). κ keeps
      cells active on both sides (done, `Tables.lean`).
      **Found 2026-12-20:** hunt gates of different hunts can depend on
      each other (`Dependence.lean`, `hunt_dependence`): hunts 3 and 4
      both read row 6, and a tied pair costs 1 bit, not 2 (differential),
      or 2, not 4 (linear).
- [x] **The certified model charges tied hunt gates their real cost**
      (2026-12-20): in `rust/src/eco.rs` and `Encoder.lean`, byte for
      byte the same. All 24 certificates redone; bounds unchanged.
- [x] **The tied-gate rule is proven for differences** (`HuntCost.lean`,
      2026-12-20): a valid Hunt step is followed by exactly the states
      with `huntWeight` bits fixed, in coordinates that are a bijection
      (`follows_iff`, `fixed_count`, `coords_inv`). The step from
      "`w` bits fixed" to "a `2 ^ -w` fraction" is not in Lean.
- [ ] **The tied-gate rule for masks**: needs sums of correlations
      over trails, not yet defined in Lean. Derived by hand and checked
      by sampling so far.
- [x] **A differential trail and its weight are defined in Lean**
      (`Trail.lean`, 2026-12-20): `Valid`, `weight`, `Chain`, with tied
      gates. `real_trail`: the differences any pair of inputs goes
      through form a valid trail, over any number of rounds.
- [x] **The differential weight, step by step** (2026-12-20). React
      (`ReactCost.lean`): a state follows exactly when each cell does,
      and an active cell allows at most 56 of 256 values. Hunt
      (`HuntCost.lean`): exactly `huntWeight` bits are fixed.
- [ ] **Counting and independence**: from "each active cell allows at
      most 56 of 256 values" and "`w` bits are fixed" to fractions of
      the `2 ^ 128` states; and that the costs of React, Hunt and of
      different rounds multiply (the independence assumption).
- [x] **A linear trail and its weight are defined in Lean**
      (`LinTrail.lean`, 2026-12-20): `LBasic`, `LValid`, `weight`,
      `Chain`. `refused`: a round that `LBasic` refuses has a step
      (React or one of the four hunts) with correlation exactly zero.
      The tied-gate clause of `LValid` is not covered: it is about two
      trails cancelling.
- [ ] **The linear weight half**: a valid trail's correlation is at
      most `2 ^ -(weight / 2)`; and that a correlation over several
      steps is the sum over trails.
- [x] **The formulas are defined in Lean** (`Encoder.lean`): the checker
      builds each formula itself, so the Rust encoder and CaDiCaL are not
      trusted. All 24 match the Rust output byte for byte.
- [ ] **The formula means the model.** A Lean definition of the trail
      model, and a proof that the encoder's clauses express it.
- [x] **Window arithmetic** (`Rounds.lean`): 26 bits per 3 rounds gives
      at least 364 bits over 44 rounds and more than 128 over any 15.

Exit: one Lean theorem stating the trail bound for the full round count,
assuming only the definition in `Spec.lean`.

### C. Stronger bounds, which a small state makes possible

- [x] 3-round bounds, both kinds, all start rounds (26 bits; 1 to 3
      minutes per certificate).
- [ ] Exact trail bounds over more rounds (4, 5, 6): a stronger statement
      per round.
- [ ] Bounds on differentials and linear hulls, not only single trails:
      with 16 cells, summing over the trails of a window may be feasible.
- [ ] Integral distinguishers: a division-property model, checked like the
      trail bounds.
- [x] Round constants break the translation symmetry, as a Lean theorem
      (`Constants.lean`).

### D. Evidence, labelled as such

- [x] Reduced-round attacks with the SAT solver: collision and preimage
      solved at 1 round, not at 2 in 600 s (`rust/examples/attack.rs`).
- [x] Statistical tests on reduced rounds: full dependence at 2 rounds,
      zero sums up to 4 rounds, nothing at 5.
- [x] Model against real rounds: no real trail lighter than the model.
- [ ] Finish the 3-round real-trail search (weights 26 to 36 are open).
- [ ] Division property, to bound how far zero sums can reach.

### E. Scale up (not started, on purpose)

Only after A to C. Nothing larger exists in the tree; a larger design would
be searched for and proven afresh, using what the small algorithm teaches.

## Caveats

- Bounds are for single trails in a relaxed model; they are not a security
  proof.
- A 128-bit state with a 64-bit capacity can never give more than 32 bits
  of collision resistance. The small algorithm is a research object.
- Results on the small algorithm are evidence about a larger one, not
  proofs of it.
