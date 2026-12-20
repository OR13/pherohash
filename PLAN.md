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
| **Main result:** every differential and every linear trail over 3 rounds weighs ≥ 26 bits, all 4 start rounds | **Lean-checked** (`designs/ph-32-certs.tsv`); tight at start 0 |
| 4-round differential ≥ 40 bits and linear ≥ 38 bits, all 4 start rounds; so the 44 rounds weigh ≥ 418 | **Lean-checked** (certificates), **Lean theorem** (`weight_44_from4`); tight |
| 2-round differential ≥ 15 bits and linear ≥ 12 bits, all 4 start rounds | **Lean-checked**, independent of the 3-round certificates |
| If every 3 rounds weigh ≥ 26 bits, the 44 rounds weigh ≥ 364 and any 15 more than 128 | **Lean theorem** (`weight_44`, `weight_15`) |
| The certificate formulas are built by Lean, not by Rust | done (`Encoder.lean`, `lean/check_encoder.sh`) |
| Real trails weigh at least what the model says, and the formula's clauses mean the model | **not proven**: the trusted link |
| A trail's weight is its real cost | **false in general**: Lean proves a case where a round costs 1 bit and the model charges 2 (`hunt_dependence`). Charging the exact Hunt cost leaves the 2-, 3- and 4-round bounds unchanged (solver, **evidence**) |
| 44 rounds | kept from the 2-round figure (2·22) as margin; the 3-round rule would allow 30 (decided 2026-12-19) |
| The permutation is a bijection | **Lean theorem**, with an explicit inverse (`permuteInv_permute`, `permute_permuteInv`) |
| Leak, spread and add constant pass differences and linear masks through exactly | **Lean theorem** (`Linear.lean`, `Masks.lean`) |
| Round constants break all 15 translations in every round | **Lean theorem** (`constants_break_translations`) |
| Degree | upper bounds only: 3, 27, then the trivial 127 from round 3; proves nothing about the true degree |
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
- [ ] **The model lower-bounds real trails.** Per component: an active κ
      cell costs at least 2 bits (in `Tables.lean`), an active AND at
      least 1 bit (differential) or 2 (linear) (done, `Gates.lean`), and
      the linear steps propagate differences exactly (done,
      `Linear.lean`) and masks exactly (done, `Masks.lean`). κ keeps
      cells active on both sides (done, `Tables.lean`).
      **Found 2026-12-20:** the model can charge more than a real round
      costs. Hunt gates of different hunts can depend on each other
      (`Dependence.lean`, `hunt_dependence`: model 2 bits, real 1 bit).
      So "real probability ≤ 2^-model weight" is false as stated. What
      can still be proven is the weaker statement that a real trail's
      weight, counted gate by gate, is at least the model's.
      **Measured 2026-12-20:** only hunts 3 and 4 can be tied, through
      row 6; a tied pair costs 1 bit instead of 2 (differential) or 2
      instead of 4 (linear). With the exact Hunt cost
      (`ECO_EXACT_HUNT=1`, Rust only) the solver gives the same bounds:
      diff 15/26/40 over 2/3/4 rounds, lin 12/26 over 2/3. Evidence: no
      Lean-checked certificate, and 4-round linear not rerun.
- [ ] **Decide what to do about dependent hunt gates** (the user's call):
      make the exact Hunt cost the certified model (port it to
      `Encoder.lean`, redo the 24 certificates; the measured bounds say
      the numbers stay); or change the design so hunts cannot share
      inputs; or leave the certificates as weight bounds with the caveat.
- [x] **The formulas are defined in Lean** (`Encoder.lean`): the checker
      builds each formula itself, so the Rust encoder and CaDiCaL are not
      trusted. All 16 match the Rust output byte for byte.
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
