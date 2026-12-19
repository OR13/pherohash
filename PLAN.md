# Plan

## Goal

One hash function built only from a cellular automaton (κ, reacting inside
each cell) and pheromones (hunt, leak and spread between cells), understood
well enough that every statement about its strength is either proven or
labelled as evidence. Learning Internet-Draft writing, Lean 4 and Rust on
the way. Not for real use.

## Method: small first

PheroHash is specified small: 16 cells of 8 chemicals, a 128-bit state.
Small is what makes proofs and exhaustive tests practical on one machine
(10 cores, 64 GB RAM). Only when the small algorithm has the proofs listed
below does the project scale it up. A 512-bit design of the same kind
already exists with Lean-checked bounds (`designs/scaleup-8x8.txt`); it is
parked, not developed.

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

The project was reduced to one algorithm on 2026-12-19. The earlier
AES-style baseline, the first ring design and the separate analysis draft
were removed (they are in the git history and in `hillclimb/JOURNAL.md`).

PheroHash is the 4x4 design in `designs/pherohash.txt`, found by a short
hill climb (11 steps) scored by exact 2-round bounds. 44 rounds, rate 8
bytes, capacity 64 bits. The draft presents one argument: the 3-round
trail bound.

| Claim | Status |
|---|---|
| Draft, Rust and Lean describe the same function | checked: shared vectors, generated tables, and an implementation written from the draft alone (`tools/check_draft.py`) |
| **Main result:** every differential and every linear trail over 3 rounds weighs ≥ 26 bits, all 4 start rounds | **Lean-checked** (`designs/certs.tsv`); tight at start 0 |
| 2-round differential ≥ 15 bits and linear ≥ 12 bits, all 4 start rounds | **Lean-checked**; used as extra clauses for the 3-round proofs |
| Every trail over the 44 rounds weighs ≥ 14·26 = 364 bits (15 rounds already give 130 ≥ 128) | arithmetic on the checked bounds, not in Lean |
| 44 rounds | kept from the 2-round figure (2·22) as margin; the 3-round rule would allow 30 (decided 2026-12-19) |
| The permutation is a bijection | argued in the draft and tested (`permutation_inverts`), not yet a Lean theorem |
| Round constants break all 15 translations in every round | Rust check (`eco symmetry`) |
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

- [ ] **The permutation is a bijection.** κ on 8 bits is injective (done).
      Hunts and leak steps change one row by a function of other rows. A
      spread multiplies a row by `u = 1 + (an even number of moves)` in the
      group algebra of the torus, so `u^4 = 1`. With a 128-bit state the
      spread facts are small enough for `decide`.
- [ ] **The model lower-bounds real trails.** Per component: an active κ
      cell costs at least 2 bits (from `Tables.lean`), an active AND at
      least 1 bit (differential) or 2 (linear), and the linear steps
      propagate differences and masks exactly.
- [ ] **The CNF is the model.** A Lean encoder, with the checker comparing
      each CNF against it, so the Rust encoder leaves the trusted base.
- [ ] **Window arithmetic.** From per-window bounds to "every trail over
      N rounds weighs at least 128 bits", as a Lean theorem.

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
- [ ] Round constants break the translation symmetry, as a Lean theorem
      (16 moves, every round).

### D. Evidence, labelled as such

- [ ] Reduced-round attacks with the SAT solver (collisions and preimages
      on few rounds), to measure how far a direct attack reaches.
- [ ] Statistical tests on reduced rounds (avalanche, cube sums).

### E. Scale up (not started, on purpose)

Only after A to C. The 512-bit design `designs/scaleup-8x8.txt` has
Lean-checked bounds at all 8 start rounds: 2-round differential ≥ 16 bits,
2-round linear ≥ 19 bits, 3-round differential ≥ 31 bits
(`designs/scaleup-8x8-certs*.tsv`). What the small algorithm teaches decides
whether that design, or a new one, becomes the larger hash.

## Caveats

- Bounds are for single trails in a relaxed model; they are not a security
  proof.
- A 128-bit state with a 64-bit capacity can never give more than 32 bits
  of collision resistance. The small algorithm is a research object.
- Results on the small algorithm are evidence about a larger one, not
  proofs of it.
