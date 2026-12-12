# Plan: a new hash function with understood security

## End state

PheroHash is done when all five hold:

1. **128-bit security claim.** Collision, preimage and second-preimage
   resistance of 128 bits: the generic bound from the 256-bit capacity, plus
   proven bounds showing that every known attack class on the permutation
   needs more than 2^128 work at the full round count, with a stated margin.
2. **Not based on existing systems.** No component or layout taken from a
   design used in production (AES/Rijndael, Whirlpool, Keccak/SHA-3, Ascon,
   and the like): no ShiftRows/MixColumns, no MDS matrices over GF(2^8), no
   θ/ρ/π/χ. Attack techniques learned on PheroHash should not transfer to
   production systems.
3. **Novel math, or a novel combination of math.** The permutation combines
   the **automaton** (Daemen's invertible degree-3 rule κ, reacting inside
   each cell) with the **pheromone** (chemicals leaking between cells and
   spreading along their trails: reaction and diffusion on the grid).
4. **A clear understanding of its security.** A table in the draft, one row
   per attack class, stating the rounds the attack reaches, the bound at
   full rounds, and the argument behind it (theorem, SAT certificate, Lean
   proof, or evidence only). Every claim is either proven or labelled as
   evidence; no claim rests on a heuristic search.
5. **Security over speed.** Performance is not a goal. Rounds, operations
   and state size may grow as far as security needs.

Plus the learning goals: Internet-Draft writing, Lean 4 and Rust. Not for
real use.

## What "prove its security" can mean

No one can prove a concrete hash function secure; SHA-3 has no such proof
either. What can be established splits into four layers:

| Layer | What we can establish | Strength |
|---|---|---|
| Mode | The sponge is indifferentiable from a random oracle up to about 2^(c/2) = 2^128 queries, *if* P is an ideal permutation (Bertoni et al., 2008). | Theorem, conditional on an ideal P |
| Implementation | Rust matches the spec, P is a bijection, padding is injective, output length is right. | Machine-checked proof (Lean) |
| Permutation, known attack classes | Lower bounds for differential and linear trails and their clustering, algebraic degree, integral, rotational and invariant-subspace structure, for a stated number of rounds. | A proof for each class, ideally checked in Lean |
| Permutation, everything else | Nobody breaks it after years of public scrutiny. | Evidence, never a proof |

End state 4 means layers 1 to 3 are established and layer 4 has started.

## Where we are (2026-12-12)

The spec is a **temporary baseline**: κ on every column, then AES's column
shift and Whirlpool's MDS mix, 24 rounds. It meets the proof standard (every
differential trail over 12 rounds and every linear trail over 16 weighs at
least 512 bits, by the wide-trail theorem) but breaks end states 2 and 3.
It is the bar a pheromone design has to clear with its own proofs.

`cargo run --release --example report` (from `rust/`) for the baseline:

| Rounds | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| Proven minimum active columns | 1 | 9 | 10 | 81 | 82 |
| Lightest differential trail found, beam 800 (bits) | 2 | 22 | 187 | 429 | 672 |
| Lightest linear trail found, beam 800 (bits) | 2 | 20 | 176 | 423 | 663 |

The first pheromone design (v0: κ alternating across cells and along rows,
with leak and spread; commit 391991c) failed on proof, not on the idea: its
searched trail weights kept falling as the search widened, and SAT proved
only 6 active columns (13 bits) over 2 rounds. No theorem covers a
leak-and-spread layer, so its bounds must come from SAT, and the SAT model
must get fast enough to prove useful numbers.

## Next steps

### 1. A proof tool for pheromone layers

- [ ] Make `bounds.rs` fast enough: search upwards from small bounds, fix the
      first active column (rotation symmetry), and compose bounds for short
      round counts (w(a+b) ≥ w(a) + w(b)). Exit: v0's 2-round bound (6
      columns) in minutes, and 3- and 4-round bounds for v0.
- [ ] Emit and check the UNSAT certificates (DRAT/LRAT), so a bound is a
      checked proof and not just solver output.

### 2. Design: automaton + pheromone

- [ ] Define the design space: κ across each cell; leak (chemical k into
      chemical k+1 from nearby cells, at chosen offsets); spread (each
      chemical along its own ring, odd number of taps so it inverts); κ
      along the rows on some rounds (the original "two directions").
      Optional: a wider state or more chemicals per cell, since speed is not
      a goal.
- [ ] Climb on **proven** active-column bounds only (step 1), never on
      searched weights. Objective: the fewest rounds to a proven 512-bit
      trail bound. Check each candidate against end state 2 (no layout from
      a deployed design).
- [ ] Promote the winner: draft, `lib.rs`, `Spec.lean`, all three vector
      sets. The shift and MDS mix go away.

### 3. Security beyond single trails

- [ ] Differential clustering and linear hulls.
- [ ] Algebraic degree (division property) and integral distinguishers.
- [ ] Rotational and invariant-subspace structure, and the role of the round
      constants (Lean, decidable per round).
- [ ] Attacks on the sponge itself: rebound, start-from-the-middle, and
      multi-block (internal) differentials.
- [ ] Set the round count: the most rounds any class reaches, times 2.

Exit: the attack-class table of end state 4, in the draft.

### 4. Lean

- [ ] κ is a bijection on rings whose size is not a multiple of 6 (exercise
      6, the user's; the general proof follows Kriepke and Kyureghyan).
- [ ] P is a bijection; padding is injective; output length (exercises 4
      and 5, the user's).
- [ ] κ's difference and correlation table maxima (exhaustive check).
- [ ] Check the SAT certificates of step 1.

### 5. Publish

- [ ] Submit draft -00. Post reduced-round challenges (collisions and
      preimages for a few rounds) and invite cryptanalysis.

## Caveats

* Searched trail weights are **upper bounds** on the lightest trail: the
  search finds trails, it does not rule them out. v0 showed how far they can
  be from the truth. They are a sanity check only.
* A trail bound is not a bound on a differential or a hull; step 3 covers
  that gap.
* Nothing here is for real use.
