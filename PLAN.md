# Plan: establish PheroHash's security

## Goals

1. **A new kind of hash function** that combines both halves of the idea:
   the **automaton** (the invertible rule κ reacting inside each cell) and the
   **pheromone** (chemicals leaking between cells and spreading along their
   trails: reaction and diffusion on the grid).
2. **Steer clear of deployed designs.** No component or layout taken from
   systems used in production (AES/Rijndael, Whirlpool, Keccak/SHA-3, Ascon,
   and the like): no ShiftRows/MixColumns, no MDS matrices over GF(2^8), no
   θ/ρ/π/χ. Attack techniques learned on PheroHash should not transfer to
   production systems, and the design should be ours to break.
3. **Proven where possible.** Every security claim is a proven bound (SAT
   certificates, ideally checked in Lean) or explicitly marked as evidence.
4. Learning: Internet-Draft writing, Lean 4 and Rust. Not for real use.

**Status against the goals.** The spec today (2026-12-12) is a wide-trail
design whose linear layer is AES's shift and Whirlpool's MDS mix. It meets
goal 3 but breaks goals 1 and 2. It is a **temporary baseline**, to be
replaced by a reaction-diffusion linear layer with a proven bound; it shows
what a proven bound looks like and gives the numbers to beat.

## What "prove its security" can mean

No one can prove that a concrete hash function is secure; SHA-3 has no such
proof either. What can be established splits into four layers:

| Layer | What we can establish | Strength |
|---|---|---|
| Mode | The sponge is indifferentiable from a random oracle up to about 2^(c/2) = 2^128 queries, *if* P is an ideal permutation (Bertoni et al., 2008). | Theorem, conditional on an ideal P |
| Implementation | Rust matches the spec, P is a bijection, padding is injective, output length is right. | Machine-checked proof (Lean) |
| Permutation, known attack classes | Lower bounds for differential and linear trails, algebraic degree, rotational and invariant-subspace structure, for a stated number of rounds. | A proof for each class, ideally checked in Lean |
| Permutation, everything else | Nobody breaks it after years of public scrutiny. | Evidence, never a proof |

Goal: **layers 1 to 3 established for a frozen design, and layer 4 started.**

## Where we are (2026-12-12)

The design: κ as an 8-bit S-box on all 64 columns, a column shift, and an
MDS mix (Whirlpool's circulant, branch number 9) on 8 groups of 8 columns,
for 24 rounds. `cargo run --release --example report` (from `rust/`) prints:

| Rounds | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| Proven minimum active columns | 1 | 9 | 10 | 81 | 82 |
| Proven differential floor (bits) | 2 | 20 | 22 | 178 | 180 |
| Lightest differential trail found, beam 800 (bits) | 2 | 22 | 187 | 429 | 672 |
| Proven linear floor (bits) | 2 | 18 | 20 | 162 | 164 |
| Lightest linear trail found, beam 800 (bits) | 2 | 20 | 176 | 423 | 663 |

* **Proven:** every differential trail over 12 rounds and every linear trail
  over 16 rounds weighs at least 512 bits (wide-trail theorem; the MDS
  property is checked exhaustively in a Rust test). 24 rounds is 1.5 times
  the slower of the two.
* **Diffusion:** 2 rounds structurally, 3 rounds by strict avalanche, in
  both directions.
* **Not established:** clustering (differentials and hulls), algebraic
  degree and integral distinguishers, rebound attacks on the hash, and
  rotational structure (only the round constants break rotation by
  multiples of 8 columns).
* **Cost:** about 650 word operations per round, 4.5 times v0's.
* **History:** v0 (alternating κ with leak and spread) is in commit 391991c.
  Its searched trail weights kept falling as the search widened, and SAT
  proved only 13 bits over 2 rounds. That is why the design moved to the
  wide-trail strategy, where the bound comes from a theorem.

## Next steps

### 1. Machine-check what is already proven (Lean)

- [ ] Lean exercises 1 to 3 (the user's): the mix inverse, the shift
      inverse, and the shift's order 8.
- [ ] The mix is MDS: every square submatrix of the circulant is nonsingular
      over GF(2^8). This is finite (12,870 minors), so `native_decide` can
      check it, or `decide` once `gmul` is written structurally.
- [ ] κ on 8 cells: maximum DDT entry 56 and maximum |LAT| entry 128, by
      exhaustive check.
- [ ] The bound arithmetic: from branch number 9 and those maxima, derive
      ≥ 512 bits at 12 (differential) and 16 (linear) rounds. This needs the
      wide-trail theorem itself in Lean (the four-round superbox argument),
      the main proof effort of this step.
- [ ] Bijectivity of P (κ is a bijection on 8-cell rings, and shift, mix and
      the constants are invertible).

Exit: `lake build` checks the trail bounds stated in the draft.

### 2. Beyond single trails

- [ ] Differential clustering: the exact maximum probability of a 2-round
      differential, summed over the trails inside one super-box (8 columns
      → mix → 8 columns: a 64-bit function, so feasible by its DDT
      restricted to low-weight inputs, as Rijndael's analysis did).
- [ ] The same for linear hulls (correlation of the super-box).
- [ ] Algebraic degree: κ has degree 3, so after r rounds degree ≤ 3^r.
      Use the division property (SAT model) for an exact bound and the
      longest integral distinguisher.
- [ ] Rotational structure: in Lean, show that no round commutes with a
      rotation by a multiple of 8 columns (decidable per round).
- [ ] Rebound / start-from-the-middle on the hash (the known weak spot of
      AES-like hashes such as Whirlpool and Grøstl): an estimate of the
      number of rounds this kind of attack can reach.

Exit: a table in the draft, "attack class → rounds reached → argument".

### 3. Cost

- [ ] Count operations per round in Rust (scoring, not timing).
- [ ] Search for cheaper mixes: circulants with small coefficients (few
      `xtime` calls), or a near-MDS matrix with branch number 8 or less but
      fewer XORs. For each candidate, prove the branch number (exhaustive
      check of all square submatrices for MDS; SAT via `bounds.rs` for
      others) and recompute the proven round count. Objective: operations
      per block at the proven round count plus the margin.
- [ ] If a candidate wins, promote it (draft, `lib.rs`, `Spec.lean`, all
      three vector sets).

### 4. Freeze and publish

- [ ] Set the round count from steps 1 to 3 with an explicit margin.
- [ ] Update Security Considerations with the step 2 table.
- [ ] Submit draft -00. Post reduced-round challenges (collisions and
      preimages for 2 to 8 rounds) and invite cryptanalysis.

## Caveats

* Searched trail weights are **upper bounds** on the lightest trail: the
  search finds trails, it does not rule them out. v0 showed how far they can
  be from the truth.
* A trail bound is not a bound on a differential or a hull; step 2 covers
  that gap.
* Nothing here is for real use.
