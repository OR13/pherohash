# Plan: design PheroHash and establish its security

## What "prove its security" can mean

No one can prove that a concrete hash function is secure. SHA-3 has no such
proof either. What can be proven splits into four layers, and the plan works
through them bottom-up:

| Layer | What we can establish | Strength |
|---|---|---|
| Mode | The sponge is indifferentiable from a random oracle up to about 2^(c/2) = 2^128 queries, *if* P is an ideal permutation (Bertoni et al., 2008). | Theorem, but conditional on an ideal P |
| Implementation | Rust matches the spec, P is a bijection, padding is injective, output length is right. | Machine-checked proof (Lean) |
| Permutation, known attack classes | Lower bounds on differential and linear trail weight, algebraic degree, and the absence of rotational and invariant-subspace structure, for a stated number of rounds. | Proof for each class (SAT/MILP certificates, ideally checked in Lean) |
| Permutation, everything else | Nobody breaks it after years of public scrutiny. | Evidence, never a proof |

The goal is therefore: **a frozen design where layers 1 to 3 are proven and
layer 4 has started**, with a round count set from the layer 3 bounds plus a
margin.

## Where we are (2026-12-12)

* 128-bit generic claim from the 256-bit capacity: stated, not proven.
* `cargo run --release --example score` (from `rust/`) scores the spec
  parameters:

  | Rounds | 1 | 2 | 3 | 4 | 5 |
  |---|---|---|---|---|---|
  | Lightest differential trail found, beam 200 (bits) | 2 | 18 | 220 | 419 | 632 |
  | Lightest differential trail found, beam 3,200 (bits) | 2 | 18 | 111 | 279 | 520 |
  | Lightest linear trail found, beam 3,200 (bits) | 2 | 15 | 247 | 517 | 754 |

  Full diffusion takes 3 rounds. **These are lighter than the draft's figures
  (253, 768 and 1,030 bits)**, because this search also follows rows whose
  difference is dense, which the earlier search pruned. The draft's
  Security Considerations and Design Rationale sections need correcting.
* Lightest linear trails found for the spec (weight = -2 log2 |correlation|):
  2, 15, 258, 526 and 765 bits over 1 to 5 rounds. Linear trails pass 512 bits
  a round earlier than differential ones, so differential trails set the
  trail-round count (5).
* Diffusion now takes the worst of four measures. For the spec: structural
  forward 3, structural backward 2, forward avalanche 3 (every output bit
  flips with frequency in [0.25, 0.75] for every input flip), backward
  empirical dependence 3.
* The offset climb found nothing real. Its variants looked better only
  against the narrow beam-200 search; at beam 800 their 3-round differential
  trails weigh 80 bits against the spec's 136. `hillclimb/best.txt` is reset
  to the spec.
* **The trail search is the bottleneck.** It keeps finding lighter trails as
  the beam grows, so hill-climbing against it rewards the search's blind
  spots. Exact bounds (Phase 3: SAT/MILP for 2 and 3 rounds) are needed
  before more design search is meaningful.
* The harness's current recommendation is 12 rounds, against the
  placeholder of 24. That is not a security claim: it models only
  differential trails and diffusion, and the search only finds trails, so
  it gives upper bounds rather than proven lower bounds.

## Wide-trail redesign (promoted to the spec 2026-12-12)

κ on all 64 columns every round, then a ShiftRows-like column shift and an
MDS mix (branch number 9) on 8 groups of 8 columns. By the wide-trail theorem
every differential trail over 12 rounds and every linear trail over 16
rounds weighs at least 512 bits: a **proven** trail-level bound, inside the
24 rounds. The draft, Rust, Lean and all test vectors are updated; v0 is in
`archive/v0/`.

Next targets: cost (a cheaper mix with a proven branch number; about 650
word operations per round now), bounds beyond single trails (clustering),
and Lean proofs of the bound arithmetic and of the mix's MDS property.

## Phases

Each phase has exit criteria. `/loop /hillclimb` works through the checkbox
items in order once the offset climb plateaus.

### Phase 1: measurement

- [x] Scoring harness: diffusion, beam-searched differential trails, a
      recommended-rounds objective (`rust/src/analysis.rs`).
- [x] Offset hill-climb with a log (`hillclimb/`).
- [x] Linear trails: a correlation (LAT) version of the beam search, folded
      into `Score` as `max(diff_rounds, lin_rounds)`.
- [x] Backward diffusion (through P⁻¹), so `diffusion` covers both directions,
      plus an empirical avalanche test to confirm the structural count.
- [x] Robustness check: rescore the top 5 variants at 4 times the beam
      width. If the ranking changes, raise the default effort.
      **Result: the ranking flipped and the search does not converge**
      (spec 3-round differential: 220 at beam 200, 136 at 800, 111 at 3,200).
      Default raised to 800; the exit criterion is not met by any affordable
      beam.
- [ ] Correct the draft's trail figures to what the harness finds.

Exit: the score includes differential, linear and two-way diffusion, and its
ranking is stable when the search effort grows.

### Phase 2: design search (hill-climb)

- [x] Offset climb (automatic) until 60 candidates in a row are dropped
      (plateaued 2026-12-12 at `10 2 5 2,20,226,446,670`).
- [ ] Structural variants, one at a time, each behind a `Params` field and
      a test showing the default still matches the spec:
  - [ ] round pattern other than strict column/row alternation (for example
        `CCR` or `CRR`);
  - [ ] leak from row k into rows k+1 *and* k+3;
  - [ ] spread with three offsets (cost: +8 rotations and XORs per round);
  - [ ] the κ mirror image in one direction.
- [ ] Cost per round in `Score` (operation count), so that structural
      changes trade security per round against speed: the objective becomes
      operations per block at the recommended round count.

Exit (design freeze): no change in 2 consecutive loop sessions, and the
user approves promoting `hillclimb/best.txt` into the spec. Promotion means
changing the draft, `rust/src/lib.rs` and `lean/PheroHash/Spec.lean`, and
regenerating all three vector sets (`cargo run --release --example vectors`).

### Phase 3: proven bounds

- [ ] Branch number of the linear layer (exact, by SAT or exhaustive search
      on low-weight inputs) and the minimum number of active κ cells over 1
      and 2 rounds.
- [ ] SAT/MILP model of differential trails with the exact κ weights:
      *proven* minimum weight for 1, 2 and 3 rounds. Bounds for more rounds
      by composition: w(a+b) ≥ w(a) + w(b).
- [ ] Same for linear trails.
- [ ] Division-property degree bound and the longest integral or cube
      distinguisher.
- [ ] Lean: the round constants break rotational symmetry (for each round r
      and each rotation 0 < k < 64, rotating does not commute with the round).
      Decidable, so `native_decide` or `bv_decide` can do it.
- [ ] Lean: check the SAT certificates for the small bounds (`bv_decide`
      already checks LRAT proofs in the kernel). Check larger ones with an
      external verified checker such as cake_lpr.
- [ ] Lean exercises 1 to 5 (the user's), then bijectivity of P.

Exit: a table in the draft, "attack class → rounds needed → proof
artefact", every entry backed by a checked certificate.

### Phase 4: freeze and publish

- [ ] Round count = max over the Phase 3 classes × 2, rounded up to even.
- [ ] Update the draft's Security Considerations with the Phase 3 table and
      state the indifferentiability bound with its citation.
- [ ] Submit draft -00. Post reduced-round challenge instances (1 to 6
      rounds, collisions and preimages) and invite cryptanalysis.

Exit: there is none. Layer 4 is ongoing.

## Caveats on the hill-climb

* **Goodhart.** Climbing a heuristic search score finds designs that beat
  *that search*. Phase 3 bounds are the check: a variant whose proven bound
  disagrees with its searched weight shows where the search is blind.
* The objective is coarse (an integer round count). Ties are broken by the
  total trail weight, so most progress shows up as that total rising.
