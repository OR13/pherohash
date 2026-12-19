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

## Focus from 2026-12-19: what this machine can prove

The search is over and the 8x8 candidate (`hillclimb/candidate.txt`) is the
proposed algorithm. Nothing goes to the IETF datatracker until the project
is ready; the editor's copies on GitHub Pages are the publication. The work
now is to raise confidence in the candidate with proofs that fit this
machine (10 cores, 64 GB RAM, about 400 GB free disk), in this order.
Proven results only; anything else is labelled evidence. This section
overrides the order of "Next steps" below, which is kept as history.

### A. An exact, checked description of the candidate

- [x] The analysis draft's description matches the code (2026-12-19): a
      second implementation written from the draft's text and tables alone
      reproduces the Rust states after 1, 2, 24 and 112 rounds
      (`tools/check_draft.py`). Test vectors are in the draft's appendix
      and in `rust/tests/candidate.rs`.
- [ ] A Lean model of the candidate (`lean/PheroHash/Candidate.lean`) that
      reproduces the same vectors by `native_decide`, so draft, Rust and
      Lean agree as they do for the baseline. Every proof below is about
      this model.
- [ ] Decide when to promote the candidate into the specification draft
      (replacing shift and mix): it needs a round count, round constants
      beyond the 24-entry table, a hash-level description and vectors in
      all three places. Until then the specification describes the
      baseline and the analysis draft describes the candidate.

### B. Remove the trusted base, one item at a time

The analysis draft's "Trusted Base" lists four things that are tested or
argued but not proven. Each can be proven in Lean with little compute.

- [ ] **The candidate is a permutation.** κ on 8 cells is injective
      (done, `Proofs.lean`). Hunts and leak steps change one row by a
      function of other rows. A spread multiplies a row by `u = 1 + sum of
      moves` in the group algebra of the torus; with an odd number of
      terms `u^8 = 1`, so `u^7` is the inverse. Check `u^8 = 1` for the 8
      rows at each of the 8 rounds of the period (64 small computations),
      then compose. Result: a Lean theorem that the round function is a
      bijection for every round number.
- [ ] **The model lower-bounds real trails.** Prove per component: an
      active κ cell costs at least 2 bits (follows from `Tables.lean`:
      best differential 56/256, best correlation 1/2); an active AND costs
      at least 1 bit (differential) or 2 bits (linear); leak, spread and
      moves are linear, so differences and masks propagate exactly. Then
      one theorem: every real trail satisfies the model at no more than
      its real weight.
- [ ] **The CNF is the model.** Write the encoder in Lean and have the
      checker compare each CNF it checks with the one Lean generates (or
      generate it in Lean outright), so the Rust encoder leaves the
      trusted base. Re-checking the 2-round certificates costs under an
      hour; redoing the 3-round ones costs about 19 hours.
- [ ] **The cube-pruning argument and the window arithmetic.** Mechanize
      the prose proof in `CheckCubes.lean` (why a dropped count vector
      cannot hold a light trail, given the 2-round bound) and the step
      from per-window bounds to "every trail over N rounds weighs at
      least 512 bits".

Exit: one Lean theorem, "every differential trail of the candidate over 51
rounds, and every linear trail over 56 rounds, weighs at least 512 bits",
whose only assumptions are the definition of the candidate and Lean's
kernel and compiler.

### C. New bounds that may fit

- [ ] **3-round linear bound, streamed.** The disk limit came from keeping
      every cube's proof until the end. Solve, check and delete one cube
      at a time and the limit is the largest single proof. Time is then
      the unknown (v0's 3-round linear search timed out). Pilot: one start
      round, a low bound first, then raise it. A bound of 29 bits or more
      lowers the round count from 56; any proven bound is a result.
- [ ] **Round constants break the translation symmetry**, in Lean: for
      each of the 24 constants and each of the 63 nonzero translations,
      the constant is not invariant (decidable, tiny). Today this is a
      Rust check (`eco symmetry`).
- [ ] **Integral distinguishers (division property), pilot.** A SAT model
      of bit-based division property for 2 to 5 rounds, with LRAT proofs
      checked in Lean like the trail bounds. Its size at 512 bits is
      untested; the pilot decides whether it fits.

### D. Evidence, labelled as such

- [ ] Reduced-round attacks with the SAT solver: collisions and preimages
      on 1 to 4 rounds of a small-rate sponge, to measure how many rounds
      a direct attack reaches. This is evidence of margin, never a proof.

### E. Sponge and implementation (Lean exercises, the user's)

- [ ] Padding is injective; output length is right; the sponge built on a
      bijection is well defined (exercises 4 and 5).
- [ ] κ is a bijection on every ring size that is not a multiple of 6
      (exercise 6).

### Not on this machine

4-round bounds, clustering and hulls for designs with hunts (needs new
mathematics), and rebound or inside-out cryptanalysis (needs
cryptanalysts). See step 7 below.

### Ready to submit a draft when

A and B are done, the candidate is the specification, and the analysis
draft has the attack-class table of end state 4 with every row either
proven or labelled evidence.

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

### 1. A proof tool for pheromone layers (done 2026-12-12)

- [x] `rust/src/eco.rs`: a generic design (geometry, leak, spread, moving
      ants, predators) and a SAT model of its trails that counts **bits**:
      2 per active cell (κ's floor: 2.19 differential, 2 linear), and 1
      (differential) or 2 (linear) per active predator AND. Sound by
      construction and tested: real pairs always satisfy the model, and the
      linear model is the exact transpose. v0's 2-round bound now takes 1 s
      (differential) instead of timing out.
- [x] Emit UNSAT certificates (LRAT) from CaDiCaL and check them in Lean.
      `eco cert ROUNDS diff|lin W STEM` writes `STEM.cnf` and a text LRAT
      proof; `lake build checkcert && .lake/build/bin/checkcert STEM` runs
      `PheroHash.Certs.check`, which is Lean's `verifyCert` (the
      `bv_decide` checker; soundness theorem `check_sound`). Checked: v0
      2-round differential ≥ 12 (119 MB proof, 4 s) and linear ≥ 18 (1.9 GB
      proof, solved in 154 s). Rejects a proof
      against the wrong CNF and a CNF with a clause removed. Not covered:
      that the Rust encoder's CNF is the trail model (tested in Rust only).
- [x] Certify the candidate's 2-round bounds at every start round
      (2026-12-14). Candidate: `hillclimb/candidate.txt` (E4 8x8 best,
      period 8). `lean/certify.sh 2 diff 16 hillclimb/candidate.txt
      lean/certs/8x8` and `... 2 lin 19 ...` regenerate each CNF
      (`eco cnf` is deterministic; hashes in `hillclimb/certs.tsv`), solve
      it with LRAT and check the proof with `checkcert`. **16/16 checked**:
      differential ≥ 16 and linear ≥ 19 at start rounds 0-7. Cost:
      differential 10 GB of proofs, 509 s solving, 340 s checking; linear
      35 GB, 1764 s, 1064 s. Checker RAM was measured only on one proof
      (6.7 GB for 1.85 GB); the largest, 6.8 GB, should need about 25 GB
      (an estimate). Proofs are deleted after checking; rerun the script
      to reproduce them.
- [x] Certify the 3-round bounds (differential; linear deferred to step 7).
      Pipeline working (2026-12-17):
      `eco cubes ROUNDS diff|lin W DIR` (ECO_KNOWN=2,TWO) writes one CNF and
      LRAT proof per cube; `lake exe checkcubes N K TWO DIR` enumerates the
      count vectors itself, drops those the pruning rule drops, and checks
      that every kept cube has a proof `check` accepts (missing proof, or a
      wrong K, is reported). Demo: v0 3-round differential ≥ 23, 125 cubes,
      all checked (49 s to solve). Still trusted: that each cube CNF encodes
      its cube (Rust), and the split and pruning argument (prose, in
      `CheckCubes.lean`; relies on the 2-round bound `TWO`, which is
      certified at every start). **8x8 candidate, 3-round differential
      ≥ 31, start round 0: 343 cubes, all checked in Lean** (2690 s to
      solve with 6 jobs, 172 GB of proofs, the largest 7 GB; checked in
      5244 s, peak 26 GB RAM). **Start round 1: 343 cubes, all checked in Lean**
      (2026-12-18: 3026 s to solve, 5840 s to check). **Start round 2:
      all 343 checked** (3340 s, 6239 s). **Start round 3: all 343
      checked** (3199 s, 6219 s). **Start round 4: all 343 checked**
      (2026-12-19: 2692 s, 5474 s). **Start round 5: all 343 checked**
      (2368 s, 4680 s). **Start round 6: all 343 checked**
      (2682 s, 5576 s). **Start round 7: all 343 checked**
      (2977 s, 5617 s, 183 GB of proofs). **So 3-round differential ≥ 31
      is Lean-checked at all 8 start rounds** (2026-12-19; rows for starts
      1-7 in `hillclimb/certs3.tsv`, start 0 in JOURNAL 2026-12-17; about
      19 h of compute in all). `lean/certify3-rest.sh` reruns any start
      without a fully checked row. 3-round linear: deferred (step 7).

What each candidate number rests on (2026-12-14):

| Claim | Status |
|---|---|
| 2-round differential ≥ 16 and linear ≥ 19 bits, every start round | **Lean-checked** (CNF UNSAT), relative to the trusted encoder |
| CNF = trail model; model weights lower-bound real trails (κ ≥ 2 bits per active cell, hunts 1/2 bits per AND) | Rust code and tests only, not proven in Lean |
| 2-round differential exactly 16 (a 16-bit model trail exists); linear trail of 22 | solver witness (upper bound in the model) |
| 3-round differential ≥ 31, every start round | **Lean-checked** per cube (343/343 at each of the 8 starts) plus the coverage enumeration; trusted: cube encoding and the pruning argument (prose) |
| 56 rounds for a 512-bit single-trail bound (linear 2·⌈512/19⌉ = 56 from 2-round windows; differential 3·⌈512/31⌉ = 51 from 3-round windows) | arithmetic on the checked bounds, not in Lean; single trails only, so not a security claim (no clustering, hulls, or other attack classes) |
| 128-bit security | **not claimed** |
- Dropped: denser diffusion (several leak/spread passes per round). It
  saves rounds, but its XOR-heavy SAT models are beyond CaDiCaL (3 passes:
  only 6 bits proven in 8 minutes) and would need a new solver. Rounds are
  cheap here, so we keep the provable single-pass layer instead.

### 2. Experiments: automaton + pheromone

Every experiment is scored the same way (`cargo run --release --example eco
-- score DESIGN`): the **proven** minimum trail weight over 2 rounds,
differential and linear, and the rounds it implies for a proven 512-bit bound
(composing 2-round windows). Lower rounds win; ties go to more proven bits.
Searched weights are never used.

Design principles: every step invertible by construction; structure fixed,
not driven by the data; full-width round constants; nothing from deployed
designs (end state 2); one idea at a time, kept only if it raises a proven
number or closes an attack class.

| # | Experiment | Question | Climb command |
|---|---|---|---|
| E0 | Baseline: v0's layer, κ across cells | Where does plain automaton + pheromone stand? | done: 12 diff bits, ≥ 15 lin bits per 2 rounds → **86 rounds** |
| E1 | Ring routing: leak and spread offsets, how many links, which chemical leaks into which (`jump`) | How much does better routing alone buy? | done: nothing. 40 candidates, none above v0's 12 diff bits → still **86 rounds** |
| E2 | Moving ants: the offsets shift every round (`ldrift`, `sdrift`) | Does breaking the round-to-round repetition raise the bound? | paused: a 2-round window contains one pheromone layer, so drift cannot show in it (16 candidates, all ≤ 12 diff bits). Needs 3-round scoring; revisit in E6 |
| E3 | Predators: `prey ^= mv(pred) & !mv(other)` between cells | Do nonlinear hunts between cells raise the bound (each active AND costs the attacker)? | `predators` done: **no gain under the 3-round filter** (48 candidates, 21 failed the filter, none beat v0's `86 12/12 18/20`). First pass: 12 → 18 diff and 16 → 18 lin bits per 2 rounds (exact) → 58 rounds on 2-round scoring. **3-round check: differential gain confirmed (≥ 31 proven vs a 30-bit v0 trail); linear gain not confirmed: E3 has a 62-bit 3-round linear trail, v0's lightest found is 110.** The 2-round score is gameable by hunts. Redone under the filter (journal 2026-12-13). `ants+predators` waits for 3-round scoring (E2) |
| E4 | Geometry: 8×8 and 4×4×4 tori instead of a 64-cell ring | Do shorter distances (more neighbours) raise the bound? | `8x8` done: 128 (random start) → **64 rounds** on start-round-0 2-round scoring (`16/16 19/22`, 3-round found 66/238), under the relative 3-round filter; Differential 2-round ≥ 16 holds at all 8 start rounds (exact); **3-round differential ≥ 31 proven** (all 8 start rounds, 2026-12-19; round count now 56, set by linear) vs a 30-bit v0 trail; linear 2-round ≥ 19 holds at all 8 start rounds (both 2-round bounds Lean-checked at all 8 starts, 2026-12-14); 3-round linear out of reach. `4x4x4`: 10 climb iterations (seed 7, stopped for cost: about 15 minutes each): 86 → **80 rounds** (`13/13 16/18`), well short of 8x8's 64 and not pursued; no 3-round check |
| E5 | Chemistry: κ variants, a mirror κ on alternate rounds, reactions across two cells | Better per-cell weight or symmetry breaking? | needs per-cell weights in the model; after E1–E4 |
| E6 | The winner beyond 2 rounds | 3- and 4-round proven bounds (tighter than composing), every start round of a drift period, avalanche, degree, invariants | by hand |

Exit: proven 512-bit trail bounds at any round count, meeting end states 2
and 3; the round count is then twice the proven one (E0 today: 86 → 172
rounds). The climbs only lower that number. Then promote the design into
the spec, replacing the shift and MDS mix.

The loop (`/loop /hillclimb`) runs the experiments in order; the log is
`hillclimb/eco.tsv` and the findings go in `hillclimb/JOURNAL.md`.

### 3. Security beyond single trails

- [~] Differential clustering and linear hulls (2026-12-18).
      `eco kappa` gives κ's exact tables on an 8-cell ring: max DP
      2^-2.19, max |correlation| 1/2, and **12 to 99 output differences per
      input difference**, so one model trail stands for many concrete ones
      and single-trail bounds do not bound a differential (in, out) or a
      linear hull.
      **Proven, hunt-free designs, 2-round windows (κ, linear layer, κ):**
      DP(A→B) = Σ_e x(e)·y(e) and Cauchy-Schwarz give
      DP² ≤ Π_i Σ_e p(a_i→e)² · Π_j Σ_a p(a→b_j)²; likewise for the
      linear hull with fourth powers. Per active cell that is **1.486 bits
      (differential) and 1.293 bits (ELP)**, against the model's 2 and 2.
      So a hunt-free design's 2-round window of `w` model bits has
      differential probability ≤ 2^-(0.743·w) and ELP ≤ 2^-(0.647·w). For
      v0 (12 and 18 bits): ≤ 2^-8.9 and 2^-11.6. Checked on single cells
      (true 2-round DP 0.104 ≤ bound 0.125). Not covered: designs with
      hunts (the sums involve state values), and any composition of
      windows (clustering across windows is the standard open problem;
      "rounds = 2·⌈512/bits⌉" is a heuristic for differentials, not a
      theorem). A rough, unproven haircut for the 8x8 candidate: 16 → 11.9
      and 19 → 12.3 bits per 2 rounds, about 88 rounds.
      **Blocker:** the hunt-free 8x8 variant of the candidate could not be
      scored: CaDiCaL ran over 70 minutes without proving its 2-round
      bounds (XOR-only models are much harder than ones with hunts).
- [ ] Algebraic degree (division property) and integral distinguishers.
      Done (2026-12-18): `eco degree ROUNDS [DESIGN]` propagates a sound
      per-bit degree **upper bound** (XOR = max, AND = sum, capped at 511),
      for every start round; tested against exact ANF degrees on random
      14-bit subspaces. Candidate 8x8: lowest bound 3, 18, 114, then 511
      from round 4 at every start (v0: 3, 9, 27, 81, 243, 511 from round
      6). What this means: a degree-based zero-sum distinguisher cannot be
      *shown* beyond about 3 rounds with this method. It does not prove
      the true degree is high (an upper bound that saturates says nothing
      about lower degree in practice). Open: the division property (a SAT
      model of bit-based propagation) for a sound "no integral
      distinguisher" statement, and a margin over the full round count.
- [~] Rotational and invariant-subspace structure, and the role of the round
      constants (Lean, decidable per round). Done (2026-12-18): `eco
      symmetry` shows the pheromone layer commutes with all 63 cell
      translations (so a translation-invariant state would stay invariant
      without constants), and that the round constants change under every
      nonzero translation in every one of the 24 rounds, so the constants
      break that symmetry each round. Caveats: the constants repeat every
      24 rounds and the drift every 8, so the round function has period 24
      (a slide-type self-similarity; a keyless sponge gives the attacker no
      key to slide, but it is to be stated); invariant subspaces and
      rotational structure beyond translations are not checked.
- [~] Attacks on the sponge itself (2026-12-18, analysis only, no new
      proof). Rate 256, capacity 256: generic collision and (second)
      preimage resistance 2^128 and indifferentiability up to about 2^128
      queries, *if* the permutation is ideal (Bertoni et al.). Inside-out
      (start-from-the-middle) and rebound attacks reach about half the
      rounds in each direction from a good middle, so they are covered by
      the factor 2 on the round count below. Multi-block internal
      differentials: the capacity is never absorbed into, so a collision
      needs a rate-part difference to cancel across blocks; the same
      single-trail weight applies per block. None of this is proven for
      this permutation.
- [x] Set the round count (provisional, 2026-12-18; revised 2026-12-19).
      Single-trail bound for 512 bits: from the proven 2-round windows,
      differential 2·⌈512/16⌉ = 64 and linear 2·⌈512/19⌉ = 56; from the
      3-round differential bound at all 8 starts, 3·⌈512/31⌉ = 51. The
      linear figure sets it: **56 rounds**; with the plan's factor 2:
      **112 rounds** (was 64 and 128 before the 3-round bound held at
      every start). Hunts-free clustering haircut
      (rough, unproven for hunts): about 88 → 176. These are a
      single-trail figure and an estimate, **not a security claim**. The
      spec still has 24 rounds (baseline); promotion would set the count,
      extend the constants beyond the 24-entry table and regenerate the
      vectors (all three places).

Exit: the attack-class table of end state 4, in the draft.

### 4. Lean

- [ ] κ is a bijection on rings whose size is not a multiple of 6 (exercise
      6, the user's; the general proof follows Kriepke and Kyureghyan).
- [ ] P is a bijection; padding is injective; output length (exercises 4
      and 5, the user's).
- [x] κ's difference and correlation table maxima (exhaustive check):
      `lean/PheroHash/Tables.lean` (compiled evaluation, `native_decide`):
      max count 56/256, max |correlation| 128/256, and the row and column
      sums of squares and fourth powers behind the cluster-aware weights.
- [x] Check the SAT certificates of step 1 (`Certs.lean`, `checkcert`, `checkcubes`).

### 5. Protocols (Tamarin / ProVerif)

- [ ] Model a protocol that uses PheroHash (a commitment, key derivation or
      signature scheme) in Tamarin or ProVerif. These tools treat the hash
      as ideal; steps 1 to 4 are what justify that assumption.

### 6. Publish

- [x] Editor's copies of both drafts are published on GitHub Pages
      (2026-12-19) and rebuilt on every push.
- [ ] Submit draft -00 only when the "Ready to submit" conditions of the
      focus section hold (decided 2026-12-19). Then post reduced-round
      challenges and invite cryptanalysis.

### 7. Future work: beyond this machine (decided 2026-12-18)

The last compute that fits this machine (10 cores, 64 GB RAM, about 230 GB
free disk) was the 3-round differential bound at start rounds 1-7 (step 1),
finished 2026-12-19.
Everything below is deferred, with the reason it does not fit, and is listed
in the analysis draft's "Open Problems and Requests for Help":

- **3-round linear bound** (to be retried with streamed checking, focus
  section C). 2-round linear proofs were about 3.5 times the
  size of the differential ones (35 GB vs 10 GB); 3-round differential
  proofs are about 180 GB per start, so linear would exceed the free disk,
  and v0's easier 3-round linear ≥ 41 already timed out. It is the bound
  that now limits the round count: with 3-round differential ≥ 31 at every
  start, differential gives 3·⌈512/31⌉ = 51 rounds and linear (2-round,
  ≥ 19) 56. A 3-round linear bound of 29 or more would lower the count.
- **Raising the 3-round differential bound above 31.** Not useful while
  linear limits the count (above), and proof size grows with the bound.
- **4-round bounds, either kind.** Beyond 3-round cost by far.
- **Clustering and hulls with hunts; scoring the hunt-free variant.** The
  hunt-free 8x8 model ran over 70 minutes without a 2-round bound; the
  bounds with hunts need new mathematics, not only compute.
- **Division property / integral distinguishers.** Needs a new SAT model;
  its size at 512 bits is untested.
- **Rebound, inside-out and collision attacks on reduced rounds.** Needs
  cryptanalysts more than compute.
- **Verified encoder.** Proving in Lean that the CNF is the trail model
  (a Lean encoder, or a checked translation); work, not compute.

## Caveats

* Searched trail weights are **upper bounds** on the lightest trail: the
  search finds trails, it does not rule them out. v0 showed how far they can
  be from the truth. They are a sanity check only.
* A trail bound is not a bound on a differential or a hull; step 3 covers
  that gap.
* Nothing here is for real use.
