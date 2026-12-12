# Hill-climb journal

Score lines read `recommended diffusion trail_rounds w1,w2,w3,w4,w5`.

## 2026-12-12: harness built

- Spec scores `12 3 5 2,18,220,419,632`. The draft's 253/768/1,030 came from
  a search that pruned dense rows; this one follows them with an exact DP
  along the ring, and finds lighter trails.
- Scoring takes about 12 s per variant. Next: run the offset climb.

## 2026-12-12: offset climb, tick 1 (seed 0, 25 candidates)

- 3 kept, 22 dropped. Best `12 3 5 2,16,228,450,660` (total 1,356 vs the
  spec's 1,291): leak row 0 `1:58`, leak row 2 `53:-15`, spread row 0 `1:42`.
- The recommended round count hasn't moved (12): diffusion (3 rounds) and the
  5-round trail target both bind. The gains are in the tiebreak only, and are
  within what a wider beam might change, so no promotion yet.
- Next: keep climbing (7 dropped since the last keep).

## 2026-12-12: offset climb, tick 2 (seed 27, 25 candidates)

- 2 kept. Best `12 3 5 2,16,249,450,655` (total 1,372): leak row 1 `3:9`,
  spread row 4 `32:23`. The 3-round trail is up to 249 (spec: 220).
- The recommended round count is still 12. 20 dropped since the last keep.
- Next: keep climbing. Watch spread row 4's offset of 32, half the ring: it
  may set up a period-2 structure that this search can't see.

## 2026-12-12: offset climb, tick 3 (seed 52, 25 candidates)

- 2 kept. Best `12 3 5 2,16,244,449,686` (total 1,397): leak row 4 `2:-1`,
  spread row 4 `14:23`. The half-ring offset of 32 from tick 2 is gone.
- The total rose but the 3-round trail fell slightly (249 → 244): the
  tiebreak trades one round count against another. If 3 rounds turn out to
  matter most, weight it in the objective.
- The recommended round count is still 12. 1 dropped since the last keep.
- Next: keep climbing.

## 2026-12-12: offset climb, tick 4 (seed 77, 25 candidates)

- **Full diffusion now takes 2 rounds instead of 3**, so the recommended
  round count fell from 12 to 10. Best `10 2 5 2,20,218,448,655`:
  leak `23:-2` (row 3), `59:-23` (row 6), `30:25` (row 7); spread `21:42`
  (row 0), `-47:30` (row 3).
- Caution: the first keep that reached 2-round diffusion had far lighter
  trails (124 bits at 3 rounds), and the objective accepted it because round
  count comes first. The climb has since recovered to 218/448/655, still
  below tick 3's 244/449/686. Recommended rounds are now bound by the trail
  target (5 rounds to 512 bits), not by diffusion.
- The diffusion metric is structural and ignores cancellation. Before
  trusting "2 rounds", check avalanche empirically (PLAN Phase 1 backward
  diffusion item; consider adding an empirical bit-flip test).
- Next: keep climbing (3 dropped since the last keep). No promotion yet.

## 2026-12-12: offset climb, tick 5 (seed 102, 25 candidates)

- 2 kept, small gains. Best `10 2 5 2,20,224,440,665` (total 1,351): spread
  row 2 `55:19`, spread row 7 `3:-14`.
- The recommended round count is still 10. 22 dropped since the last keep:
  progress is slowing.
- Next: keep climbing. At 60 dropped, move on to Phase 1 (linear trails).

## 2026-12-12: offset climb, tick 6 (seed 127, 25 candidates)

- 2 kept, marginal. Best `10 2 5 2,20,226,446,670` (total 1,364): spread
  row 2 `55:32`, spread row 5 `13:50`.
- A half-ring offset (32) is back, in spread row 2. Add to the promotion
  checklist: test for invariants of period 2 under rotation by 32.
- 8 dropped since the last keep. Gains per tick are now a few bits, well
  inside what a wider beam could change.
- Next: keep climbing.

## 2026-12-12: offset climb, tick 7 (seed 152, 25 candidates)

- 0 kept. Best unchanged at `10 2 5 2,20,226,446,670`. 33 dropped since the
  last keep.
- Next: one more climb tick probably reaches the 60-drop plateau, then the
  loop starts Phase 1 linear trails.

## 2026-12-12: offset climb, tick 8 (seed 177, 25 candidates)

- 0 kept. Best unchanged at `10 2 5 2,20,226,446,670`. 58 dropped since the
  last keep, 2 short of the plateau threshold.
- Next: one last climb tick, then Phase 1 linear trails.

## 2026-12-12: offset climb, tick 9 (seed 202, 25 candidates): plateau

- 0 kept. 83 dropped since the last keep: **the offset climb has plateaued.**
- Final best `10 2 5 2,20,226,446,670` vs the spec's `12 3 5 2,18,220,419,632`.
  The gain is the 2-round diffusion; the trail weights moved by only a few
  percent.
- Next tick: Phase 1, linear trails (LAT beam search folded into the score).

## 2026-12-12: Phase 1, linear trails

- Added a linear-trail beam search (`Searcher::lin_trails`): it runs
  backwards through the transpose of the linear layer (`Params::linear_t`,
  tested against `<u, Lx> = <L^T u, x>`), with exact κ correlations from
  Walsh transforms for narrow windows and signed transfer-matrix DPs for wide
  and dense rows (tested against the exact transform). The score now
  requires both trail kinds to reach 512 bits; tsv lines gain a `lin_weights`
  column. Four searches run on four threads: about 7.5 s per score.
- Rescored under the new scoring:
  - spec `12 3 5 diff 2,18,220,419,632 lin 2,15,258,526,765`
  - best `10 2 5 diff 2,20,226,446,670 lin 2,15,247,520,776`
- Linear trails reach 512 bits at 4 rounds, so differential trails still bind.
- Bug fixed on the way: the ring DP needs a beam of 64, not 16, for
  linear masks (narrower beams dropped the best mask).
- Old log moved to `log-v1-diff-only.tsv` (not comparable). The fresh log
  restarts the plateau counter, so the next ticks re-climb offsets under the
  combined objective, starting from best.txt.
- Next: offset climb under the new score; after it plateaus, Phase 1
  backward diffusion and the avalanche test.

## 2026-12-12: offset climb under the combined score, tick 1 (seed 0)

- **Bug found:** a candidate (leak row 2 `53:-62`) killed the linear search at
  4 and 5 rounds (every child pruned, so the weight reads `inf`), and the
  climber kept it as "infinitely secure". Fixed in `score`: a failed round now
  reports the previous round's weight (the lightest r-round trail is never
  lighter than the lightest (r-1)-round one), so a variant that breaks the
  search extrapolates to many rounds and loses. The bogus line is marked
  `void` in log.tsv and best.txt reverted to the last valid keep.
- Best `10 2 5 diff 2,20,220,441,656 lin 2,15,253,565,828` (leak row 2
  `53:-33`).
- Open question: *why* did the linear search die for that variant? Probably
  dense masks where the ring DP's beam only keeps prefixes whose final
  correlation is 0. Worth a look when doing the robustness check (Phase 1).
- Next: keep climbing.

## 2026-12-12: combined-score climb, tick 2 (seed 27)

- 0 kept. Best unchanged at `10 2 5 diff 2,20,220,441,656 lin 2,15,253,565,828`.
  46 dropped since the last keep (counting the void line).
- Next: one more tick likely reaches the plateau; then Phase 1 backward
  diffusion plus the avalanche test.

## 2026-12-12: combined-score climb, tick 3 (seed 52): plateau

- 0 kept. 71 dropped since the last keep: plateau under the combined score.
- Final best `10 2 5 diff 2,20,220,441,656 lin 2,15,253,565,828`.
- Next tick: Phase 1, backward diffusion plus an empirical avalanche test
  (this also checks the structural "2 rounds").

## 2026-12-12: Phase 1, backward diffusion and avalanche

- Added `diffusion_rounds_inv` (structural, through P⁻¹), `avalanche_rounds`
  (forward SAC, 256 samples, every frequency in [0.25, 0.75]) and
  `inverse_dependence_rounds` (backward, 32 samples, every pair flips
  sometimes but not always). `Params::round` and `round_inv` are tested
  against the spec round. `diffusion` is now the worst of the four; tsv lines
  gain a `diffusion_parts` column (fwd/bwd/sac/bdep). About 10 s per score.
- **The 2-round diffusion was an artefact of the structural measure.**
  Rescored:
  - spec `12 3 [3/2/3/3] diff 2,18,220,419,632 lin 2,15,258,526,765`
  - best `12 3 [2/2/3/3] diff 2,20,220,441,656 lin 2,15,253,565,828`
  Both need 3 rounds for avalanche, so the best variant's advantage over the
  spec shrinks to heavier 4- and 5-round trails, which the search does not
  bound. Nothing worth promoting.
- Lesson for the climb: the first scoring rewarded a structural upper bound
  and the climb exploited it. Avalanche is now in the score, which closes
  that gap.
- Old log moved to `log-v2-diff-lin.tsv`.
- Next: a new climb under the full score. After it plateaus, the Phase 1
  robustness check (4× beam on the top variants), which may also explain
  the linear-search failure from earlier.

## 2026-12-12: full-score climb, tick 1 (seed 3000)

- Seeds for this climb are offset by 3000 so they don't replay the mutation
  sequences of the earlier logs.
- 0 kept. Best unchanged at `12 3 2/2/3/3 5 diff 2,20,220,441,656 lin 2,15,253,565,828`.
- Diffusion (3 → 6 rounds doubled, ×2 margin = 12) now binds rather than
  trails (5 → 10). The only way to fewer rounds by offsets alone is 2-round
  forward avalanche. No candidate here reached it.
- Next: keep climbing to the plateau.

## 2026-12-12: full-score climb, tick 2 (seed 3027)

- 0 kept. 51 dropped since the start of this climb. Every candidate needed 3
  rounds for avalanche.
- Next: one more tick reaches the plateau; then the Phase 1 robustness check.

## 2026-12-12: full-score climb, tick 3 (seed 3052): plateau

- 0 kept; 76 dropped, none better. Plateau under the full score. All 75
  candidates needed 3 rounds for forward avalanche, so offsets alone look
  unable to reach 2. Gaining a round count will take a structural change
  (Phase 2).
- Next tick: Phase 1 robustness check (4× beam on spec and best).

## 2026-12-12: Phase 1, robustness check: the climb overfit

- Added `PHERO_BEAM` to the score example. Rescored the spec and every kept
  variant at beam 200 and 800 (differential weights at 3/4/5 rounds):

  | Variant | beam 200 | beam 800 |
  |---|---|---|
  | spec | 220/419/632 | 136/306/549 |
  | v1 early keep | 228/450/660 | 133/298/551 |
  | v1 final best | 226/446/670 | 80/237/488 |
  | v2 best (combined) | 220/441/656 | 80/268/510 |
  | v2 void (broke the lin search) | 228/414/642 | 80/262/496 |

  At beam 800 the climbed variants are *worse* than the spec: their 5-round
  trails fall below 512 bits. The climb found the beam-200 search's blind
  spots, not better designs. (The void variant's linear search also recovers
  at beam 800: 255/503/749, so that failure was beam starvation too.)
- The spec at beam 3,200: differential 2/18/111/279/520, linear
  2/15/247/517/754 (124 s). Still falling, so the beam search does not
  converge. The draft's 253/768/1,030 are far too high.
- Actions: default beam raised to 800 (about 33 s per score); best.txt reset
  to the spec; log moved to `log-v3-full.tsv`.
- **Recommendation: stop hill-climbing against beam search.** Next should be
  Phase 3's exact SAT/MILP bound for 2 and 3 rounds, which turns the
  objective into something that can't be gamed. Paused the loop for the
  user to decide.

## 2026-12-12: new strategy: proven bounds by SAT

- Goal: replace the beam-search score with a *proven* lower bound that the
  climb can't game. Added `rust/src/bounds.rs` and `examples/bound.rs`: a
  relaxed bit-level model of differential trails (exact linear layer; κ
  relaxed to "active in iff active out" plus locality along rows), with
  units worth at least 2.19 bits (active column) or 1.68 bits (an active row
  cell whose 7 left neighbours are inactive, so the windows are independent).
  CaDiCaL (bundled with the Lean toolchain) minimises the unit count;
  UNSAT at k means every trail has more than k units.
- Results for the spec:
  - 1 round: column ≥ 1 unit (1.7 bits); row ≥ 0 units (a dense row with
    no 7-cell gap counts nothing: a hole in the model).
  - 2 rounds from a column round: ≥ 3 units = **5.0 bits proven** (14 s).
  - 2 rounds from a row round, and 3 rounds: no answer within 5 to 7
    minutes.
- Per-cell bounds for shorter left gaps (for filling the dense-row hole):
  gap 1: 1.0 bit, gap 2: 1.19, gap 3: 1.30, gap 4: 1.68.
- **Conclusion:** with this round structure, provable bounds are tiny (5 bits
  per 2 rounds proven, against 512 needed) and the SAT model doesn't scale
  past 2 rounds. Hill-climbing offsets against it would be slow and would
  never approach the goal. This is a design problem, not a tuning problem:
  κ's per-cell bound is small (about 1.7 to 2.2 bits) and the linear layer
  has no proven branch number. Paused for the user to choose a redesign
  direction.

## 2026-12-12: wide-trail redesign: proven bounds reach 512 bits

- User chose the wide-trail redesign. Added `Params::columns_only` (κ on the
  columns every round) and `Params::mds` (`rust/src/wide.rs`): shift (byte
  (g, i) → group g+i, like ShiftRows) then the Whirlpool circulant
  `cir(1,1,4,1,8,5,2,9)` over GF(2^8)/0x11D on each group of 8 columns.
  Tests check that the circulant is MDS (all 12,870 square submatrices
  nonsingular, so branch number 9) and that the matrix forms of the layer,
  its transpose and its inverse agree with a byte-level reference.
- SAT on the old rotation layer with columns-only κ: only ≥ 6 active
  columns in 2 rounds (13 bits, 63 s); its linear 2-round run timed out.
  That's why the layer had to change.
- **Proven** by the wide-trail theorem (≥ 9 active columns in 2 rounds, ≥ 81
  in 4) with κ's per-column bounds (2.19 bits differential, 2 bits linear):
  - differential trails ≥ 512 bits by **12 rounds** (243 active → 533 bits)
  - linear trails ≥ 512 bits by **16 rounds** (324 active → 648 bits)
  So 24 rounds leaves a 1.5× margin over a proven trail-level bound.
- Empirical check of `leak=... kappa=columns layer=mds` at beam 200: diffusion
  3 (fwd/bwd structural 2/2, avalanche 3, bwd dependence 3); lightest trails
  found: differential 2/22/162/410/655, linear 2/20/161/390/630. All lie above
  the proven floors (2 rounds ≥ 19.7 / 18 bits, 4 rounds ≥ 177.6 / 162), as
  they must.
- Caveats: trail bounds aren't the whole story (clustering into
  differentials and hulls, algebraic, rotational/slide; round constants still
  matter). The layer costs more per round than leak+spread.
- Next (for the user): decide whether to promote the wide-trail design into
  the spec. A new climb would target cost (cheaper MDS or near-MDS layers
  with proven branch numbers), since security is now fixed by the theorem.

## 2026-12-12: wide-trail design promoted to the spec

- User approved. The draft, `rust/src/lib.rs` (row-level shift and mix: lane
  rotations and GF(2^8) xtime on bit planes), `lean/PheroHash/Spec.lean`
  (byte-level shift and mix) and all three vector sets are updated. Lean's
  `native_decide` vectors agree with Rust, and Rust's bitsliced layer agrees
  with `wide::layer_ref` and with the matrix form.
- v0 is archived in `archive/v0/` and stays available as `Params::v0()`;
  `Params::default()` is now the wide-trail spec, and best.txt holds it.
- Recreated `lib/.venv` (its uv Python 3.13.1 had been removed) to build the
  draft.
- Next: a cost climb (cheaper mixing layers with proven branch numbers).
