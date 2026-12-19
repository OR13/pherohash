# Experiment journal

Scores are proven 2-round trail weights in bits (differential, linear) from
`examples/eco.rs`, and the rounds they imply for a proven 512-bit bound.

## 2026-12-12: E0 baseline

v0's layer (κ across cells, leak, spread on a 64-cell ring), start round 0:

- Differential: exactly 12 bits over 2 rounds (6 active cells), 1 s.
- Linear: at least 15 bits proven in 60 s per solver call; at 300 s the
  minimum is exactly 20 bits (10 cells).
- Rounds for a proven 512-bit bound: 86 (differential sets it).

For comparison, the AES-style baseline in the spec proves 9 cells (≥ 18
bits) over 2 rounds and 81 cells over 4.

Next: E1, climbing the ring routing.

## 2026-12-12: E1 ring routing, ticks 1–2

24 candidates (single diffusion pass, ring), all dropped. No candidate beats
v0's exact 12 differential bits per 2 rounds; others score 10 or 8. Best is
still v0: `86 12/12 16/20` (linear lo is limited by the 60 s solver
timeout; the exact value is 20). Some candidates prove exactly 16 linear
bits, worse than v0's 20.

Reading so far: with one leak pass and one spread, a single active cell
reaches at most about 5 cells in the next round whatever the offsets, so
12 bits looks like the ceiling of this space. Next: continue to 40 drops,
then E2 (moving ants).

(The multi-pass experiment was dropped: its SAT models are beyond CaDiCaL.)

## 2026-12-12: E1 done (plateau), E2 starts

40 candidates in a row dropped. Routing alone (offsets, link counts, which
chemical leaks into which) never beats 12 proven differential bits per 2
rounds on the ring; v0 stays best at `86 12/12 16/20`. A single-pass layer
lets one active cell reach only about 5 cells in the next round, whatever
the offsets.

Next: E2, moving ants (offsets that shift each round). Scores use start
round 0 only until E6 checks every start round of the drift period.

## 2026-12-12: E2 paused, E3 starts

16 ant candidates, none above 12 differential bits. That is expected in
hindsight: a 2-round window holds only one pheromone layer, so offsets that
change from round to round cannot affect its score. Moving ants can only
help trails of 3 or more rounds, whose SAT models are much slower (v0's
3-round run took over 10 minutes without finishing). E2 is paused until E6
scores 3-round windows.

Next: E3, predators. Their ANDs cost the attacker inside a single layer,
so the 2-round score can see them.

## 2026-12-12: E3 predators, first gains

First improvement of any experiment. Three hunts (prey ^= mv(pred) &
!mv(other) between cells) raise the proven 2-round differential bound from
12 to 15 bits (trail of 17 found), linear ≥ 15 (trail of 18):
`70 15/17 15/18`, so **70 rounds** for a proven 512-bit bound (140 with
the 2× margin), down from 86. Design:

    geo=64 jump=6 leak=-1,3;-3,7;-7,15;-15,2;-2,5;-5,11;-11,25;-23,1
    spread=v0's hunt=6/7/13/0/-27;0/1/-17/2/4;5/6/12/7/22

Caveats: linear lo is limited by the 60 s timeout; the gain comes partly
from the AND costs (1 bit each, differential), which the model now counts.
Next: continue E3 (up to 4 hunts).

## 2026-12-12: E3, diff 16; the linear timeout now limits the score

Best: `70 16/17 15/18` (an extra spread link on chemicals 0 and 6). The
differential bound alone would give 64 rounds, but the linear lower bound is
stuck at 15 because the solver hits its 60 s limit, not because a lighter
linear trail exists (the lightest found is 18). Raising the per-call timeout
to 180 s for the following ticks.

## 2026-12-12: E3, 62 rounds

With 180 s per solver call: `62 18/18 17/18`. Differential exactly 18 bits
per 2 rounds, linear at least 17 (trail of 18): **62 rounds** for a proven
512-bit bound (124 with the margin). Four hunts now. Note: leak step 2 lists
move -7 twice, which cancels (the leak is then just move 15); harmless but
the checker should reject duplicate leak moves. Next: continue E3.

## 2026-12-12: E3, 58 rounds

`58 18/18 18/18`: differential and linear both exactly 18 bits per 2 rounds
(lo = hi), so **58 rounds** for a proven 512-bit bound (116 with the
margin). Change: a third leak link on chemical 7 and a 4-link spread on
chemical 1. Next: continue E3 to plateau, then `ants+predators` and E4.

## 2026-12-12: E3, no change

12 more candidates dropped (20 in a row). Best stays `58 18/18 18/18`.
Next: continue to the 40-drop plateau, then prove the best design's 3-round
bound against v0 to check the 2-round gains carry over.

## 2026-12-12: E3, no change

32 drops in a row; best stays `58 18/18 18/18`. One more tick to the plateau.

## 2026-12-12: E3 predators done (plateau); 3-round check starts

40 drops in a row. Best: `58 18/18 18/18`, four hunts, the first experiment
to raise a proven number (86 → 58 rounds). Before more 2-round climbing,
checking that the gain is real beyond the 2-round window: proving the
3-round bound for the E3 best and for v0 (differential and linear,
600 s per solver call). If the E3 design is clearly ahead at 3 rounds, the
2-round climb is trustworthy; if not, score on 3-round windows from now on.

## 2026-12-12: 3-round check: inconclusive, keep 2-round scoring

| design | diff proven | diff trail | lin proven | lin trail |
|---|---|---|---|---|
| v0 | ≥ 23 | 30 | ≥ 22 | 104 |
| E3 best | ≥ 23 | 43 | ≥ 22 | 62 |

At 600 s per solver call (~45 min per design) both proven floors stop at
the same place, so the 3-round SAT cannot tell the designs apart. The
found trails are upper bounds and disagree (E3 better on differential,
v0's linear trail is a poor first find), so they settle nothing. The
2-round gain is not disproved; it is the only proven score cheap enough to
climb on. Decision: keep 2-round scoring and go on to E4 (geometry).
E2 (drift) stays paused until proofs get faster (LRAT / better encoding).

Next: `climb 8x8`.

## 2026-12-12: faster 3-round proofs; E3 differential gain confirmed

Climbing paused (user) until 3-round proofs can separate E3 from v0.
`src/eco.rs` gained two speedups, both sound:

- Known windows (Matsui's bounding as clauses): the proven 2-round bound
  caps the weight before and after each round. Sound because no step of
  the relaxed model turns a nonzero state into zero, so every window
  starts active.
- Cubes: one SAT call per vector of active-cell counts per round (each
  trail is in the cube of its own counts), cubes the 2-round bound rules
  out skipped, 10 at a time.

E3, 3 rounds, differential, "≥ 29 bits": 1 call 1355 s; known windows
only: 224 s for ≥ 27 where the plain call timed out at 1800 s; cubes:
173 s. **E3 ≥ 31 proven in 896 s.** v0 has a 3-round model trail of 30
bits, so at 3 rounds E3 is strictly stronger on differential trails.
Linear next.

## 2026-12-13: 3-round linear: not separated yet, may favour v0

Linear, 3 rounds (cubes, known 2-round windows): v0 ≥ 31 proven (3370 s),
E3 ≥ 31 proven (5535 s). Model trails found: E3 62, v0 104. Searches for
a v0 trail lighter than 104 found none (single call 900 s; cubes under 61
lightest-first 76 min; under 104 heaviest-first, all large cubes time
out). If v0's 3-round linear minimum exceeds 62, E3 is *weaker* on linear
at 3 rounds: the relaxed hunt lets the attacker stop a mask from
spreading for 2 bits, which a 2-round window cannot show. Running v0
≥ 41 (cubes, 10 jobs).

## 2026-12-13: 3-round verdict on E3: differential yes, linear no (evidence)

| 3 rounds | v0 proven | v0 lightest found | E3 proven | E3 lightest found |
|---|---|---|---|---|
| differential | ≥ 23 | 30 | **≥ 31** | 43 |
| linear | ≥ 31 | 110 (exact for middle rounds of ≤ 2 cells) | ≥ 31 | **62** |

- Differential: confirmed. E3 is proven above a real v0 trail.
- Linear: not confirmed, and the evidence points the other way. v0 has
  no hunts, so its 3-round linear trail is fixed by the middle round;
  exhaustive search over middles of 1-2 cells gives 110-114 bits, and no
  solver run found any v0 trail under 104. E3 has a 62-bit trail. Not
  proven: proving v0 ≥ 63 failed (the full cube proof for ≥ 41 hit
  1-hour cube timeouts; splitting into one-layer bounds F(s) + G(s) was
  too loose for middle sizes 3-23).
- Why: in the linear relaxation, a hunt lets a mask stop at the AND for
  2 bits instead of spreading through the linear layer. A 2-round window
  holds one layer, so it rewards that; 3 rounds expose it.

Tools added (eco.rs / examples/eco.rs): known-window pruning,
per-round cubes (`prove`, ECO_JOBS, ECO_KNOWN, ECO_ORDER=heavy),
`windows`, and for hunt-free designs `lin3` (exact middle search) and
`lin3bound`/`lin3prove` (one-layer split). Tests: 14 lib tests pass.

Decision for the user: the 86 → 58 headline is a 2-round artifact for
linear trails. Don't continue E4 on 2-round scoring.

## 2026-12-13: 3-round filter in the climb; predators restart

Climb now keeps a candidate only if a short 3-round search (30 s per
call) finds no trail lighter than v0's: reference v0 = 34 diff / 122 lin
(2-round proven 12 / 18). Check: E3 best scores 56 diff / 66 lin, so it
fails on linear, as the 3-round analysis said. Log lines now have 10
fields (diff3, lin3); `fail3` marks filtered candidates; old 8-field
lines are ignored as starting points. E3 predators restarts from v0
under the filter.

## 2026-12-13: E3 predators (filtered), tick 1, no change

16 candidates, 6 failed the 3-round filter (linear trails of 72-118 bits
found, v0 122), 10 passed but none raised the 2-round score. Best stays
v0: `86 12/12 18/20`, 3-round found 34/122. Next: keep climbing to 40.

## 2026-12-13: E3 predators (filtered), tick 2, no change

32 drops in a row since the filter (about half `fail3`). No passing
candidate raises the 2-round differential bound above v0's 12; the ones
that change it fail the filter or drop to 10. Best stays v0
`86 12/12 18/20`, 3-round found 34/122. One more tick to the plateau.

## 2026-12-13: E3 predators done (filtered): no gain

48 candidates under the 3-round filter, 21 failed it, none beat v0
(`86 12/12 18/20`, 3-round found 34/122). Lesson against E0-E2: random
hunts either leave the proven 2-round bound alone or raise it by letting
linear trails stop at the AND, which the 3-round search catches; the
first pass's 86 → 58 was that artifact. Predators as mutated here are
not a gain. Next: E4 geometry, `climb 8x8`, under the filter.

## 2026-12-13: E4 8x8 tick 1; filter made relative

The random 8x8 start is far below v0 (`128 8/8 8/8`, 3-round found
14/14), so all 16 candidates failed a filter pinned to v0 (relabelled
`fail3v0`, not counted as drops). The filter is now relative: no lighter
3-round trail than the weaker of v0 and the current best, so a weak start
can climb without getting worse at 3 rounds, and a climb from v0 still
cannot trade 3-round strength away. Ties on the 2-round score now go to
heavier 3-round trails found (evidence only). Next: `climb 8x8` again.

## 2026-12-13: E4 8x8 tick 2: climbing (128 → 104)

Relative filter works: 3 keeps. Best `104 10/10 14/14`, 3-round found
76/116 (v0: `86 12/12 18/20`, 34/122). Still below v0 on the proven
2-round score. The best has a drift (row 4 leak, `ldrift -1.3`), so it is
scored at start round 0 only. Next: keep climbing.

## 2026-12-13: E4 8x8 tick 3, no 2-round change

Best stays `104 10/10 14/14`; two keeps were 3-round tie-breaks only
(lin found 116 → 124 → 152), which are search noise. Plateau count now
resets only on a 2-round improvement (19 since the last). Next: climb on.

## 2026-12-13: E4 8x8 tick 4, no 2-round change

Best stays `104 10/10 14/14` (two more tie-break keeps). 34 without a
2-round gain; one more tick to the plateau.

## 2026-12-13: E4 8x8 tick 5: 104 → 94

Best `94 11/11 18/20`, 3-round found 88/238 (v0 `86 12/12 18/20`,
34/122): heavier 3-round trails found than v0 on both kinds, evidence
only. Three hunts and drifts on rows 0, 4, 5 (leak) and 0, 4 (spread),
so scored at start round 0 only. Plateau count reset. Next: climb on;
when it plateaus, prove its 3-round bounds against v0.

## 2026-12-13: E4 8x8 tick 6, no 2-round change

Best stays `94 11/11 18/20` (tie-break keeps only; 3-round found 78/270).
31 without a 2-round gain.

## 2026-12-13: E4 8x8 tick 7: 94 → 86 (ties v0)

Best `86 12/12 12/12`, 3-round found 78/212 (v0 `86 12/12 18/20`,
34/122). Same round count as v0; the linear 2-round bound fell to 12 but
rounds are set by the weaker kind. Drift: start round 0 only. Next:
climb on.

## 2026-12-13: E4 8x8 tick 8, no 2-round change

Best stays `86 12/12 12/12` (tie-break keeps; 3-round found 78/278). 16
without a 2-round gain.

## 2026-12-13: E4 8x8 tick 9: lin 12 → 16

Best `86 12/12 16/16`, 3-round found 58/150. Still 86 rounds (the
differential 12 bits set it). Count reset. Next: climb on.

## 2026-12-13: E4 8x8 tick 10, no 2-round change

Best stays `86 12/12 16/16` (tie-break keeps; 3-round found 58/228). 28
without a 2-round gain.

## 2026-12-13: E4 8x8 tick 11: 86 → 70 (beats v0)

Best `70 15/15 18/22`, 3-round found 62/254 (v0 `86 12/12 18/20`,
34/122). First design to beat v0 on the proven 2-round score while
passing the 3-round filter. Drift: start round 0 only. Not yet a gain:
needs the proven 3-round check against v0 when 8x8 plateaus. Asked the
user whether to stop climbing after that and move to PLAN steps 3-4.

## 2026-12-13: E4 8x8 tick 12: 70 → 64

Best `64 16/16 19/22`, 3-round found 66/238 (v0 `86 12/12 18/20`,
34/122). Drift: start round 0 only. Still climbing; count reset.

## 2026-12-13: E4 8x8 tick 13, no change

Best stays `64 16/16 19/22`, 3-round found 66/238. 16 without a 2-round
gain.

## 2026-12-13: user: stop climbing after 8x8 and its 3-round check

Plan after E4 8x8: proven 3-round check of its best against v0, pick a
candidate, stop the climb, then PLAN steps 3-4. Started step 4 meanwhile:
LRAT certificates checked by Lean's verified checker (`checkcert`). First
certificate: v0 2-round differential ≥ 12, checked.

## 2026-12-13: E4 8x8 tick 14, no 2-round change

Best stays `64 16/16 19/22`, 3-round found 72/242. 32 without a 2-round
gain; one more tick to the plateau.

## 2026-12-13: E4 8x8 done (plateau); checks before any claim

44 without a 2-round gain; last tick stopped early. Best:
`64 16/16 19/22`, 3-round found 66/238, four hunts, drifts on 3 leak and
6 spread rows (period 8). Its 2-round numbers are start-round-0 only, and
the 3-round pruning assumes the 2-round bound holds at every start, so
first: 2-round bounds over all 8 starts (`windows 2`), then the 3-round
differential check against v0 (≥ 31). Climb ends here (user decision).

## 2026-12-13: 8x8 best checked; climb ended

8x8 best (`64 16/16 19/22` at start round 0, four hunts, period 8):

- 2-round differential over all 8 start rounds: ≥ 16, exact (trail 16).
  The start-0 number holds at every start.
- 3-round differential, start round 0, cubes with known 2-round 16:
  **≥ 31 proven** (3342 s). v0 has a 30-bit trail, so the 8x8 design
  beats v0 on 3-round differential trails (start 0).
- 2-round linear over all starts: still running at report time.
- 3-round linear: not attempted. Its lightest trail found is 238 bits and
  v0's 122, far beyond what the cube proof reaches (v0 ≥ 41 timed out).

Unlike E3, nothing found so far says the 8x8 gain is a 2-round artifact:
its 3-round search finds heavier trails than v0 on both kinds, and the
differential advantage is proven. Candidate for step 3: the 8x8 best,
v0 as the fallback. Climb ended (user decision).

Addendum: 2-round linear over all 8 start rounds: ≥ 19 proven (trail 22),
9455 s. So `64 16/16 19/22` holds at every start round.

## 2026-12-14: candidate's 2-round bounds Lean-checked at every start round

Candidate fixed in `hillclimb/candidate.txt` (E4 8x8 best, design sha256
prefix 50dc24256ab5c152, period 8); scoring assumptions unchanged.
`certify` and `eco cert` take a start round (`ECO_START`); `eco cnf`
prints the CNF without solving and `eco period` the start rounds.
`lean/certify.sh` regenerates, solves (CaDiCaL LRAT) and checks
(`checkcert`, Lean's `verifyCert`) one certificate per start round and
appends to a manifest; results in `hillclimb/certs.tsv`.

First the smallest case: differential ≥ 16, start 0 (90 s solve, 1.85 GB
proof, 61 s check, 6.7 GB RAM). Then all of it: **differential ≥ 16 and
linear ≥ 19 checked at all 8 start rounds** (16 certificates; linear proofs
3.4-6.8 GB each, 35 GB total). Regenerated CNFs hash the same as the
checked ones.

What this does not cover: the encoder (CNF = model) and the model's
relaxation are trusted Rust; the 3-round differential ≥ 31 is still
solver-only; 64 rounds is arithmetic over single-trail bounds, not a
security claim. Next: 3-round cube certificates need the coverage argument
in Lean (blocker), then PLAN step 3.

## 2026-12-17: per-cube certificates and a Lean coverage check

`cube_list`/`cube_pruned` factored out of `at_least_cubes`; `eco cubes`
writes a CNF and LRAT proof per cube; `lake exe checkcubes N K TWO DIR`
re-enumerates the count vectors in Lean, applies the pruning rule and
checks every kept cube's proof. v0 3-round differential ≥ 23: 125 cubes,
all checked; deleting one proof, or asking for K=24, is rejected. Lean's
count (125) matches Rust's. The 8x8 ≥ 31 case is not run (size unknown).
Trusted: cube encoding in the CNF, and the prose pruning argument.

Addendum 2026-12-17: 8x8 candidate, 3-round differential ≥ 31 (start 0,
ECO_KNOWN=2,16): 343 cubes, all UNSAT (2690 s, 6 jobs, 172 GB LRAT) and all
accepted by `checkcubes` (5244 s, 26 GB RSS). Proofs deleted afterwards;
regenerate with `eco cubes`. Not covered: the other 7 start rounds, 3-round
linear, and the trusted cube encoding and pruning argument.

## 2026-12-18: algebraic degree upper bounds (PLAN step 3, first item)

`Design::degree_round`/`degree_bounds` and `eco degree`: sound per-bit
upper bounds. 8x8 candidate: 3, 18, 114, 511 (every start round); v0: 3, 9,
27, 81, 243, 511. Saturation at round 4 means this cheap method gives no
degree-based distinguisher beyond 3 rounds; it is not evidence of high true
degree. Next: division property by SAT, or clustering and hulls.

## 2026-12-18: κ tables (clustering, first facts)

`eco kappa`: max DP 2^-2.193, max |corr| 2^-1, 12-99 outputs per input
difference, max Σp² 0.123 per cell. Single-trail bounds do not bound
differentials or hulls; a sum over the lightest activity patterns is the
next step and is not done.

## 2026-12-18: cluster-aware 2-round weights; hunt-free 8x8 not scorable

Cauchy-Schwarz over κ's exact tables: per active cell 1.486 bits
(differential) and 1.293 bits (ELP) for a hunt-free 2-round window
(κ, linear layer, κ). v0: ≤ 2^-8.9 / 2^-11.6. Hunts excluded; composition
over windows is a heuristic. Scoring the 8x8 candidate without its hunts
did not finish in 70+ minutes (killed): the proof tool, not the design, is
the limit. 4x4x4 climb (60 iterations, seed 7) running: 86 → 80 so far.

## 2026-12-18: E4 4x4x4 stopped

10 iterations from the v0 start: 86 → 80 rounds (`13/13 16/18`), about 15
minutes each; 8x8 reached 64 by this point in cost. Stopped; 8x8 stays the
candidate. The climb is over.

## 2026-12-18: 3-round differential >= 31 at start round 1

`lean/certify3.sh`: 343/343 cubes UNSAT in 3026 s, `checkcubes` accepted
all 343 in 5840 s (`hillclimb/certs3.tsv`). Start rounds 0 and 1 are now
Lean-checked; 2-7 are running, one at a time.

## 2026-12-18: 3-round differential >= 31 at start round 2

343/343 cubes UNSAT in 3340 s, all 343 accepted by `checkcubes` in 6239 s.
Start rounds 0-2 are Lean-checked; 3-7 are running.

## 2026-12-18: 3-round differential >= 31 at start round 3

343/343 cubes UNSAT in 3199 s, all 343 accepted by `checkcubes` in 6219 s.
Start rounds 0-3 are Lean-checked; 4-7 are running.

## 2026-12-19: 3-round differential >= 31 at start round 4

343/343 cubes UNSAT in 2692 s, all 343 accepted by `checkcubes` in 5474 s.
Start rounds 0-4 are Lean-checked; 5-7 are running.

## 2026-12-19: 3-round differential >= 31 at start round 5

343/343 cubes UNSAT in 2368 s, all 343 accepted by `checkcubes` in 4680 s.
Start rounds 0-5 are Lean-checked; 6-7 are running.

## 2026-12-19: 3-round differential >= 31 at start round 6

343/343 cubes UNSAT in 2682 s, all 343 accepted by `checkcubes` in 5576 s.
Start rounds 0-6 are Lean-checked; 7 is running.

## 2026-12-19: 3-round differential >= 31 at every start round

Start round 7: 343/343 cubes UNSAT in 2977 s (183 GB of proofs), all 343
accepted by `checkcubes` in 5617 s. With start 0 (2026-12-17) and starts
1-6, the bound is Lean-checked at all 8 start rounds: 8 x 343 cubes, about
19 hours of solving and checking in all. Differential trails now need
3 * ceil(512/31) = 51 rounds for 512 bits, so the 2-round linear bound
(>= 19, 56 rounds) sets the provisional count: 56, doubled 112 (was 64 and
128). Single trails only; not a security claim. This was the last compute
that fits this machine (PLAN step 7).

## 2026-12-19: one small algorithm

The project now has a single algorithm, specified small so it can be proven:
a 4x4 torus of 16 cells, 8 chemicals, 128-bit state. The AES-style baseline,
the wide-trail code, the separate analysis draft, the paper and the Lean
exercises were removed; the 8x8 design is parked as
`designs/scaleup-8x8.txt` with its certificates.

`eco.rs` now handles 16-cell geometries. `eco climb 4x4` (seed 1, 11 steps
before it plateaued, about 5 minutes a step with other jobs running):
random start 26 rounds -> **22 rounds** for a 128-bit single-trail bound,
2-round bounds diff 15 (exact), lin 12 (exact). Lean-checked at all 4 start
rounds in seconds (10-46 MB of proof each, against 1-2 GB at 8x8).
3-round differential: exactly 26 at start 0 (7 minutes to find, 53 s to
certify with the 2-round bound as a cap).

Round count 44 = 2 * 22. Rate 8 bytes, capacity 64 bits: at most 32-bit
collision resistance, by design.

3-round differential >= 26 then Lean-checked at all 4 start rounds
(44-85 s to solve, 20-31 s to check, 0.6-0.8 GB of proof each).

## 2026-12-19: 3-round linear >= 26, all starts; one argument

`eco windows 3 lin`: exactly 26 at start 0 (23 minutes to find). With the
2-round bound as a cap, each start round certifies in 64-118 s and checks
in Lean in 29-43 s (0.8-1.3 GB of proof). So every differential and every
linear trail over 3 rounds weighs at least 26 bits, at all 4 start rounds.
By the 3-round rule 15 rounds reach 128 bits (30 doubled); the round count
stays 44 as margin (user's decision). The draft now leads with this one
statement.
