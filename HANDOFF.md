**Done 2026-12-19.** Starts 1-7 all checked (`hillclimb/certs3.tsv`), so
3-round differential >= 31 holds at all 8 start rounds; the draft, PLAN.md,
JOURNAL.md and `paper/pherohash.md` are finalized (56 rounds, 112 doubled)
and `make` builds clean. Nothing below is still open; it is kept as the
record of what was asked. Not committed.

Finish everything this machine can compute for PheroHash, then finalize the
results Internet-Draft (`draft-steele-pherohash-analysis.md`). State as of
2026-12-18 16:20 CST is below; check it, it may have moved on.

## State at handoff

- Candidate: `hillclimb/candidate.txt` (E4 8x8). The climb is over.
- Proven and Lean-checked: 2-round diff >= 16 and lin >= 19 at all 8 start
  rounds (`hillclimb/certs.tsv`); 3-round diff >= 31 at start 0 (343 cubes,
  JOURNAL 2026-12-17).
- Running when handed off: `lean/certify3.sh` (started ~14:52 CST, output
  `lean/certs/certify3.out`). Start 1: 343/343 cubes UNSAT in 3025 s,
  `checkcubes` was running (expected done ~17:10 CST). Unknown whether it was
  started with starts 2-7 too.
- Deferred to future work (no compute here fits): 3-round linear, raising
  3-round diff above 31, 4-round bounds, hunt-aware clustering, division
  property, reduced-round attacks, verified encoder. See PLAN.md step 7.

## Do

1. `pgrep -fl 'certify3|eco|checkcubes'` and `tail -n +2 hillclimb/certs3.tsv`.
   If no `certify3.sh` is running and any of starts 1-7 lacks a row ending
   `343 cubes kept, 0 without a checked proof`, start the rest:
   `caffeinate -i nohup lean/certify3-rest.sh > lean/certs/certify3-rest.out 2>&1 &`
   (it waits for a running certify3.sh and skips starts already checked).
   One start at a time: each needs ~180 GB of disk, ~50 min solve, ~90 min
   check, up to ~26 GB RAM.
2. Run `make` and fix any kramdown-rfc/xml2rfc errors or warnings in
   `draft-steele-pherohash-analysis.md` (never built yet).
3. Watch progress (Monitor or a background wait; poll every ~30 min). After
   each new row in `certs3.tsv`:
   - draft: the "3-round differential >= 31 bits" row of `tab-results`
     (now "0 (1-7 in progress)") and the 3-round cost row of `tab-costs`;
   - PLAN.md step 1 "Certify the 3-round bounds" and the status table;
   - one dated entry in `hillclimb/JOURNAL.md`.
   If a start fails (any cube not UNSAT or not checked), stop and report.
4. When starts 0-7 are all checked:
   - draft: rows say "all 8"; in "Round Count" drop the "Once ... holds"
     wording: 3-round windows give 51 (diff), linear 56 sets the count,
     provisional 2 * 56 = 112; remove "(128 while ...)"; abstract and
     Comparison ("at every start round proven" -> "at every start round");
   - PLAN.md: tick the 3-round item, round count 64 -> 56 (112 doubled);
   - `paper/pherohash.md`: Sections 3, 4, 6 (round count), 7, 7a;
   - README "unfinished" note if it names the 3-round status;
   - `make` again, then report the final table to the user.

## Rules

- Never change the spec (draft-steele-pherohash.md, rust/src/lib.rs,
  lean/PheroHash/Spec.lean, test vectors) or `lean/PheroHash/Exercises.lean`.
- Proven numbers only; searched numbers are upper bounds, label them.
- Don't commit or push unless the user asks.
