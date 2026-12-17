Do **one** unit of work on the experiments in PLAN.md ("2. Experiments:
automaton + pheromone"), then stop. Keep a tick under about 20 minutes.

1. Read PLAN.md's experiment table and the last 30 lines of
   `hillclimb/JOURNAL.md`.
2. Find the current experiment: the first of E1–E4 not marked done in the
   table. Its climb command name is in the table (`ring`, `ants`,
   `predators`, `ants+predators`, `8x8`, `4x4x4`, in that order).
3. Count drops (`drop` and `fail3`) since the last keep or base line for
   that experiment in `hillclimb/eco.tsv`, counting only lines scored with
   the 3-round filter (10 fields):
   `awk -F'\t' -v e=EXP 'NF==10 && $2==e && $1!="fail3v0" {if($1=="base" || $1=="keep" && ($3<r || $3==r && $4+$6>s)){n=0; r=$3; s=$4+$6} else n++} END{print n+0}' hillclimb/eco.tsv`
   Only a keep that improves the proven 2-round score resets the count;
   keeps won on the 3-round tie-break count as drops (they are noise-prone).
   `fail3v0` lines, judged by the earlier v0-only filter, don't count.
   - Under 40: from `rust/`, run
     `cargo run --release --example eco -- climb EXP 4 SEED`
     with SEED = the number of lines in `hillclimb/eco.tsv` (run it in the
     background if it would pass the 10-minute foreground limit, and wait for
     it).
   - User decision (2026-12-13): the climb ends with `8x8`. When it
     plateaus, mark it done, run step 5 for its best design against v0,
     report, and stop the loop (no `4x4x4`).
   - 40 or more: the experiment has plateaued. Mark it done in the table
     with its best result (rounds, diff and lin bits), and say in the
     journal what it taught us compared with E0 and the earlier
     experiments. If every one of E1–E4 is done, stop the loop and report.
4. Append one journal entry: date, experiment, what ran, how many
   candidates failed the 3-round filter, the best line
   (`rounds diff_lo/diff_hi lin_lo/lin_hi, 3-round found diff3/lin3`) and its
   design, and what is next.
5. When an experiment ends with a new best design, confirm it with a
   proven 3-round bound against v0 (`eco prove 3 diff|lin W`, cubes,
   `ECO_JOBS=10`, `ECO_KNOWN=2,<2-round lo>`) before calling it a gain.

Rules:
- The climb keeps a candidate only if it passes the 3-round filter: a
  short search (`ECO_FILTER` seconds per call) finds no 3-round trail
  lighter than the weaker of v0's and the current best's under the same
  search. Ties on the 2-round score go to heavier 3-round trails found. That filter is evidence, not a
  proof; it exists because hunts gamed the 2-round score (journal,
  2026-12-13).
- Proven numbers only. `lo` is proven; `hi` is a trail the model allows.
  Never call a searched or `hi` number a proof. Designs with drift
  (`ants`) are scored at start round 0 only; say so until E6 checks every
  start round.
- Never change the spec (draft, `rust/src/lib.rs`, `lean/PheroHash/Spec.lean`,
  the test vectors). When a design meets the exit criterion, say so and
  stop for the user.
- Don't fill in `lean/PheroHash/Exercises.lean`; it is the user's.
- Don't commit or push unless the user asks.
