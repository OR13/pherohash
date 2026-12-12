Do **one** unit of work on the experiments in PLAN.md ("2. Experiments:
automaton + pheromone"), then stop. Keep a tick under about 20 minutes.

1. Read PLAN.md's experiment table and the last 30 lines of
   `hillclimb/JOURNAL.md`.
2. Find the current experiment: the first of E1–E4 not marked done in the
   table. Its climb command name is in the table (`ring`, `ants`,
   `predators`, `ants+predators`, `8x8`, `4x4x4`, in that order).
3. Count drops since the last keep or base line for that experiment in
   `hillclimb/eco.tsv`:
   `awk -F'\t' -v e=EXP 'NR>1 && $2==e {n=($1=="drop")?n+1:0} END{print n+0}' hillclimb/eco.tsv`
   - Under 40: from `rust/`, run
     `cargo run --release --example eco -- climb EXP 4 SEED`
     with SEED = the number of lines in `hillclimb/eco.tsv` (run it in the
     background if it would pass the 10-minute foreground limit, and wait for
     it).
   - 40 or more: the experiment has plateaued. Mark it done in the table
     with its best result (rounds, diff and lin bits), and say in the
     journal what it taught us compared with E0 and the earlier
     experiments. If every one of E1–E4 is done, stop the loop and report.
4. Append one journal entry: date, experiment, what ran, the best line
   (`rounds diff_lo/diff_hi lin_lo/lin_hi`) and its design, and what is next.

Rules:
- Proven numbers only. `lo` is proven; `hi` is a trail the model allows.
  Never call a searched or `hi` number a proof. Designs with drift
  (`ants`) are scored at start round 0 only; say so until E6 checks every
  start round.
- Never change the spec (draft, `rust/src/lib.rs`, `lean/PheroHash/Spec.lean`,
  the test vectors). When a design meets the exit criterion, say so and
  stop for the user.
- Don't fill in `lean/PheroHash/Exercises.lean`; it is the user's.
- Don't commit or push unless the user asks.
