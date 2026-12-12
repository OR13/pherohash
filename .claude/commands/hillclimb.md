---
description: One iteration of the PheroHash design hill-climb (run as /loop /hillclimb)
---

Do **one** unit of work towards PLAN.md, then stop. Keep runs under about 10
minutes.

1. Read `PLAN.md` and the last 20 lines of `hillclimb/JOURNAL.md`.
2. Count the candidates dropped since the last `keep` line in `hillclimb/log.tsv`
   (`awk -F'\t' 'NR>1{n=($1=="keep")?0:n+1} END{print n+0}' hillclimb/log.tsv`).
   - Under 60: run the offset climb. From `rust/`, run
     `cargo run --release --example score -- climb 25 <seed>`, with the seed
     set to the number of lines in `log.tsv`, so that each tick explores
     differently.
   - 60 or more: the offset climb has plateaued. Take the **first unchecked
     item** in PLAN.md (phases in order, skipping items marked as the user's)
     and do it. A structural variant goes behind a new `Params` field whose
     default reproduces the spec, with a test. Run `cargo test --release`
     (and `lake build` in `lean/` if you touched Lean), then tick the box.
     After any change to scoring, rescore `hillclimb/best.txt` and the spec
     and note both, because old log lines are not comparable across scoring
     changes.
3. Append one entry to `hillclimb/JOURNAL.md`: date, what you did, the best
   score line (`recommended diffusion trail_rounds weights`), and what you
   would do next.
4. Update "Where we are" in PLAN.md if a headline number changed.

Rules:
- Never change the spec parameters, the draft's normative text, or the test
  vectors (the draft appendix, `rust/tests/vectors.rs`,
  `lean/PheroHash/Vectors.lean`). When a promotion looks justified, say so in
  the journal and in your reply, then stop and let the user decide.
- Don't fill in `lean/PheroHash/Exercises.lean`. It belongs to the user.
- Don't commit or push unless the user asks.
- Report honestly. Searched trail weights are upper bounds on the lightest
  trail, not proofs, so never describe them as proven.
