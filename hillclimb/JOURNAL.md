# Lab journal

One entry per result, newest last. Searched trail weights are upper bounds;
only Lean-checked certificates are proofs.

## 2026-12-19: one small algorithm

PheroHash is specified small so it can be proven: a 4x4 torus of 16 cells,
8 chemicals, a 128-bit state.

`eco climb` (seed 1, 11 steps
before it plateaued, about 5 minutes a step with other jobs running):
random start 26 rounds -> **22 rounds** for a 128-bit single-trail bound,
2-round bounds diff 15 (exact), lin 12 (exact). Lean-checked at all 4 start
rounds in seconds (10-46 MB of proof each).
3-round differential: exactly 26 at start 0 (7 minutes to find, 53 s to
certify with the 2-round bound as a cap).

Round count 44 = 2 * 22. Rate 8 bytes, capacity 64 bits: at most 32-bit
collision resistance, by design.

3-round differential >= 26 then Lean-checked at all 4 start rounds
(about 1 minute to solve and 30 s to check each).

## 2026-12-19: 3-round linear >= 26, all starts; one argument

`eco windows 3 lin`: exactly 26 at start 0 (23 minutes to find). With the
2-round bound as a cap, each start round certifies in about 2 minutes and checks
in Lean in under 1 minute (about 1 GB of proof). So every differential and every
linear trail over 3 rounds weighs at least 26 bits, at all 4 start rounds.
By the 3-round rule 15 rounds reach 128 bits (30 doubled); the round count
stays 44 as margin (user's decision). The draft now leads with this one
statement.

## 2026-12-19: instance names

Instances are named `PH-<strength>` with `.unconfirmed` until the strength
is confirmed. Everything above is about PH-32.unconfirmed (files `ph-32*`).
