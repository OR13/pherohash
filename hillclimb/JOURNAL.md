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
