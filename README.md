![PheroHash](docs/pherohash-banner.jpg)

> **Experimental. Not for production use.** PheroHash has had no outside
> cryptanalysis and makes no security claim. To protect real data, use
> SHA-3, SHAKE or BLAKE3.

PheroHash is a research hash function with variable-length output. Its
design goal is a mixing step that borrows nothing from deployed hashes and
whose strength claims are checked by machine.

**[Read the editor's copy of the draft](https://OR13.github.io/pherohash/draft-steele-pherohash.html)**

## How it works

PheroHash is a sponge: it absorbs the message 32 bytes at a time into a
512-bit state, scrambles the state after each block, and then reads out as
many output bytes as the caller asks for.

The state is a grid of 64 cells, and each cell holds 8 bits, one for each
of 8 "chemicals". A round of scrambling has two parts:

1. **React.** Inside every cell, a small cellular automaton rule (κ) mixes
   the 8 chemicals. This is the only nonlinear step in the specification.
2. **Travel.** Chemicals move between cells, so a change in one cell
   spreads to the others.

The published specification uses a conventional shift-and-mix layer for the
travel step, as a baseline. The candidate replacement is a "pheromone"
layer on an 8 by 8 torus: chemicals leak into one another across nearby
cells, spread along trails that shift every round, and interact through
four AND-gate rules.
The [analysis draft](https://OR13.github.io/pherohash/draft-steele-pherohash-analysis.html)
describes the candidate.

## What is proven in Lean

Every item below is checked by Lean 4 when the project builds or when a
certificate is verified.

| Result | Applies to |
|---|---|
| The Lean model produces the same test vectors as the Rust code and the draft | Specification |
| κ is invertible on 8-bit cells (exhaustive) | Both |
| κ's best differential has probability 56/256, and its best linear correlation is 1/2 (exhaustive) | Both |
| Every 2-round differential trail costs at least 16 bits, at all 8 start rounds | Candidate |
| Every 2-round linear trail costs at least 19 bits, at all 8 start rounds | Candidate |
| Every 3-round differential trail costs at least 31 bits, at all 8 start rounds | Candidate |

The trail bounds come from a SAT solver. Lean does not trust the solver:
it re-checks each "no cheaper trail exists" proof with a verified checker,
2,760 proofs in all.

From these bounds, 56 rounds are enough for every single trail to cost at
least 512 bits, the size of the state.

What the proofs do not cover:

- The program that translates the design into the solver's input is tested
  Rust, not proven.
- The bounds are for single trails. Many trails acting together, algebraic
  attacks and attacks on the sponge mode are open.
- A 3-round linear bound did not fit on the machine used.

The analysis draft lists these open problems and asks for help with them.
