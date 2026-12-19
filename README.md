![PheroHash](docs/pherohash-banner.jpg)

> **Experimental. Not for production use.** PheroHash is a small research
> hash with at most 32 bits of collision resistance and no outside
> cryptanalysis. To protect real data, use SHA-3, SHAKE or BLAKE3.

PheroHash is a hash function built from two things only: a cellular
automaton and pheromones. It is kept small on purpose, so that its
properties can be proven by machine before anything larger is built.

**[Read the draft](https://OR13.github.io/pherohash/draft-steele-pherohash.html)**

## How it works

The state is a 4 by 4 grid of 16 cells. Each cell holds 8 bits, one for
each of 8 "chemicals", so the state is 128 bits. One round does two things:

1. **React.** Inside every cell, a cellular automaton rule (κ) mixes the 8
   chemicals.
2. **Travel.** Chemicals move between cells as pheromones: they hunt
   (interact through AND gates), leak into other chemicals of nearby cells,
   and spread along trails that shift every round.

The hash runs 44 rounds between blocks of input. It absorbs the message 8
bytes at a time and can produce output of any length.

## What is proven

Each result below is checked by Lean 4.

| Result | How |
|---|---|
| The Lean model, the Rust code and the draft compute the same hash | Shared test vectors, checked at build |
| κ is invertible on a cell | Exhaustive |
| κ's best differential has probability 56/256 and its best linear correlation is 1/2 | Exhaustive |
| Every differential trail over 2 rounds costs at least 15 bits | SAT proof, re-checked in Lean, at every start round |
| Every linear trail over 2 rounds costs at least 12 bits | SAT proof, re-checked in Lean, at every start round |
| Every differential trail over 3 rounds costs at least 26 bits | SAT proof, re-checked in Lean, at every start round |

From the trail bounds, 22 rounds are enough for every single trail to cost
at least 128 bits, the size of the state. The hash uses twice that.

What is not proven yet:

- that the trail model and its SAT encoding are correct (they are tested);
- anything about many trails acting together, or algebraic attacks;
- that a larger version would be safe.

The draft lists these open problems, and [`PLAN.md`](PLAN.md) says what
comes next.
