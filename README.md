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

The main result, checked by Lean 4:

> In any 3 consecutive rounds, every differential trail and every linear
> trail costs at least 26 bits.

A trail is the path an attacker follows through the rounds, and its cost is
how unlikely it is. Costs add up, so over the 44 rounds every trail costs at
least 14 × 26 = 364 bits. An attack needs a trail cheaper than 128 bits, the
size of the state. 15 rounds would already be enough; the hash uses 44 as
margin.

The bound comes from a SAT solver. Lean does not trust the solver: it
re-checks each of the solver's proofs with a verified checker, at every
start round.

Lean also checks that the Lean model and the Rust code compute the same
hash as the draft's test vectors, and that κ is invertible on a cell.

What is not proven yet:

- that the trail model and its SAT encoding are correct (they are tested);
- anything about many trails acting together, or algebraic attacks;
- that a larger version would be safe.

The draft lists these open problems, and [`PLAN.md`](PLAN.md) says what
comes next.
