![PheroHash](docs/pherohash-banner.jpg)

> **Experimental. Not for production use.** The only version so far is
> **PH-32.unconfirmed**: a small research hash that aims for 32 bits of
> strength, has not confirmed even that, and has had no outside
> cryptanalysis.

PheroHash is a hash function built from two things only: a cellular
automaton and pheromones. It is kept small on purpose, so that its
properties can be proven by machine before anything larger is built.

**[Read the draft](https://OR13.github.io/pherohash/draft-steele-pherohash.html)**

## How it works

The state is a 4 by 4 grid of 16 cells. Each cell holds 8 "chemicals", one
bit each.

One round has two steps:

1. **React.** The chemicals inside each cell mix with each other.
2. **Travel.** Chemicals move to nearby cells and mix there.

The hash takes in the message 8 bytes at a time and runs 44 rounds after
each piece.

The name says how strong a version aims to be: PH-32 aims for 32 bits of
security. It ends in `.unconfirmed` until that strength has been confirmed.

## What is proven

The main result, checked by machine:

> Any differential or linear attack path through 3 rounds costs at least
> 26 bits.

Differential and linear attacks are the two classic ways to attack a hash.

A cost of 26 bits means the path works about once in 67 million tries.
Costs add up over rounds, so across all 44 rounds every path costs at least
418 bits. The state is only 128 bits, so no single path is useful to an
attacker.

Also checked by machine:

- The mixing never loses information: two different states never become
  the same state.
- The adding up over rounds, to 418 bits.
- Two different messages never look the same after padding.
- Two messages can only end in the same internal state if they first
  collide on the 64 hidden bits of the state, or one returns to the
  starting state.
- No round treats the grid the same after it is shifted.
- The standard method for finding zero-sum attacks finds none after 7 of
  the 44 rounds.

What is not proven:

- The main result is about a simplified model of the hash. That the model
  never undercounts the real cost is proven step by step, not for whole
  paths.
- Attacks that combine many paths, and other kinds of attack.

So this does not prove the hash is secure.
