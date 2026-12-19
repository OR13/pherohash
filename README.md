![PheroHash](docs/pherohash-banner.jpg)

> **Experimental. Not for production use.** The only version so far is
> **PH-32.unconfirmed**: a small research hash that aims for 32 bits of
> strength, has not confirmed even that, and has had no outside
> cryptanalysis.

PheroHash is a hash function built from two things only: a cellular
automaton and pheromones. It is kept small on purpose, so that its
properties can be proven by machine before anything larger is built.

**[Read the draft](https://OR13.github.io/pherohash/draft-steele-pherohash.html)**

## Names

Each version is named `PH-<strength>`, where the strength is the number of
bits of security it aims for. The name ends in `.unconfirmed` until that
strength has been confirmed. Everything below is about PH-32.unconfirmed;
a result for one version says nothing about another.

## How it works

The state is a 4 by 4 grid of 16 cells. Each cell holds 8 "chemicals", one
bit each.

One round has two steps:

1. **React.** The chemicals inside each cell mix with each other.
2. **Travel.** Chemicals move to nearby cells and mix there.

The hash takes in the message 8 bytes at a time and runs 44 rounds after
each piece.

## What is proven

One result, checked by machine:

> Any differential or linear attack path through 3 rounds costs at least
> 26 bits.

Differential and linear attacks are the two classic ways to attack a hash.

A cost of 26 bits means the path works about once in 67 million tries.
Costs add up over rounds, so across all 44 rounds every path costs at least
364 bits. The state is only 128 bits, so no single path is useful to an
attacker.

This covers one attack path at a time. It does not cover attacks that
combine many paths, or other kinds of attack, so it does not prove the hash
is secure.
