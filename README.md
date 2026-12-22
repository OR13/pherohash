![PheroHash](docs/pherohash-banner.jpg)

> **Experimental. Not for production use.** The only version so far is
> **PH-32.unconfirmed**: a small research hash that aims for 32 bits of
> strength, has not confirmed even that, and has had no outside
> cryptanalysis.

PheroHash is a hash function designed from scratch, built from two things
only: a cellular automaton and pheromones. It is a place to practise
designing a hash, proving its properties by machine and attacking it.
The design provides a target for this research without attacking deployed
cryptographic algorithms. Results about this construction do not, by
themselves, establish weaknesses in deployed cryptography. It is kept
small on purpose, so that its properties can be proven before anything
larger is built.

**[Read the draft](https://OR13.github.io/pherohash/draft-steele-pherohash.html)**
(the specification, what is proven, and where an attack is most likely
to succeed)

## How it works

The state is a 4 by 4 grid of 16 cells. Each cell holds 8 "chemicals", one
bit each.

One round has two steps, followed by a round constant:

1. **React.** The chemicals inside each cell mix with each other.
2. **Travel.** Chemicals move to nearby cells and mix there.

The hash takes in the message 8 bytes at a time and runs 44 rounds after
each piece.

The name says how strong a version aims to be: PH-32 aims for 32 bits of
security. It ends in `.unconfirmed` until that strength has been confirmed.

## What is proven

PH-32.unconfirmed has 44 rounds. A proof assistant (Lean) checked the
statements below, except where they say otherwise.

**Following one path of changes through the 44 rounds costs at least
2^440 tries.** The classic attacks on a hash pick a small change to the
input and follow how it spreads, or look for a pattern that survives
the rounds. Each round makes any one such path less likely. The machine
checked that every path through 4 rounds in a row costs at least 2^40
tries for spreading changes, and 2^38 for patterns. Over 44 rounds that
adds up to at least 2^440 for spreading changes and 2^418 for patterns.
The internal state has only 2^128 values, so a single path is of no use
to an attacker.

**Finding two messages with the same output takes about 2^32 tries.**
This is a limit of the design, not a proof: 64 of the 128 bits of the
state stay hidden from the message, and a collision of those 64 bits is
found in about 2^32 tries, however many rounds there are. That is why this
version aims for 32 bits of strength. The machine checked that two
messages can only end in the same state through such a collision of
the hidden bits.

Also checked:

- The rounds never lose information: two different states never become
  the same state.
- The way a message is filled out to whole 8-byte pieces never turns two
  different messages into the same input.
- No round treats the grid the same after it is shifted.
- Algebraic attacks look for sets of inputs whose outputs always cancel
  out. Such sets are proven to exist over 4 of the 44 rounds. The
  standard method for finding them finds none beyond 7 rounds.

What is assumed, not proven:

- That the costs of the rounds add up. The 2^440 and 2^418 figures add
  the costs of each group of rounds as if the rounds were independent.
  That is a standard assumption, not a proof.
- That attacks combining many paths at once do no better than the best
  single path.
- That the hash behaves like a random function apart from the limits
  above.

So this does not prove the hash is secure. The draft lists the attacks
most likely to break it.

## Compared with SHAKE

SHAKE128 and SHAKE256, from the SHA-3 standard, are built the same way:
a sponge that takes the message in a piece at a time and stirs a fixed
internal state between pieces. PheroHash is far smaller and far younger.

| | PH-32.unconfirmed | SHAKE128 | SHAKE256 |
|---|---|---|---|
| Internal state | 128 bits | 1600 bits | 1600 bits |
| Message bits taken per step (rate) | 64 | 1344 | 1088 |
| Hidden bits (capacity) | 64 | 256 | 512 |
| Rounds per step | 44 | 24 | 24 |
| Security level | 32 bits (aimed for, not confirmed) | 128 bits | 256 bits |
| Tries to find two messages with the same long output | about 2^32 | about 2^128 | about 2^256 |
| Proven bounds on attack paths | Spreading changes: at least 2^40 over any 4 rounds. Patterns: at least 2^38 over any 4 rounds. Checked by a proof assistant (Lean) | Spreading changes: at least 2^32 over 3 rounds and 2^92 over 6, proven by the designers' exhaustive computer searches | Same permutation as SHAKE128 |
| Outside analysis | None | Over 15 years; a NIST standard since 2015 | Same as SHAKE128 |

In both, the security level comes from the hidden bits: a collision of
the hidden part costs about 2 to the power of half their number. In
both, the proven bounds cover single paths over a few rounds; going
from them to the whole hash rests on assumptions, as listed above.

Sources for SHAKE: [FIPS 202](https://csrc.nist.gov/pubs/fips/202/final)
(security strengths), the
[Keccak team's summary](https://keccak.team/keccak_specs_summary.html)
(rate, capacity, rounds), and Mella, Daemen and Van Assche,
[New techniques for trail bounds](https://keccak.team/files/NewTechniquesAndResultsForBoundingDifferentialTrailsInKeccak.pdf)
(2017, trail bounds).
