# Parameterized PheroHash research, separate from PH-32 and PH-256

Status: research candidate, not a replacement or usable security profile. The
published fixed PH-32/PH-256 implementation, parameters, and vectors are
unchanged. No 256-bit work-factor claim is made.

## Recommended direction

Use the classical collision-resistant hash family of Goldreich, Goldwasser and
Halevi, based on Ajtai's short integer solution (SIS) problem, as the first
explicitly parameterized candidate. It provides a clean reduction to a named
average-case problem rather than requiring a claim that the existing fixed
permutation is indistinguishable from an ideal one.

Primary sources:

- M. Ajtai, [Generating Hard Instances of Lattice Problems](https://www.cs.sjsu.edu/faculty/pollett/masters/Semesters/Spring21/michaela/files/Ajtai96.pdf), STOC 1996.
- O. Goldreich, S. Goldwasser and S. Halevi, [Collision-Free Hashing from Lattice Problems](https://eccc.weizmann.ac.il/eccc-reports/1996/TR96-042/index.html), ECCC TR96-042.
- C. Peikert, [A Decade of Lattice Cryptography](https://eprint.iacr.org/2015/939), 2016 survey of the SIS/LWE foundations and their structured variants.

Other directions to compare: Ring-SIS/Module-SIS can replace a dense matrix
with structured public parameters and substantially different storage and
arithmetic; the hardness assumption and reduction must then be changed and
checked. Discrete-log group-based compression has a conventional conditional
collision-resistance reduction (see [Waters' cryptography lecture notes](https://www.cs.utexas.edu/~bwaters/classes/cs346-spring13/cs346_notes.pdf),
lecture 17), but is not a post-quantum option. Randomly changing domain
separation or round constants in a sponge alone does not establish either
standard-model reduction.

## Candidate compression

For positive integers n, k and q, let m = 1024*k. Sample a public n-by-m
matrix A independently and uniformly from integers modulo q. For each
1024-bit block of x, apply the already verified 44-round PH-256 state
permutation, not its sponge, independently. Denote this transform by P.

    C_A(x) = A P(x) mod q.

The full result is n residues. The matrix is public and selected after the
adversary is fixed. For distinct x,y yielding equal residues, P(x) and P(y)
are distinct because P is injective. Their componentwise integer difference
is nonzero, has coordinates {-1,0,1}, squared Euclidean norm at most m,
and zero matrix product modulo q. That is exactly the stated SIS relation.
No collision value has been computed.

Lean checks the bit layout, block transform, modular linearity, shortness,
and the same-key success-count reduction including finite independent
adversary seeds. The word evaluator is refinement-checked and caches each
permutation block and each compression digest.

P can be omitted without weakening this SIS reduction: that is a genuine
design tradeoff. Adding PH-256 preprocessing preserves the proof and
preserves recognizable PheroHash structure, but does not improve the
established SIS hardness assumption, and adds computational work.

## Domain extension and games

Let w satisfy q <= 2^w, and choose m >= 1+2*n*w and m >= 2. Serialize every
residue canonically to w little-endian bits. Leaf data payloads have m-2
bits. Empty leaves use prefix 00, data leaves 01, and internal nodes use
prefix 1 followed by two complete n*w-bit child digests and zero padding.
These encodings are pairwise domain-separated and injective within their
respective node types.

Frame bytes with injective SHAKE-style padding (domain byte 0x1f) and
floor((m-2)/8)-byte chunks. Embed each chunk losslessly in a fixed-width
data leaf. A simple right-spine tree terminates in an empty leaf. The
arbitrary-length byte hash is the full root digest. Lean checks all
encodings and the recursive reduction including unequal-length messages.
An abstract constructive witness transformer turns a **given**
hypothetical hash collision into a fixed-width compression collision,
then a valid SIS relation. It is not a collision search. A balanced or
streaming implementation with a provable canonical shape remains
future work.

For any collision finder, success implies a same-matrix relation
finder succeeds, including uniformly sampled independent randomness.
Second-preimage resistance follows by treating the challenge and
candidate as the colliding message pair. For preimage of a uniformly
sampled L-byte original (not a uniformly sampled target digest),
the success probability is bounded by the relation-finder success
probability plus q^n / 256^L, the maximum chance of recovering the
same original. Uniform-target or arbitrary fixed-target preimage
security requires another distribution argument; the proof does not
pretend to cover it.

The proof is a success-event reduction, not yet a complete universal
machine-cost or asymptotic lattice theorem. Charge the time for
extracting the tree compression witness and computing two transforms.
The right-spine proof transformer recomputes roots; a linear-time cached
transformer and implementation cost proof remain on the agenda.

## Quantitative tradeoffs (illustrations only)

A dense matrix takes n*m*w bits when each residue is stored in w bits.
One compression visits n*m matrix entries and k PH-256 state permutations.
With q = 65521, w = 16, examples are:

| n | k | m (bits) | digest bits | dense key | leaf byte payload |
|--:|--:|--:|--:|--:|--:|
| 32 | 2 | 2048 | 512 | 128 KiB | 255 |
| 256 | 9 | 9216 | 4096 | 4.5 MiB | 1151 |
| 512 | 17 | 17408 | 8192 | 17 MiB | 2175 |

None is a security recommendation. The 512-bit-output row has a small
lattice dimension; matching the SHAKE256 digest size does not establish
the desired security. The larger rows show why an asymptotic SIS
reduction can be much less practical than the existing fast sponge.
A lattice parameter analysis with pinned algorithms/cost convention,
independent review, and practical benchmarks are necessary to claim
a concrete 256-bit classical target. Truncation would invalidate the
current full-residue equality reduction. Seed expansion for compact
public parameters would require an additional justified pseudorandomness
assumption: it is not equivalent to a truly uniformly sampled dense matrix.

## Lean artifacts

- `Research/ParameterizedSIS.lean`: exact relation and uniform parameter reduction.
- `Research/HashTree.lean`: abstract domain-separated tree proof and witness transformer.
- `Research/ParameterizedTree.lean`: byte framing, residue encoding and composition.
- `Research/ParameterizedGames.lean`: arbitrary-message collision, second-preimage,
  random-message preimage success-count bounds.

Independent deterministic toy fixture parameters n=2, q=257, w=9,
k=1 deliberately provide **no security**. The Lean and Rust implementations
agree on full digests for eight synthetic message lengths (0, 1, 126, 127,
128, 255, 256, 513 bytes). The uncached evaluator timed out in a bounded
test; explicitly materializing word tables and tree digests gives a
kernel-checked equivalent cached evaluator, which passed all fixtures in
about 12 seconds locally. The right-spine implementation is not a
performance recommendation.

No parameter has been standardized. Continue by banking the current
proof checks, improving tree evaluation and proof of reduction cost,
and evaluating concrete parameter sizes against the user's requirement
of a competitive, defensible 256-bit target.
