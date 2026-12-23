# Parameterized PheroHash research, separate from PH-32 and PH-256

Status: research candidate, not a replacement or usable security profile. The
published fixed PH-32/PH-256 implementation, parameters, and vectors are
unchanged. No 256-bit work-factor claim is made.

## Compact binary-input reference (MiNTT, 2026)

The previous 6048-byte profile is preserved below. A substantially smaller
independent research reference uses the concrete compression dimensions
from Vaughn and Borowczak, [MiNTT, IEEE Access 2026, section III-B and
Tables 2–3](https://doi.org/10.1109/ACCESS.2026.3668453).

| Property | Compact reference |
|---|---|
| Polynomial ring | Z_65537[X]/(X^128+1) |
| Public module | 2 output rows, 68 input columns, independently uniform coefficients |
| Input | 8704 bits (1088 bytes), binary coefficients |
| Full digest | 544 bytes (256 residues, 17 bits each) |
| Full public parameter | 36992 bytes packed |
| Hypothetical collision relation | nonzero ternary vector; squared Euclidean norm <= 8704 |
| Concrete theorem | 256-bit work/success conditional on exact 257-bit relation hardness and E <= T |

This follows n=128, N=256, d=2, q=65537 and m=2*d*ceil(log2(q))=68
from the paper. The one-byte tagged chain uses the full digest; a leading
bit separates the initial block from continuations which encode a byte
and the previous digest, with zero padding. The verified digest alphabet
has cardinality 65537^256, strictly between 2^4096 and 2^4104; a lossless
base-65537 encoding could use 513 bytes, but is not implemented here.
Neither representation can be truncated to 64 bytes under this reduction.
The reference is not optimized for throughput.

Lean checks the exact nonzero ternary relation extraction, its norm,
same-key success transfer, conditional resource-aware theorem, and
random-second-preimage/long-uniform-message inversion bounds in
`Research/CompactModule.lean`. For an independently uniform original
message of at least 545 bytes the original-guess term is <= 2^-256;
this is not a universal preimage bound. No concrete assumption is a
Lean axiom and the exact problem is not replaced by dense SIS.

The authors classify this parameter row at their NIST level 5 target,
report a combinatorial cost estimate, and omit a BKZ estimate. That
omission is **not** evidence that BKZ cannot solve the problem, nor is
the reported category an independently verified 256-bit lower bound.
Their estimates need to be rerun for the actual ternary relation,
including structured attacks and the real cost of the reduction.
The smaller q=257/N=256 and q=65537/N=128 published rows have lower
reported security estimates; they do not establish our target.
The new reference is 11.1 times smaller by digest size than the
GCKSign-based profile, but the latter has a more explicit published
Core-SVP estimate for its assumption.

### Why not a 64-byte digest yet?

The original SWIFFT example is approximately 65 bytes packed but its
authors explicitly note the gap between generic birthday security
and their concrete estimates ([SWIFFT, section 5](https://cseweb.ucsd.edu/~vlyubash/papers/swifft.pdf)).
We cannot claim 256-bit strength from the width alone. A separate
classical comparator is a Pedersen-style two-generator compression
in P-521 (67-byte SEC1 compressed point, with an explicit distinct
identity encoding). Collision resistance reduces to discrete logarithms
with prime-order canonical scalars and independently generated public
bases, but the concrete hardness/cost assumption is still required
([NIST SP 800-57 Part 1 Rev. 5](https://csrc.nist.gov/pubs/sp/800/57/pt1/r5/final),
[RFC 9497 section 4.5](https://www.rfc-editor.org/rfc/rfc9497.html#section-4.5)).
That is a different construction, not a post-quantum candidate or a
proof about PheroHash's original permutation. Neither it nor truncation
is selected. The smallest lattice direction with a published category-5 estimate found in
this pass is the 544-byte research reference, pending independent
concrete security assessment.

## Preserved larger result: literature-anchored conditional 256-bit profile

The strongest result of the security-first research is a distinct
Module-SIS profile. Lean proves an exact collision reduction for arbitrary
byte messages and the conditional concrete 256-bit work/success theorem.
The hardness premise now has an existing peer-reviewed **heuristic**
estimate for the *same* polynomial module tuple and a larger permitted
relation norm, rather than an estimate inferred from digest size.
This is not an unconditional or independently reproduced work-factor
proof; there is no production candidate.

| Property | Research profile |
|---|---|
| Polynomial ring | Z_q[X]/(X^256+1), q = 134217649 |
| Public module | 7 output rows, 17 input columns, uniform polynomial entries |
| Collision difference | nonzero, absolute coefficient bound <= 262143 |
| Assumed relation problem | same tuple, absolute coefficient bound <= 524138 |
| Full digest | 6048 bytes (1792 residues, 27 bits each) |
| Full public parameter | 102816 bytes packed, no seed-expansion assumption |
| Compression input | 9792 bytes of 18-bit unsigned coefficients |
| Reference mode | tagged chain, one byte per step, no performance claim |
| Literature estimate | approximately 291 classical Core-SVP bits |
| Proof | 256-bit work/success if exact Module-SIS premise is >=257 bits and E<=T |

Source: Woo, Lee and Park, [GCKSign (PLOS ONE, 2024),
Table 2 and section 3.5](https://doi.org/10.1371/journal.pone.0310708).
The parameter row 3 estimates the specified Module-SIS problem using the
Core-SVP model. That estimate is not a lower bound on all algorithms,
does not by itself instantiate our concrete resource convention, and has
not been reproduced here. Lean additionally checks that if the exact
291-bit premise held and the complete reduction used T+E <= 2^35*T,
a 256-bit work/success bound would follow. This nominal margin is not
a certified concrete work budget. The paper discusses a larger norm bound for
its **signature** reduction; our hash collision reduction independently
proves a strictly smaller difference bound and does not rely on that
signature argument or on a random oracle.

The module is not an independently random dense matrix: its polynomial
entries are uniform and its negacyclic coefficients are structured.
`Research/ModuleSIS.lean` checks the compression and arbitrary-byte
collision reductions against the original polynomial module, the exact
public key cardinality, the cached witness transformer, and second-preimage
and random-message preimage success counts. The cached transformer
requires two chain evaluations and at most one comparison per common
message-byte position plus the initial call. It is a constructive
reduction on a hypothetical pair, not a search. The separate
`PublicSampling` proof supplies unbiased independent coefficients
conditional on successful capped sampling. The reference chain avoids
the requirement to squeeze two full digests into one compression input.
It retains the full residue vector; no truncation or fast-hash security
claim follows.

The random-message preimage loss is at most
q^1792 / 256^L for an L-byte uniform original. For L>=6080, Lean proves
that this term is at most 2^-256; for shorter or low-entropy originals
this bound does not justify a claim about arbitrary-target preimages.

**Decision:** this profile uses a published, substantial heuristic
hardness margin but has a ~6 KiB digest and ~100 KiB public key, and its
reference is deliberately slow. Without accepting those tradeoffs or
finding a different independently assessed assumption, it is not a
practical standalone replacement for PH-256. Preserve the fixed
algorithms unchanged. Stop optimization and additional security-proof
scaffolding until the user chooses whether to retain this as a research
result or investigate a compact alternative.

## Earlier candidate development and evidence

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

## Structured alternative: Ring-SIS and a balanced tree (2026-12-23)

The public parameter may instead consist of r independently uniform
polynomials of degree <n in (Z/qZ)[X]/(X^n+1), with m = r*n = 1024*k.
The linear compression is the sum of polynomial products with binary
input polynomials. The structured matrix expansion in
`Research/ParameterizedRing.lean` is proved coefficient-by-coefficient
equivalent to negacyclic multiplication, including the wraparound sign.
The same-key uniform-parameter reduction now concludes a ternary
Ring-SIS relation. This is **not** a reduction to independent dense SIS:
only q^(r*n) key choices are sampled, not q^(n*m).

This is related to Lyubashevsky, Micciancio, Peikert and Rosen,
[SWIFFT: A Modest Proposal for FFT Hashing](https://people.csail.mit.edu/cpeikert/pubs/swifft.pdf),
which uses polynomial multiplication and an NTT for efficient evaluation.
Its [authors' SWIFFTX submission](https://people.csail.mit.edu/cpeikert/pubs/swifftx.pdf)
explicitly cautions that an asymptotic reduction and roughly 512 output
bits did not confer 256-bit collision strength on the original SWIFFT
parameters. The historical estimate of about 106 collision bits is for
that published construction, not for the candidate here.

A canonical half-split balanced tree is now proved injective via its
ordered leaf list. For L >= 1 framed blocks it requires precisely 2L-1
compression evaluations and has height <= d when L <= 2^d.
The constructive witness transformer and full byte-message same-key
Ring-SIS probability reduction remain valid on this separate balanced
extension. The random-message preimage and second-preimage bounds also
transfer to the same ring relation, with the original-guess probability
term q^n / 256^L for preimage of a uniform L-byte input. Cached evaluation refines the mathematical construction.
The older right-spine research fixtures remain unchanged.

### Arithmetic and prototype performance

A Fermat-form modulus (q = t+1, t=2^b) permits a single-fold modular
product calculation. Lean proves its correctness on canonical operands
for arbitrary positive t, with the concrete Rust bit shift/mask
optimization used for t = 256 and 65536.
The radix-two modular decimation identity and recursive value-level
specification are also kernel-checked; the public root conditions for
all three benchmark examples have been checked.
The optimized iterative Rust NTT is **not yet fully refined in Lean**:
independent direct negacyclic convolution and the verified Lean
expanded-matrix reference agree with it for eight toy balanced-tree
fixtures (degree 8, modulus 257, k=1; 0–513-byte synthetic messages).
The modular multiply additionally passes every operand pair modulo
257 and 100,000 deterministic pairs modulo 65537 plus boundary cases.

Illustrative, unapproved dimensions: a 128 KiB synthetic input, five
repetitions of the single-threaded Rust balanced-tree prototype per row,
pretransformed public key, full coefficient digest. One run on the M1 Max;
times are throughput in MiB/s, not independent security estimates.

| ring degree n | k | q | compact public coefficient bits | digest bits | baseline PH off/on | optimized PH off/on |
|--:|--:|--:|--:|--:|--:|--:|
| 64 | 2 | 257 | 18432 (2.25 KiB) | 576 | 3.645 / 2.997 | 4.422 / 3.497 |
| 256 | 9 | 65537 | 156672 (19.125 KiB) | 4352 | 2.863 / 2.361 | 3.542 / 2.821 |
| 512 | 18 | 65537 | 313344 (38.25 KiB) | 8704 | 2.554 / 2.145 | 3.190 / 2.559 |

The structured parameter size is a factor n smaller than storing a
dense n-by-m matrix with the same coefficient width; the pretransformed
working representation is not included in the packed wire size.
These results do not benchmark a standardized profile. Compared to the
prior PH-256 and SHAKE256 measurements, this baseline remains much
slower and has wider digests at the larger dimensions. The PH permutation
works as an optional injective preprocessor but reduces throughput and
does not strengthen the stated Ring-SIS reduction.

Next concrete-security assessment should pin a computational cost
convention and the exact tuple (n,r,q,infinity-norm bound 1).
The public [Lattice Estimator documentation](https://lattice-estimator.readthedocs.io/en/latest/_apidoc/estimator.sis/estimator.sis.Estimate/estimator.sis.Estimate.rough.html)
distinguishes rough Core-SVP assumptions from default cost models.
Those heuristics are not lower-bound proofs and a dense SIS estimate
does not automatically include structured attacks. Sage is not installed
on the current machine; no estimator outputs for our candidates are
claimed. Use independently reviewed structured estimates before selecting
parameters, and do not treat a 512-bit output as evidence of 256-bit work.

## Exact public parameter sampling

The reduction requires truly independent uniform public coefficients, not
a deterministic expansion assumed to be uniform. In
`Research/PublicSampling.lean`, an independent uniform w-bit word
has N = 2^w equally likely values. The sampler accepts values below q,
otherwise rejects and retries up to a fixed t draws, aborting explicitly
if none is accepted. It does not use modulo reduction of random words.

The Lean counting model proves a bijection from words to q distinct
accepted values and N-q distinct rejected labels, counts all N^t draw
sequences (including unused suffixes), and derives the exact count
C(0)=0, C(t+1)=N^t+(N-q)C(t) for each accepted residue. Failure has
count (N-q)^t, and q*C(t)+(N-q)^t=N^t. A Cartesian product proof gives
each fully accepted L-coefficient vector exactly C(t)^L occurrences in
a sample space of N^(tL), hence uniformity of the *joint* public key
conditional on completion. This applies to either dense or ring
parameters after arranging the coefficients in their canonical order.

For N <= 2q the failure probability of one coefficient is at most
2^-t. For the illustrative n=512, k=18 ring row, the key has 18,432
coefficients; with t=300 an elementary union bound makes the probability
of a generation abort less than 2^-285, under the independent uniform
word assumption. This is a bound on sampler failure, **not collision
resistance**. A real entropy source, its implementation, and any
pseudorandom seed expansion still require a separate assurance argument.
The existing benchmarks use synthetic keys only.

### Next design decision

The mathematical reduction and the public parameter distribution are
separate from concrete parameter security. The original SWIFFT paper's
[Section 5.2](https://people.csail.mit.edu/cpeikert/pubs/swifft.pdf)
illustrates why an approximately 512-bit image and an asymptotic
reduction alone cannot justify a 256-bit collision claim. Its estimates
do not establish the security of any of our experimental parameters.
A compact-output profile is therefore not yet credible.

One promising way to reduce evaluation cost without changing the
hardness problem is to serialize the full transform-domain residue
vector (not truncate it), provided the transform is proved bijective
over the chosen modulus. The original SWIFFT authors describe this
optimization in Section 2.1. A complete orthogonality/inverse proof
would justify the new representation; the actual wire digest and
internal node encoding would be a separate research profile.

## Concrete 256-bit target and reduction overhead

We narrow the research goal to concrete classical security before further
performance work. Specify a public-key-family collision game: one
adversary is chosen before a uniformly sampled public key; let T be its
charged work budget, K the number of possible keys, and C its count of
successful keys. The 256-bit work/success target is

    2^256 * C <= T * K.

For C>0, this is T / (C/K) >= 2^256. Independent random coins can be
averaged with the same inequality. This definition follows the type of
bit-security accounting in Alkadri et al.,
[A Framework to Select Parameters for Lattice-Based Cryptography](https://eprint.iacr.org/2017/615),
which explicitly considers loss from the reduction. We do not claim that
this is a NIST security-category evaluation.

`Research/ConcreteSecurity.lean` proves the resource-accounted
same-key success implication for the balanced Ring-SIS reduction:
if T is charged to the original adversary and E bounds the **entire**
extra reduction cost, then its lifted relation finder uses the declared
budget T+E and succeeds on at least C keys. Lean proves that a
257-bit work/success bound on this exact Ring-SIS problem at T+E,
together with E<=T, implies the 256-bit inequality above. The one-bit
allowance is conservative; the exact overhead is T+E, not necessarily
twice T. This is a conditional theorem at the stated budget, not a
proof that any parameter has 257-bit Ring-SIS hardness or that E<=T in
every computational model. The cost meter is an interface: a real
bit-operation or circuit model must additionally justify the charged
description, preparation, execution and output work.

To make E less abstract, a metered version of the existing structural
witness transformer is proved to return exactly the same result.
The meter accounts for top-encoding node visits (including repeated
root calculations) and block comparisons. With at most 2^d framed
blocks per message its upper bound is (d+1)*6*2^d such units, including
different message lengths. Per-unit compression/encoding work, framing,
final preprocessing and relation output must still be charged.
This avoids a vague assumption of zero-cost or unbounded extraction.

**Open concrete-security obligation:** establish credible, separately
reviewed estimates for the exact structured problem at the chosen
dimension, modulus, rank, infinity-norm bound 1, and total work metric.
An asymptotic worst-case hardness reduction provides no numerical
257-bit estimate; a dense SIS estimate is not a structured estimate.
Neither the sample profiles nor the current fixed PH-32/PH-256 have a
verified 256-bit claim. No algorithm release is warranted.
