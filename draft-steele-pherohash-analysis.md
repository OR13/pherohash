---
title: "Proven Trail Bounds for an Automaton and Pheromone Permutation"
abbrev: "PheroHash Analysis"
category: info
submissiontype: independent

docname: draft-steele-pherohash-analysis-latest
v: 3
keyword:
 - hash function
 - permutation
 - cellular automaton
 - SAT
 - Lean
venue:
  github: "OR13/pherohash"
  latest: "https://OR13.github.io/pherohash/draft-steele-pherohash-analysis.html"

author:
 -
    fullname: Orie Steele
    email: orie@or13.io

normative:

informative:
  PHEROHASH:
    title: "PheroHash: An Experimental Wide-Trail Sponge with a Cellular Automaton S-box"
    target: https://OR13.github.io/pherohash/draft-steele-pherohash.html
    author:
      - name: Orie Steele
    date: 2026
    seriesinfo:
      "Internet-Draft": "draft-steele-pherohash-latest"
  REPO:
    title: "PheroHash source repository"
    target: https://github.com/OR13/pherohash
    author:
      - name: Orie Steele
    date: 2026
  DAEMEN95:
    title: "Cipher and hash function design: strategies based on linear and differential cryptanalysis"
    author:
      - name: Joan Daemen
    date: 1995
    seriesinfo:
      "PhD thesis": "KU Leuven"
  KK26:
    title: "TODO: confirm title (invertibility of kappa-like shift-invariant maps)"
    author:
      - name: Björn Kriepke
      - name: Gohar Kyureghyan
    date: 2026
    seriesinfo:
      "Designs, Codes and Cryptography": ""
  RIJNDAEL:
    title: "The Design of Rijndael: AES - The Advanced Encryption Standard"
    author:
      - name: Joan Daemen
      - name: Vincent Rijmen
    date: 2002
    seriesinfo:
      "Springer": "Information Security and Cryptography"
  SPONGE-INDIFF:
    title: "On the Indifferentiability of the Sponge Construction"
    author:
      - name: Guido Bertoni
      - name: Joan Daemen
      - name: Michaël Peeters
      - name: Gilles Van Assche
    date: 2008
    seriesinfo:
      "EUROCRYPT": "2008, LNCS 4965"
  MATSUI94:
    title: "On Correlation Between the Order of S-boxes and the Strength of DES"
    author:
      - name: Mitsuru Matsui
    date: 1994
    seriesinfo:
      "EUROCRYPT": "1994, LNCS 950"
  SINZ05:
    title: "Towards an Optimal CNF Encoding of Boolean Cardinality Constraints"
    author:
      - name: Carsten Sinz
    date: 2005
    seriesinfo:
      "CP": "2005, LNCS 3709"
  MOUHA11:
    title: "Differential and Linear Cryptanalysis Using Mixed-Integer Linear Programming"
    author:
      - name: Nicky Mouha
      - name: Qingju Wang
      - name: Dawu Gu
      - name: Bart Preneel
    date: 2011
    seriesinfo:
      "Inscrypt": "2011, LNCS 7537"
  LRAT:
    title: "Efficient Certified RAT Verification"
    author:
      - name: Luís Cruz-Filipe
      - name: Marijn J. H. Heule
      - name: Warren A. Hunt Jr.
      - name: Matt Kaufmann
      - name: Peter Schneider-Kamp
    date: 2017
    seriesinfo:
      "CADE": "2017, LNCS 10395"
  LEAN4:
    title: "The Lean 4 Theorem Prover and Programming Language"
    author:
      - ins: L. de Moura
        name: Leonardo de Moura
      - name: Sebastian Ullrich
    date: 2021
    seriesinfo:
      "CADE": "2021, LNCS 12699"
  TODO15:
    title: "Structural Evaluation by Generalized Integral Property"
    author:
      - name: Yosuke Todo
    date: 2015
    seriesinfo:
      "EUROCRYPT": "2015, LNCS 9056"

--- abstract

This document reports what has been proven, and what has not, about a
512-bit permutation built only from an invertible degree-3 cellular
automaton rule (kappa) and a "pheromone" layer of moved copies, XORs and a
few AND gates on an 8 by 8 torus of cells. The permutation is a candidate to
replace the AES- and Whirlpool-style linear layer of the experimental
PheroHash sponge. Lower bounds on the weight of every differential and
linear trail over 2 rounds, and of every differential trail over 3 rounds,
are obtained from a relaxed SAT model at every start round, and
every unsatisfiability result is checked by a verified LRAT checker in Lean
4. The document also states the trusted base, the attack classes the bounds
do not cover, and the open problems. It makes no security claim.

--- middle

# Introduction

PheroHash {{PHEROHASH}} is a learning project: an experimental sponge whose
permutation applies Daemen's rule kappa {{DAEMEN95}} to each 8-bit column of
an 8 by 64 grid. Its current specification follows kappa with a column shift
and an MDS mix arranged as in AES {{RIJNDAEL}}, so that the wide-trail
theorem gives trail bounds. That linear layer is a temporary baseline. The
project's aim is a permutation that:

* takes no component or layout from a deployed design;
* combines the automaton (kappa, reacting inside each cell) with a
  "pheromone" layer (chemicals leaking between cells and spreading along
  trails); and
* has every security statement either proven or labelled as evidence.

No wide-trail theorem covers such a layer, so its bounds have to be proven
case by case. This document describes the best design found (the
"candidate", {{candidate}}), the proof method ({{method}}), the results
({{results}}), what they do not cover ({{beyond}}), and the trusted base
({{trusted}}). All of the work ran on one laptop-class machine; {{help}}
lists what did not fit and asks for help.

> **Status.** This is a research report. PheroHash, including the candidate,
> has had no outside cryptanalysis. Nothing here is a claim of 128-bit or any
> other security level. Do not use it to protect data.

# Conventions and Definitions

The notation of {{PHEROHASH}} is used: `S[0]` to `S[7]` are the eight 64-bit
rows of the state, row indices are taken modulo 8, and `XOR`, `AND`, `NOT`
act on 64-bit words.

Cell:
: One of the 64 bit positions `j` of a row. The 8 bits of the 8 rows at
  position `j` form cell `j`; kappa acts on each cell as a ring of 8 bits.
  (The specification calls this a column.)

Torus coordinates:
: Cell `j` has coordinates `(x, y)` with `j = x + 8y`, `0 <= x, y < 8`.

`MOVE(w, (a, b))`:
: For a row `w`, the row whose cell `((x + a) mod 8, (y + b) mod 8)` holds
  bit `(x, y)` of `w`. Equivalently: rotate each byte of `w` towards its
  most significant bit by `a mod 8`, then rotate the whole word towards its
  most significant bit by `8 (b mod 8)`.

Active cell:
: A cell whose 8-bit difference (or linear mask) at the input of kappa is
  nonzero.

Weight:
: `-log2` of a probability or of a squared correlation, in bits.

# The Candidate Permutation {#candidate}

The candidate keeps the state, kappa, the round constants and the sponge of
{{PHEROHASH}}, and replaces the shift and mix. Round `r` applies, in order:

1. **React.** kappa across the cells, as in {{PHEROHASH}}.
2. **Hunt.** For each hunt `(p, q, m, o, n)` of {{tab-hunts}}, in order:
   `S[p] = S[p] XOR (MOVE(S[q], m) AND NOT MOVE(S[o], n))`.
3. **Leak.** For `k = 0` to `7`, in order, with `src = S[k]` read at the
   start of step `k`:
   `S[(k + 3) mod 8] ^= XOR over m in LEAK[k] of MOVE(src, m + r * LD[k])`.
4. **Spread.** For `i = 0` to `7`, with `x = S[i]` read at the start of
   step `i`: `S[i] ^= XOR over m in SPREAD[i] of MOVE(x, m + r * SD[i])`.
5. **Add constant.** `S[i] ^= RC[r mod 24][i]` for every row `i`.

Moves are added coordinate-wise, and `r * d` scales a move. The drifts `LD`
and `SD` make the moves change from round to round ("moving ants"); since
every coordinate is taken modulo 8, the pheromone layer has period 8 and the
round function has period 24.

Each step is invertible. kappa is a bijection on 8-bit rings because 8 is not
a multiple of 6 {{KK26}}. A hunt changes `S[p]` by a function of rows `q`
and `o`, neither equal to `p` (a Feistel step). A leak step adds a function
of one row to a different row. A spread multiplies the row, as an element of
the group algebra of the torus over GF(2), by `1 + sum of moves`; the torus
is a 2-group, so that element is a unit exactly when it has an odd number of
terms, which holds because every `SPREAD[i]` has an even number of distinct
nonzero moves in every round of the period.

The parameters (moves written `(a, b)`):

| k | LEAK\[k\] (into row k+3) | LD\[k\] | SPREAD\[k\] | SD\[k\] |
|---|---|---|---|---|
| 0 | (1,-3) | (2,-2) | (2,0) (1,-1) (-4,3) (1,1) | (2,-4) |
| 1 | (2,2) (1,-4) | (0,0) | (-4,-2) (0,-4) | (0,0) |
| 2 | (2,3) (-4,-1) | (0,0) | (1,-1) (3,-1) | (0,0) |
| 3 | (-4,-4) (2,-1) (2,-4) | (0,0) | (3,2) (-2,-4) (-2,2) (1,-2) | (-1,3) |
| 4 | (-3,-3) (2,-3) | (-1,3) | (3,1) (-4,1) (-4,3) (-1,-3) | (1,-3) |
| 5 | (2,0) | (-1,-3) | (-1,0) (-4,1) (-1,3) (2,2) | (3,-3) |
| 6 | (-2,0) (-4,2) (1,-1) | (0,0) | (-1,1) (3,-3) | (-1,-1) |
| 7 | (1,0) (1,-4) (-3,-2) | (0,0) | (-3,0) (1,2) | (0,0) |
{: #tab-params title="Leak, spread and drift moves of the candidate"}

| prey p | predator q | move m | other o | move n |
|---|---|---|---|---|
| 3 | 1 | (-4,3) | 5 | (3,2) |
| 0 | 1 | (2,3) | 4 | (1,-3) |
| 3 | 5 | (-2,-4) | 0 | (3,1) |
| 7 | 0 | (2,-2) | 1 | (-2,0) |
{: #tab-hunts title="Hunts of the candidate, applied in this order"}

{{text-form}} gives the same design in the text form that the tools read.
{{vectors}} gives test vectors.

The candidate was found by a hill climb over this design space (geometry,
moves, drifts and hunts), scored by proven 2-round bounds and filtered by
a 3-round trail search ({{lessons}}). The number of rounds is not fixed;
see {{rounds}}.

# Proof Method {#method}

## Trail Model

A differential (or linear) trail assigns a difference (or mask) to the state
before every round. The model relaxes the permutation as follows:

* kappa: a cell is active at the output if and only if it is active at the
  input, at a cost of 2 bits. kappa's exact tables, checked exhaustively in
  Lean, give a best differential probability of 56/256 (2.19 bits) and a best
  absolute correlation of 1/2 (2 bits), so 2 bits is a lower bound in both
  cases.
* Hunt AND gates: an output bit may be active only if an input bit is; each
  active AND costs 1 bit (differential) or 2 bits (linear).
* The leak, spread and constants are exact (linear, or no effect on
  differences).

Every real trail satisfies the model with at most its real weight, so "no
model trail of weight below W" implies "no real trail of weight below W".
The linear model is the exact transpose of the differential one. Both
properties are tested in the Rust implementation (real pairs always satisfy
the model; the transposed model matches) but are not proven ({{trusted}}).

## SAT Encoding and Search

The model over `n` rounds from start round `s` is written as CNF with the
weight bound as a sequential-counter cardinality constraint {{SINZ05}}, and
solved with the CaDiCaL solver bundled with Lean. Bounds already proven for
shorter windows cap the weight of every sub-window, in the spirit of
Matsui's branch-and-bound {{MATSUI94}}; SAT and MILP counting of active
S-boxes is older still {{MOUHA11}}.

Because the drifts give the pheromone layer period 8, an `n`-round bound is
proven for each of the 8 start rounds.

## Cube-and-Conquer for 3 Rounds

A 3-round bound of W bits is split into cubes, one per vector of active-cell
counts per round `(c_0, c_1, c_2)` with `1 <= c_t` and `2 (c_0 + c_1 + c_2)
<= W`. No step maps a nonzero state to zero, so every round of a nonzero
trail has at least one active cell. A cube is dropped, without a solver
call, when its cell weight plus the hunt weight forced by the proven 2-round
bound already exceeds W. Every remaining cube is solved separately.

## Checking in Lean

CaDiCaL writes an LRAT proof {{LRAT}} for each unsatisfiable CNF. A Lean 4
{{LEAN4}} program checks it with `verifyCert`, the checker behind Lean's
`bv_decide` tactic, whose soundness is proven in Lean. For 3-round bounds a
second Lean program, `checkcubes`, enumerates the count vectors itself,
applies the pruning rule, and requires an accepted proof for every cube that
remains. Negative tests are rejected: a missing proof, a wrong bound, and a
CNF with one clause removed.

# Results {#results}

## Proven Single-Trail Bounds

| Bound | Start rounds | Status |
|---|---|---|
| 2-round differential >= 16 bits | all 8 | Lean-checked (8 certificates) |
| 2-round linear >= 19 bits | all 8 | Lean-checked (8 certificates) |
| 3-round differential >= 31 bits | all 8 | Lean-checked per cube (343 cubes per start) |
| 3-round linear | none | not proven (beyond this machine) |
{: #tab-results title="Proven bounds for the candidate"}

The 2-round differential bound is tight in the model: a 16-bit model trail
exists. The lightest 2-round linear model trail found has 22 bits. Trail
searches find nothing lighter than 66 bits (differential) and 238 bits
(linear) over 3 rounds; those are upper bounds on the minimum, not proofs.

Costs on the machine used (10 cores, 64 GB of memory):

| Result | Solve | Proofs | Check |
|---|---|---|---|
| 2-round differential, 8 starts | 509 s | 10 GB | 340 s |
| 2-round linear, 8 starts | 1764 s | 35 GB | 1064 s |
| 3-round differential, per start | 2368-3340 s | 172-183 GB | 4680-6239 s, 26 GB of memory |
{: #tab-costs title="Cost of the certificates"}

## Comparison

| Design | 2-round diff / lin | 3-round differential |
|---|---|---|
| v0: ring of 64 cells, no hunts, no drift | 12 / 18 | >= 23 proven; a 30-bit trail exists |
| Candidate: 8 by 8 torus, hunts, drift | 16 / 19 | >= 31 proven |
{: #tab-compare title="Proven bounds against the first pheromone design"}

So the candidate has strictly heavier minimum 3-round differential trails
than the first design (31 > 30) at every start round.

## Round Count {#rounds}

Weights add over disjoint windows, so a proven bound of `w` bits per `n`
rounds gives every trail over `n * ceil(512 / w)` rounds a weight of at
least 512 bits (the state size). From the 2-round windows that is 64 rounds
(differential) and 56 (linear). The 3-round differential bound holds at
all 8 start rounds, so 3-round windows give `3 * ceil(512 / 31) = 51`
rounds for differential trails, and the linear figure, 56, sets the count.
A 3-round linear bound of at least 29 bits would lower it; a higher
3-round differential bound would not.

Doubling for attacks that start in the middle (inside-out, rebound) gives a
provisional `2 * 56 = 112` rounds. This figure covers single trails only
({{beyond}}) and is not a security claim. The constants of {{PHEROHASH}} are
defined for 24 rounds; the analysis uses `RC[r mod 24]`, and a specification
of the candidate would extend the constant sequence.

# What the Bounds Do Not Cover {#beyond}

Clustering and hulls:
: kappa has 12 to 99 possible output differences per input difference, so
  one model trail stands for many real ones, and a trail bound does not
  bound a differential or a linear hull. For a design without hunts,
  Cauchy-Schwarz over kappa's exact tables bounds a 2-round window
  (kappa, linear layer, kappa) by 1.486 bits per active cell
  (differential) and 1.293 bits (expected linear potential), against the
  model's 2. This does not extend to hunts, whose effect depends on state
  values, nor across windows. The hunt-free variant of the candidate could
  not be scored: the solver ran over 70 minutes without proving its 2-round
  bounds.

Algebraic degree:
: A sound per-bit upper bound on the degree grows 3, 18, 114, then
  saturates at 511 from round 4, at every start round. An upper bound that
  saturates says nothing about the true degree. A division-property model
  {{TODO15}} would be needed for a statement about integral distinguishers.

Symmetry:
: The pheromone layer commutes with all 63 translations of the torus, so
  a translation-invariant state would stay invariant without constants.
  The round constants change under every nonzero translation in every one
  of the 24 rounds, which breaks that symmetry each round. Invariant
  subspaces and other rotational structure are not checked. The round
  function has period 24.

Reduced-round tests (evidence only):
: Single-bit and whole-cell input flips show bias well above noise at 1 and
  2 rounds and none from 3 rounds. Random cube sums of dimension 16 and 24
  vanish at 2 rounds, as the degree bound predicts, and look random from 3
  rounds. These tests find only crude structure.

Sponge:
: With rate 256 and capacity 256, generic collision and (second) preimage
  resistance of 2^128 and indifferentiability up to about 2^128 queries
  {{SPONGE-INDIFF}} hold only for an ideal permutation, which no bound here
  establishes.

# Trusted Base {#trusted}

A Lean check establishes that a CNF file is unsatisfiable. The following
steps are trusted, not proven:

* that the Rust encoder's CNF is the trail model of {{method}} (tested);
* that the model lower-bounds real trails (tested on random pairs);
* the cube-pruning argument (written proof, not mechanized); and
* the arithmetic that composes windows into a round count.

# Lessons from the Search {#lessons}

A cheap score can be gamed. Scoring candidates by 2-round bounds alone let
hunts win: one design reached 18 and 18 bits over 2 rounds (58 rounds by
the 2-round arithmetic) but had a 62-bit 3-round linear trail, where the
hunt-free design's lightest found was 110 bits. A filter that rejects any
candidate with lighter 3-round trails than the best so far (a search, used
as evidence only) removed the artifact. Proof-driven design should score on
at least one more round than the windows it composes.

Other results of the search: better routing alone on a ring of 64 cells
gained nothing (40 candidates); drift cannot show in a 2-round window,
which holds only one pheromone layer; a 4 by 4 by 4 torus reached 80 rounds
by the 2-round arithmetic, against 64 for the 8 by 8 torus; and several
leak and spread passes per round gave SAT models that CaDiCaL could not
solve.

# Open Problems and Requests for Help {#help}

All results came from one laptop-class machine (10 cores, 64 GB of memory,
about 400 GB of free disk). A 3-round certificate needs about 50 minutes of
solving, up to 180 GB of proofs and about 90 minutes of checking per start
round. What did not fit, and where help is welcome:

1. a 3-round linear bound, which now limits the round count, and 4-round
   bounds (proofs, or lighter trails). The 3-round linear proofs are
   expected to exceed this machine's disk: 2-round linear proofs were about
   3.5 times the size of the differential ones;
2. bounds on differentials and hulls that include the hunts;
3. division-property and other degree analysis;
4. collision, preimage and rebound attacks on reduced rounds of the sponge;
5. review, or a verified version, of the trail model and the CNF encoder.

Any break at any number of rounds is a useful result.

# Security Considerations

This document makes no security claim. The bounds of {{results}} are lower
bounds on single differential and linear trails in a relaxed model,
relative to the trusted base of {{trusted}}. They do not bound
differentials, linear hulls, algebraic, integral, rotational, slide or
generic attacks, and the round count of {{rounds}} is arithmetic on those
bounds. PheroHash, with either linear layer, MUST NOT be used to protect
real data.

# IANA Considerations

This document has no IANA actions.

--- back

# The Candidate in Text Form {#text-form}

The tools ({{reproducing}}) read the design as one line. Moves are `a.b`;
`;` separates the 8 entries of a list and `,` the moves of one entry; a
hunt is `p/q/m/o/n`.

~~~
geo=8x8 jump=3
leak=1.-3;2.2,1.-4;2.3,-4.-1;-4.-4,2.-1,2.-4;-3.-3,2.-3;2.0;
     -2.0,-4.2,1.-1;1.0,1.-4,-3.-2
ldrift=2.-2;0.0;0.0;0.0;-1.3;-1.-3;0.0;0.0
spread=2.0,1.-1,-4.3,1.1;-4.-2,0.-4;1.-1,3.-1;3.2,-2.-4,-2.2,1.-2;
       3.1,-4.1,-4.3,-1.-3;-1.0,-4.1,-1.3,2.2;-1.1,3.-3;-3.0,1.2
sdrift=2.-4;0.0;0.0;-1.3;1.-3;3.-3;-1.-1;0.0
hunt=3/1/-4.3/5/3.2;0/1/2.3/4/1.-3;3/5/-2.-4/0/3.1;7/0/2.-2/1/-2.0
~~~

The tools take it as a single line, with the line breaks and leading spaces
removed (the file `hillclimb/candidate.txt` in {{REPO}}).

# Test Vectors for the Candidate {#vectors}

The state is written as `S[0]` to `S[7]`, each a 64-bit word in hexadecimal.
Round `r` (counted from 0) uses `RC[r mod 24]` of {{PHEROHASH}}. These are
vectors for the permutation alone, not for a hash: the round count is not
fixed ({{rounds}}).

From the all-zero state, after 1, 2, 24 and 112 rounds:

~~~
4ecb7fe8b2ef83af 49b181f76eb4a323 0c4692d42d32ce17 b2960c9fcdedc3f1
6a6ab8a2e7846412 4b4186de6ce9cdf1 33d6d0771ce8e6d1 f7a0f4500cf070dd

55006ede5e961f22 e0517e6ad7400c11 db9a3e85d6e459b6 2dc611e037c507f1
00c14d051ce29c3c 173a5d8a5b01930e 3d55dba4d147c437 e5b80b838611e0c2

3f120a2bf980fe88 62e2486231bebc31 d06d564d2536a820 bdde1b2875632a19
dd0e15f74cf5884f 417eadafead8896c ceba641bbad961c1 f683f59d323ea7d9

1818353536560740 29628bf65ca464b6 e7a6d0c8b26f37f1 91aff8bd4fc1a3ff
ea7aa664fccd112d d11a24b4d8fb2229 2db62d4c32625953 b493528a9e02c9cf
~~~

From the state `S[i] = 0x0123456789abcdef * (i + 1) mod 2^64`, after 1, 2,
24 and 112 rounds:

~~~
9e93480c55d837a4 b51e8a3da908734d aeed35df10162139 f3fc95bf5e11c079
3bfbbf6b741805c1 b5763b8b25ae18e9 85318d0c46465fdc 85b35052dde26efb

1915849bddb8cd09 8e78d57d541b2691 d885af2926e98ba5 4f746667049c220f
2847751d01d2037c 97146d7fba1afe14 0c249cd97203dba8 a162eaac969fc54d

7037d8f523afb4e5 1b7d3852f06ba6db 4d00c05dd04b1654 8ec6cc811d1d41e6
9d28f9674953b532 a18846993e95b6d6 9e85cdd7ca5b2a86 53b4b86b4bf38fb6

acb5f797168f705b b7bfc9ee8014712a b9ed395af240bc59 abbc334ceedc2534
1bfbc4d415f5bd05 91d119fbe3b67b34 e5de45a800c9ca25 24455bed65511054
~~~

The description in {{candidate}} was checked against the implementation: a
second implementation, written from the text and tables of this document
alone, reproduces these vectors (`tools/check_draft.py` in {{REPO}}).

# Reproducing the Results {#reproducing}

From the repository {{REPO}}:

~~~
lean/certify.sh 2 diff 16 hillclimb/candidate.txt lean/certs/8x8
lean/certify.sh 2 lin 19 hillclimb/candidate.txt lean/certs/8x8
lean/certify3.sh 0 1 2 3 4 5 6 7
~~~

The first two regenerate, solve and check the 2-round certificates at every
start round; the third does the same for the 3-round differential bound,
one start round at a time, and deletes each start's proofs after checking.
CNF hashes and timings are recorded in `hillclimb/certs.tsv` and
`hillclimb/certs3.tsv`.

# Acknowledgments
{:numbered="false"}

The analysis tools, proofs and text were developed with the help of an AI
assistant.
