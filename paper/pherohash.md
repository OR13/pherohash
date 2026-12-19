# PheroHash: a permutation from a cellular automaton and a pheromone layer, with Lean-checked SAT trail bounds

*Working draft. Experimental and for educational purposes only. This paper
makes no security claim, in particular no claim of 128-bit security.*

## Abstract

We explore a 512-bit permutation built only from an invertible degree-3
cellular-automaton rule (Daemen's κ) and a "pheromone" layer (leak, spread,
drift and optional nonlinear "hunts") on a 64-cell torus, avoiding the
components of deployed designs. Differential and linear *single-trail* bounds
come from a relaxed SAT model; the UNSAT results are checked by Lean's
verified LRAT checker. For the best 8×8 design, 2-round bounds of 16 bits
(differential) and 19 bits (linear) hold at all 8 start rounds of its drift
period, and a 3-round differential bound of 31 bits holds at all 8 start
rounds (343 cubes each), all checked in Lean. The same work shows that a cheap 2-round
score can be gamed by nonlinear hunts, and states plainly what is not
covered: clustering and hulls for designs with hunts, composition of
windows, algebraic attacks, and any security claim.

## 1. Introduction

The goal is to learn by building a hash permutation whose every security
statement is either proven or labelled as evidence, and whose components do
not come from AES, Keccak or similar. We use a sponge (rate 256, capacity
256, 512-bit state) over a permutation made from two ideas: an **automaton**
(κ, reacting inside each 8-cell column) and a **pheromone** layer (chemicals
leaking between rows and spreading along trails).

Contributions, with their status:

1. A design space (geometry, leak, spread, drift, hunts) and a hill climb
   over it scored by proven bounds. *Done; the climb is searched, the
   scores are proven.*
2. A SAT model of differential and linear trails whose weights lower-bound
   real trails, with window pruning and cube-and-conquer. *Tested in Rust.*
3. LRAT certificates checked in Lean: 2-round bounds at every start round,
   and a 3-round bound by cubes with a Lean-side coverage enumeration.
   *Checked; the CNF encoder is trusted.*
4. A negative result: the 2-round score is gameable (Section 5).
5. A sound cluster-aware weight for hunt-free 2-round windows (Section 6).

## 2. The permutation

State: 8 rows × 64 cells (a 64-bit word per row). One round is κ on every
column (a ring of 8 cells, one per row), then the pheromone layer, then a
round constant.

κ on a ring: y_i = x_i ⊕ (¬x_(i+1) ∧ x_(i+2)) ⊕ (¬x_(i+1) ∧ ¬x_(i+3) ∧
x_(i+4)), a bijection on rings whose size is not a multiple of 6.
Exact tables (Lean, `Tables.lean`): best differential probability 56/256
(2^-2.19), best |correlation| 1/2, and 12 to 99 possible output differences
per input difference.

Pheromone layer, in order: *hunts* (prey ^= move(pred) ∧ ¬move(other)),
*leak* (row k feeds row k+jump from the cells at given moves), *spread*
(each row XORs moved copies of itself). Moves are on a torus (ring 64, 8×8,
or 4×4×4); moves **drift** by a per-row offset every round, giving a period.
Every step is invertible by construction.

The 8×8 candidate (period 8, jump 3, four hunts), as text:

```
geo=8x8 jump=3 leak=1.-3;2.2,1.-4;2.3,-4.-1;-4.-4,2.-1,2.-4;-3.-3,2.-3;2.0;-2.0,-4.2,1.-1;1.0,1.-4,-3.-2 ldrift=2.-2;0.0;0.0;0.0;-1.3;-1.-3;0.0;0.0 spread=2.0,1.-1,-4.3,1.1;-4.-2,0.-4;1.-1,3.-1;3.2,-2.-4,-2.2,1.-2;3.1,-4.1,-4.3,-1.-3;-1.0,-4.1,-1.3,2.2;-1.1,3.-3;-3.0,1.2 sdrift=2.-4;0.0;0.0;-1.3;1.-3;3.-3;-1.-1;0.0 hunt=3/1/-4.3/5/3.2;0/1/2.3/4/1.-3;3/5/-2.-4/0/3.1;7/0/2.-2/1/-2.0
```

## 3. Trail bounds by SAT

**Model.** A trail is a sequence of difference (or mask) vectors. κ preserves
whether a cell is active; the model charges 2 bits per active cell (κ's true
minimum is 2.19 differential, 2 linear) and 1 (differential) or 2 (linear)
bits per active hunt AND. Real pairs always satisfy the model, so a model
bound lower-bounds every real trail. The linear model is the exact transpose.

**Composition.** Weights add over disjoint windows, so a proven r-round bound
w gives ≥ 2⌈512/w⌉ rounds for a 512-bit single-trail bound.

**Search.** Sequential-counter weight constraints in CaDiCaL (the copy
bundled with Lean); proven shorter-window bounds cap prefix and suffix
weights (Matsui-style); for 3 rounds, cube-and-conquer over per-round
active-cell counts, pruned by the 2-round bound. No step maps a nonzero state
to zero, so every round of a trail is active; that makes the pruning sound.

**Results** (proven; start rounds as noted):

| Design | 2-round diff / lin bits | Rounds for 512 bits | 3-round differential |
|---|---|---|---|
| v0 (ring, no hunts) | 12 / 18 | 86 | ≥ 23 proven; a 30-bit trail exists, so its minimum is ≤ 30 |
| E3 (ring, hunts) | 18 / 18 | 58 (2-round score only; fails the 3-round linear check) | ≥ 31 proven; a 62-bit 3-round linear trail exists |
| 8×8 candidate | 16 / 19, all 8 start rounds | 64 (2-round score); 56 with the 3-round differential bound | ≥ 31 proven, all 8 start rounds |

The 8×8 candidate's proven 3-round differential minimum (≥ 31) exceeds v0's
(≤ 30), so it is strictly better on 3-round differential trails at every
start round. Details in `hillclimb/JOURNAL.md`.

## 4. Verification in Lean

CaDiCaL writes an LRAT proof; `Std.Tactic.BVDecide.Reflect.verifyCert`
(the `bv_decide` checker, with `verifyCert_correct`) checks it. We check:

| Result | Certificates | Cost |
|---|---|---|
| 2-round differential ≥ 16, 8 start rounds | 8/8 | 10 GB proofs, 509 s solve, 340 s check |
| 2-round linear ≥ 19, 8 start rounds | 8/8 | 35 GB, 1764 s, 1064 s |
| 3-round differential ≥ 31, 8 start rounds | 8 × 343/343 cubes | per start: 172-183 GB, 2368-3340 s, 4680-6239 s, 26 GB RAM |

`checkcubes` enumerates the cube vectors itself in Lean and requires a
checked proof for every one the pruning rule keeps. Negative tests are
rejected: a deleted proof, a wrong bound, a CNF with a clause removed.

**Trusted, not proven:** that the Rust encoder's CNF is the trail model
(tested, not verified), the cube-pruning argument (prose), and the arithmetic
that composes windows.

## 5. A gameable score

Scoring candidates on 2 rounds alone let hunts "win": E3 reached 58 rounds
(18/18) but has a 62-bit 3-round linear trail against v0's 110-bit lightest
found. A relative 3-round filter (a candidate may not have lighter 3-round
trails than the best so far) removed the artifact; redone, E3 showed no gain.
The 8×8 climb used this filter and still reached 64 rounds. The lesson for
proof-driven design: score on at least one more round than the windows you
compose.

## 6. What single-trail bounds do not cover

**Clustering and hulls.** κ has up to 99 output differences per input
difference, so one model trail stands for many. For a **hunt-free** design,
Cauchy-Schwarz over κ's exact tables bounds a 2-round window (κ, linear
layer, κ): differential probability ≤ 2^-(1.486 m) and ELP ≤ 2^-(1.293 m)
for m active cells (the model uses 2 per cell); for v0, ≤ 2^-8.9 and 2^-11.6
per 2 rounds. This does not apply to hunts (the sums involve state values),
nor does it compose across windows. A rough, unproven haircut puts the 8×8
candidate near 88 rounds.

**Algebraic degree.** A sound per-bit degree upper bound saturates at 511
after 4 rounds for the candidate (3, 18, 114, 511). An upper bound that
saturates proves nothing about the true degree; a division-property model
would be needed.

**Symmetry.** The pheromone layer commutes with all 63 cell translations;
the round constants change under every nonzero translation in every round.
The round function has period 24 (constants) and 8 (drift).

**Sponge level.** Generic collision and preimage resistance and
indifferentiability near 2^128 hold only if the permutation is ideal
(Bertoni et al.). Inside-out and rebound attacks are not analysed beyond the
factor 2 in the round count.

**Round count (provisional).** Single-trail figure 56: the 2-round linear
bound gives 2·⌈512/19⌉ = 56, and the 3-round differential bound gives
3·⌈512/31⌉ = 51. With a factor 2, 112 rounds. Not a security claim.

## 6a. Reduced-round tests

Run on this machine (`rust/examples/reduced.rs`, results in
`hillclimb/reduced.txt`). Evidence only. Single-bit and whole-cell flips
(512x512 and 64x512 input/output pairs) show bias well above noise at 1-2
rounds and none from 3 rounds (worst deviation 4.1-5.0 sigma, which is what
noise gives). Random 16- and 24-bit cube sums vanish at 2 rounds, as the
degree bound (18) predicts, and look random from 3 rounds. These tests find
only crude structure. They say nothing about the 56-112 rounds of the
candidate, so the margin between "no crude test fails" (3 rounds) and the
single-trail figure (56) is large and unexplained by these tests.

## 7. Limitations (summary)

| Claim | Status |
|---|---|
| 2-round diff ≥ 16 and lin ≥ 19, all start rounds | Lean-checked CNF unsatisfiability; encoder trusted |
| 3-round diff ≥ 31, all start rounds | Lean-checked per cube plus coverage enumeration; encoder and pruning trusted |
| 3-round linear | not done (out of reach of the current method on this machine) |
| Differentials and hulls with hunts; composition of windows | open |
| Degree: no lower bound; invariants beyond translations | open |
| 128-bit security | **not claimed** |

## 7a. Scope of this work and requests for help

Everything here was run on one laptop-class machine (10 cores, 64 GB RAM,
about 400 GB disk), by one author and an AI assistant, with no access to
larger hardware. That limits what could be shown:

- A 3-round differential certificate takes about 50 minutes to solve and
  90 to check, and produces up to about 183 GB of proof, per start round;
  the 8 start rounds took about 19 hours (`hillclimb/certs3.tsv`).
- The 3-round linear bound, hunt-aware clustering bounds, a division
  property model, and any search for rebound or inside-out attacks on the
  sponge did not fit.
- No outside cryptanalyst has reviewed the design.

We ask readers with more compute or expertise to help with: (1) 3-round and
longer linear and differential certificates, (2) bounds that include the
hunts, (3) division-property or other degree analysis, (4) collision and
rebound attacks on reduced rounds, and (5) review of the trail model and the
CNF encoder (trusted Rust). Any break, at any round count, is a useful
result: please report it.

## 8. Related work

Wide-trail strategy (Daemen and Rijmen); branch-and-bound trail search
(Matsui, 1994); SAT trail search with cardinality constraints (Sinz, 2005,
sequential counters); LRAT proofs (Cruz-Filipe et al., 2017) and a verified
checker used by Lean's `bv_decide`; the sponge and its indifferentiability
(Bertoni et al., 2008); cellular-automaton hashing and κ (Daemen, 1995 and
later; Kriepke and Kyureghyan on bijectivity). (References to be completed
and checked before submission.)

## 9. Reproducing

`lean/certify.sh`; `eco cubes` and `lake exe checkcubes`; `eco degree`,
`eco kappa`, `eco symmetry`; certificate hashes in `hillclimb/certs.tsv`;
journal in `hillclimb/JOURNAL.md`; road map in `PLAN.md`.
