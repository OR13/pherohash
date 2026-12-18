# PheroHash: a hash permutation from a cellular automaton and a pheromone layer, with SAT-certified trail bounds

*Draft. Experimental and for educational purposes only; makes no security claim.*

## Abstract

(Fill last.) We explore a 512-bit permutation built only from an invertible
degree-3 cellular-automaton rule (Daemen's κ) and a "pheromone" layer
(leak, spread, drift, optional nonlinear hunts) on a 64-cell torus, with
nothing taken from deployed designs. Differential and linear *single-trail*
bounds are obtained by SAT on a relaxed model, and the UNSAT results are
checked by Lean's verified LRAT checker. We report what is proven, what is
only solver output, and what is not covered: clustering and hulls, and any
claim of 128-bit security.

## 1. Introduction

- Goal: learn by building; a hash function whose security claims are each
  proven or labelled evidence; no AES/Keccak-style components.
- Contributions (each with its status):
  1. A design space: κ on cells plus leak/spread/drift/hunts on a torus.
  2. A SAT model whose weights lower-bound real trails; cube-and-conquer
     with known-window pruning.
  3. Lean-checked certificates (2-round at every start round; 3-round
     differential by cubes with a Lean-side coverage enumeration).
  4. A negative finding: the cheap 2-round score is gameable (hunts), caught
     by a 3-round filter.
  5. A list of what remains open.

## 2. Design

(κ, the pheromone layer, geometry, drift period, hunts; the baseline spec
versus the candidate. Source: `rust/src/eco.rs`, `PLAN.md`.)

## 3. Trail bounds by SAT

3.1 The relaxed model: 2 bits per active cell (κ: 2.19 differential, 2
linear), hunts 1 or 2 bits per active AND; sound by construction.
3.2 Composition: w(a+b) ≥ w(a)+w(b); rounds = 2·⌈512 / 2-round bound⌉.
3.3 Pruning with proven shorter windows (Matsui-style), cube-and-conquer.
3.4 Results table (v0, E3, 8×8 candidate): see `hillclimb/certs.tsv`.

## 4. Verification

LRAT proofs checked in Lean (`Certs.lean`, `checkcert`, `checkcubes`).
Table: what Lean checks (CNF unsatisfiable, cube coverage by enumeration)
versus what is trusted (encoder fidelity, pruning argument, composition
arithmetic).

## 5. A gameable score

E3 (hunts) scored 58 rounds on 2 rounds, then failed the 3-round linear
check (62-bit trail vs v0's 110). The relative 3-round filter.

## 6. What the bounds do not cover

- Differentials and hulls: κ has 12–99 output differences per input
  difference, so one model trail stands for many; bounds on single trails do
  not bound their sum.
- Algebraic degree: upper bounds saturate at round 4; no lower bound.
- Other classes (invariants, rotational, sponge-level): not done.
- No 128-bit claim.

## 7. Related work, 8. Conclusion

(Wide-trail strategy; SAT/MILP trail search; LRAT and verified checkers;
cellular-automaton hashing: CellHash/Subhash, Daemen–Govaerts–Vandewalle
PhD work; κ itself.)

## Reproducing

`lean/certify.sh`, `eco cubes` + `lake exe checkcubes`, `eco degree`,
`eco kappa`; hashes in `hillclimb/certs.tsv`.
