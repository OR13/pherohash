import PheroHash.Linear
import PheroHash.Dependence

/-!
# Differential trails of PH-32.unconfirmed and their weight

`Encoder.lean` builds formulas about trails; this file says in Lean what a
differential trail *is*, what the model charges for it, and proves the
first half of the link to the hash: **every real pair of inputs follows a
trail of the model.**

A `Step` is one round of a trail: the difference `a` going into React, the
difference `b` after React and the difference `c` after Hunt. The
difference going into the next round is `lin r c`, the image of `c` under
leak and spread (constants do not change differences).

`Valid` is what the model allows, clause for clause what `Encoder.lean`
writes for a differential trail:

* a cell is active after React exactly when it is active before;
* a hunt changes only its prey row, and a prey bit only where the gate has
  a difference on an input;
* two tied gates (third and fourth hunt, same bit of row 6; see
  `Dependence.lean`) have different output differences.

`weight` is what the model charges: 2 bits for each active cell, 1 bit for
each gate with a difference on an input, and a tied pair as one gate.

Proven here (`real_step`, `real_trail`): for every state `s` and every
difference `d`, the differences that the pair `s`, `s ⊕ d` really goes
through form a valid trail, round after round. So a bound on all valid
trails covers every real pair.

**Not proven here:** that the fraction of states following a given trail is
at most `2 ^ -weight` (the weight half), and that the formulas of
`Encoder.lean` say `Valid` and `weight`. Linear trails are in
`LinTrail.lean`.
-/

namespace PheroHash.Trail

open PheroHash

/-- Number of set bits of a row. -/
def pop (w : Word) : Nat := ((List.range 16).filter fun i => w.getLsbD i).length

/-- Bit `c` is set when cell `c` has a difference in some chemical. -/
def activeCells (d : State) : Word :=
  row d 0 ||| row d 1 ||| row d 2 ||| row d 3 ||| row d 4 ||| row d 5 ||| row d 6 ||| row d 7

/-- One round of a differential trail: the difference before React, after
React, and after Hunt. -/
structure Step where
  a : State
  b : State
  c : State

/-- The difference a hunt writes into its prey row `i`. -/
def out (t : Step) (i : Nat) : Word := row t.c i ^^^ row t.b i

/-! The gates with a difference on an input, one bit per cell, for the four
hunts in order. The third hunt reads row 7 after the first has written it,
and the fourth reads row 5 after the third has, so those come from `c`. -/

def gates0 (t : Step) : Word := move (row t.b 0) (0, 0) ||| move (row t.b 1) (-2, -1)
def gates1 (t : Step) : Word := move (row t.b 2) (0, -1) ||| move (row t.b 3) (-1, -1)
def gates2 (t : Step) : Word := move (row t.b 6) (0, -1) ||| move (row t.c 7) (-1, 0)
def gates3 (t : Step) : Word := move (row t.c 5) (1, 1) ||| move (row t.b 6) (0, -2)

/-- Tied pairs, one bit per cell of the fourth hunt: the bit of row 6 that
this gate and a gate of the third hunt both read has no difference, and
the other input of each of the two gates has one. -/
def tied (t : Step) : Word :=
  move (row t.c 5) (1, 1) &&& ~~~ move (row t.b 6) (0, -2) &&&
    move (move (row t.c 7) (-1, 0) &&& ~~~ move (row t.b 6) (0, -1)) (0, -1)

/-- What the model allows in one round. -/
structure Valid (t : Step) : Prop where
  cells : activeCells t.b = activeCells t.a
  keep0 : row t.c 0 = row t.b 0
  keep2 : row t.c 2 = row t.b 2
  keep3 : row t.c 3 = row t.b 3
  keep6 : row t.c 6 = row t.b 6
  gate0 : out t 7 &&& ~~~ gates0 t = 0
  gate1 : out t 1 &&& ~~~ gates1 t = 0
  gate2 : out t 5 &&& ~~~ gates2 t = 0
  gate3 : out t 4 &&& ~~~ gates3 t = 0
  ties : tied t &&& ~~~ (out t 4 ^^^ move (out t 5) (0, -1)) = 0

/-- Bits charged for React: 2 for each active cell. -/
def reactWeight (t : Step) : Nat := 2 * pop (activeCells t.a)

/-- Bits charged for Hunt: 1 for each gate with a difference on an input,
a tied pair counted as one gate. -/
def huntWeight (t : Step) : Nat :=
  pop (gates0 t) + pop (gates1 t) + pop (gates2 t) + pop (gates3 t) - pop (tied t)

def weight (t : Step) : Nat := reactWeight t + huntWeight t

/-- The difference going into the next round: leak and spread of the
difference after Hunt. -/
def lin (r : Nat) (c : State) : State := spreadStep r (leakStep r c)

/-- A trail starting at round `r`: every round is valid and each round's
input difference is the image of the one before. -/
def Chain : Nat → List Step → Prop
  | _, [] => True
  | _, [t] => Valid t
  | r, t :: u :: rest => Valid t ∧ u.a = lin r t.c ∧ Chain (r + 1) (u :: rest)

/-- The weight of a trail. -/
def total (l : List Step) : Nat := (l.map weight).sum

/-! ## Real pairs follow valid trails -/

theorem xorState_cancel (u v : State) : xorState u (xorState v u) = v := by
  apply ext_rows
  intro j _
  rw [row_xorState, row_xorState]
  generalize row u j = x; generalize row v j = y
  bv_decide

/-- The round of the trail that the pair `s`, `s ⊕ d` really follows. -/
def realStep (s d : State) : Step where
  a := d
  b := xorState (react (xorState s d)) (react s)
  c := xorState (hunt (react (xorState s d))) (hunt (react s))

theorem row_react (u : State) (i : Nat) (hi : i < 8) :
    row (react u) i = row u i ^^^ (~~~ row u (i + 1) &&& row u (i + 2))
      ^^^ (~~~ row u (i + 1) &&& ~~~ row u (i + 3) &&& row u (i + 4)) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [row, react, Vector.getD, Vector.get] <;> rfl

/-- React keeps the active cells of a difference: κ is a bijection on each
cell, so a cell differs after React exactly when it differs before. -/
theorem react_cells (s d : State) :
    activeCells (xorState (react (xorState s d)) (react s)) = activeCells d := by
  simp only [activeCells, row_xorState, row_react _ _ (by decide : 0 < 8),
    row_react _ _ (by decide : 1 < 8), row_react _ _ (by decide : 2 < 8),
    row_react _ _ (by decide : 3 < 8), row_react _ _ (by decide : 4 < 8),
    row_react _ _ (by decide : 5 < 8), row_react _ _ (by decide : 6 < 8),
    row_react _ _ (by decide : 7 < 8)]
  have e : ∀ k, row s (k + 8) = row s k := fun k => by simp [row]
  have e' : ∀ k, row d (k + 8) = row d k := fun k => by simp [row]
  simp only [Nat.reduceAdd, e 0, e 1, e 2, e 3, e' 0, e' 1, e' 2, e' 3]
  generalize row s 0 = a0; generalize row s 1 = a1; generalize row s 2 = a2
  generalize row s 3 = a3; generalize row s 4 = a4; generalize row s 5 = a5
  generalize row s 6 = a6; generalize row s 7 = a7
  generalize row d 0 = d0; generalize row d 1 = d1; generalize row d 2 = d2
  generalize row d 3 = d3; generalize row d 4 = d4; generalize row d 5 = d5
  generalize row d 6 = d6; generalize row d 7 = d7
  bv_decide

set_option maxHeartbeats 4000000 in
/-- Hunt, for any state `x` and any difference `e` going in: the
difference coming out obeys every clause of the model. -/
theorem hunt_valid (x e : State) (a : State) (ha : activeCells e = activeCells a) :
    Valid ⟨a, e, xorState (hunt (xorState x e)) (hunt x)⟩ := by
  constructor <;> (try exact ha) <;>
    (simp only [out, gates0, gates1, gates2, gates3, tied, hunt, hunts, List.foldl,
        row_setRow, row_xorState]
     simp [move]
     generalize row x 0 = a0; generalize row x 1 = a1; generalize row x 2 = a2
     generalize row x 3 = a3; generalize row x 4 = a4; generalize row x 5 = a5
     generalize row x 6 = a6; generalize row x 7 = a7
     generalize row e 0 = d0; generalize row e 1 = d1; generalize row e 2 = d2
     generalize row e 3 = d3; generalize row e 4 = d4; generalize row e 5 = d5
     generalize row e 6 = d6; generalize row e 7 = d7
     bv_decide)

/-- **Every real pair follows a valid round**, and its difference after
the round is `lin r` of the trail's `c`. -/
theorem real_step (r : Nat) (s d : State) :
    Valid (realStep s d) ∧
      round r (xorState s d) = xorState (round r s) (lin r (realStep s d).c) := by
  constructor
  · have h := hunt_valid (react s) (xorState (react (xorState s d)) (react s)) d (react_cells s d)
    rw [xorState_cancel] at h
    exact h
  · show addConstant r (spreadStep r (leakStep r (hunt (react (xorState s d))))) = _
    have e : hunt (react (xorState s d))
        = xorState (hunt (react s)) (xorState (hunt (react (xorState s d))) (hunt (react s))) :=
      (xorState_cancel _ _).symm
    rw [e, afterHunt_xor]
    rfl

/-- The trail that the pair `s`, `s ⊕ d` really follows over `n` rounds
starting at round `r`. -/
def realTrail : Nat → Nat → State → State → List Step
  | _, 0, _, _ => []
  | r, n + 1, s, d =>
    realStep s d :: realTrail (r + 1) n (round r s) (lin r (realStep s d).c)

/-- **Every real pair follows a valid trail**, over any number of rounds
from any start round. -/
theorem real_trail (n : Nat) : ∀ r s d, Chain r (realTrail r n s d) := by
  induction n with
  | zero => intro r s d; trivial
  | succ n ih =>
    intro r s d
    cases n with
    | zero => exact (real_step r s d).1
    | succ m => exact ⟨(real_step r s d).1, rfl, ih (r + 1) _ _⟩

/-! ## The case of `Dependence.lean`

The difference of `hunt_dependence`: one bit in row 7 and one in row 5
going into Hunt, and one more bit in row 4 coming out. Two gates have a
difference on an input and they are tied, so the model charges 1 bit:
what `hunt_dependence` proves the real cost to be. -/

def depB : State := #v[0, 0, 0, 0, 0, 0x0400, 0, 0x0001]
def depC : State := #v[0, 0, 0, 0, 0x8000, 0x0400, 0, 0x0001]
def depStep : Step := ⟨depB, depB, depC⟩

theorem dep_gates : pop (gates2 depStep) = 1 ∧ pop (gates3 depStep) = 1 ∧
    pop (tied depStep) = 1 ∧ huntWeight depStep = 1 ∧ weight depStep = 5 := by
  decide

/-- The model refuses the same input difference with no new bit in row 4:
tied gates cannot both keep their output unchanged. -/
theorem dep_refused : tied ⟨depB, depB, depB⟩ &&&
    ~~~ (out ⟨depB, depB, depB⟩ 4 ^^^ move (out ⟨depB, depB, depB⟩ 5) (0, -1)) ≠ 0 := by
  decide

end PheroHash.Trail
