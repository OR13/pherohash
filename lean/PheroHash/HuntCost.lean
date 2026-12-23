import PheroHash.LinTrail

/-!
# The exact differential cost of Hunt, tied gates included (PH-32)

`Trail.lean` charges the Hunt step of a differential trail 1 bit for each
gate with a difference on an input, and a tied pair of gates as one gate
(`huntWeight`). This file proves that this is the exact cost, for
differences.

Take a round `t` of a trail that the model allows (`Valid t`), with the
difference `t.b` going into Hunt and `t.c` coming out. A state `x`
*follows* it when `x` and `x ⊕ t.b` come out of Hunt with the difference
`t.c`. The theorems:

* `follows_iff`: `x` follows exactly when certain bits of `coords t x`
  have certain values: the bits `fixedBits t`, the values `fixedVals t`.
* `coords t` is a bijection of the states (`coords_inv`, `inv_coords`).
* `fixed_count`: the number of fixed bits is `huntWeight t`.
* `fixed_consistent`: no value is asked of a bit that is not fixed, so
  the conditions can be met.

Fixing `w` bits of a state leaves `2 ^ (128 - w)` of the `2 ^ 128`
states. So a valid Hunt step is followed by exactly the fraction
`2 ^ -huntWeight` of all states: active gates minus tied pairs. The corresponding exact count is proved in
`Security/LocalCounts.lean` (`hunt_exact_power`). A step that is not `Valid` is followed by no state
(`Trail.hunt_valid`).

How it works. Each gate with a difference on an input turns into one
equation on the state: "other bit = ..." or "predator bit = ...", or
"predator bit XOR other bit = ..." when both inputs have a difference.
`coords` first replaces rows 7 and 5 by what the hunts that read them
see (`seen`), then adds one input bit into the other where both have a
difference (`shear`), so that every equation is about one bit. Two
equations are about the same bit exactly for a tied pair, and then
`Valid` makes them agree.

**Not proven here:** the same for masks. A tied pair of a linear trail is
two trails whose correlations add or cancel; that needs sums of
correlations, which are formalized separately in `Security/LinearComposition.lean`.
-/

namespace PheroHash.HuntCost

open PheroHash PheroHash.Trail PheroHash.LinTrail

/-- A state from its eight rows. -/
def mk (r0 r1 r2 r3 r4 r5 r6 r7 : Word) : State := #v[r0, r1, r2, r3, r4, r5, r6, r7]

theorem row_mk (r0 r1 r2 r3 r4 r5 r6 r7 : Word) :
    row (mk r0 r1 r2 r3 r4 r5 r6 r7) 0 = r0 ∧ row (mk r0 r1 r2 r3 r4 r5 r6 r7) 1 = r1 ∧
    row (mk r0 r1 r2 r3 r4 r5 r6 r7) 2 = r2 ∧ row (mk r0 r1 r2 r3 r4 r5 r6 r7) 3 = r3 ∧
    row (mk r0 r1 r2 r3 r4 r5 r6 r7) 4 = r4 ∧ row (mk r0 r1 r2 r3 r4 r5 r6 r7) 5 = r5 ∧
    row (mk r0 r1 r2 r3 r4 r5 r6 r7) 6 = r6 ∧ row (mk r0 r1 r2 r3 r4 r5 r6 r7) 7 = r7 := by
  simp [row, mk, Vector.getD]

/-! ## The differences at the gates, one bit per cell -/

def dP0 (t : Step) : Word := move (row t.b 0) (0, 0)
def dO0 (t : Step) : Word := move (row t.b 1) (-2, -1)
def dP1 (t : Step) : Word := move (row t.b 2) (0, -1)
def dO1 (t : Step) : Word := move (row t.b 3) (-1, -1)
def dP2 (t : Step) : Word := move (row t.b 6) (0, -1)
def dO2 (t : Step) : Word := move (row t.c 7) (-1, 0)
def dP3 (t : Step) : Word := move (row t.c 5) (1, 1)
def dO3 (t : Step) : Word := move (row t.b 6) (0, -2)

/-! ## The coordinates -/

/-- Rows 7 and 5 replaced by what the third and fourth hunts read: row 7
after the first hunt, row 5 after the third. -/
def seen (x : State) : State := LinTrail.huntStep (huntAt 2) (LinTrail.huntStep (huntAt 0) x)

def seenInv (y : State) : State := LinTrail.huntStep (huntAt 0) (LinTrail.huntStep (huntAt 2) y)

/-- Where both inputs of a gate have a difference, add the one input bit
into the other. Rows 1, 3, 7 and 5 change; rows 0, 2 and 6 are read. -/
def shear (t : Step) (y : State) : State :=
  mk (row y 0)
    (row y 1 ^^^ move (dP0 t &&& dO0 t &&& move (row y 0) (0, 0)) (2, 1))
    (row y 2)
    (row y 3 ^^^ move (dP1 t &&& dO1 t &&& move (row y 2) (0, -1)) (1, 1))
    (row y 4)
    (row y 5 ^^^ move (dP3 t &&& dO3 t &&& move (row y 6) (0, -2)) (-1, -1))
    (row y 6)
    (row y 7 ^^^ move (dP2 t &&& dO2 t &&& move (row y 6) (0, -1)) (1, 0))

def coords (t : Step) (x : State) : State := shear t (seen x)

def coordsInv (t : Step) (w : State) : State := seenInv (shear t w)

/-- The bits of `coords t x` that following the step fixes. -/
def fixedBits (t : Step) : State :=
  mk (move (~~~ dP0 t &&& dO0 t) (0, 0))
    (move (dP0 t) (2, 1))
    (move (~~~ dP1 t &&& dO1 t) (0, 1))
    (move (dP1 t) (1, 1))
    0
    (move (dO3 t) (-1, -1))
    (move (~~~ dP2 t &&& dO2 t) (0, 1) ||| move (dP3 t &&& ~~~ dO3 t) (0, 2))
    (move (dP2 t) (1, 0))

/-- The values those bits must have. -/
def fixedVals (t : Step) : State :=
  mk (move (~~~ dP0 t &&& dO0 t &&& out t 7) (0, 0))
    (move (dP0 t &&& (out t 7 ^^^ ~~~ dO0 t)) (2, 1))
    (move (~~~ dP1 t &&& dO1 t &&& out t 1) (0, 1))
    (move (dP1 t &&& (out t 1 ^^^ ~~~ dO1 t)) (1, 1))
    0
    (move (dO3 t &&& out t 4) (-1, -1))
    (move (~~~ dP2 t &&& dO2 t &&& out t 5) (0, 1) |||
      move (dP3 t &&& ~~~ dO3 t &&& ~~~ out t 4) (0, 2))
    (move (dP2 t &&& (out t 5 ^^^ ~~~ dO2 t)) (1, 0))

/-- The state `x` follows the Hunt step of `t`. -/
def Follows (t : Step) (x : State) : Prop :=
  xorState (hunt (xorState x t.b)) (hunt x) = t.c

/-- The fixed bits of `w` have their values. -/
def Fixed (t : Step) (w : State) : Prop :=
  row w 0 &&& row (fixedBits t) 0 = row (fixedVals t) 0 ∧
  row w 1 &&& row (fixedBits t) 1 = row (fixedVals t) 1 ∧
  row w 2 &&& row (fixedBits t) 2 = row (fixedVals t) 2 ∧
  row w 3 &&& row (fixedBits t) 3 = row (fixedVals t) 3 ∧
  row w 4 &&& row (fixedBits t) 4 = row (fixedVals t) 4 ∧
  row w 5 &&& row (fixedBits t) 5 = row (fixedVals t) 5 ∧
  row w 6 &&& row (fixedBits t) 6 = row (fixedVals t) 6 ∧
  row w 7 &&& row (fixedBits t) 7 = row (fixedVals t) 7

theorem state_eq_rows (s u : State) :
    s = u ↔ (row s 0 = row u 0 ∧ row s 1 = row u 1 ∧ row s 2 = row u 2 ∧ row s 3 = row u 3 ∧
      row s 4 = row u 4 ∧ row s 5 = row u 5 ∧ row s 6 = row u 6 ∧ row s 7 = row u 7) := by
  constructor
  · intro h; subst h; simp
  · intro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    apply ext_rows
    intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The exact condition for following a valid Hunt step**: the fixed
bits of `coords t x` have their values. -/
theorem follows_iff (t : Step) (hv : Valid t) (x : State) :
    Follows t x ↔ Fixed t (coords t x) := by
  obtain ⟨_, k0, k2, k3, k6, g0, g1, g2, g3, ties⟩ := hv
  revert k0 k2 k3 k6 g0 g1 g2 g3 ties
  rw [Follows, state_eq_rows]
  simp only [Fixed, coords, shear, seen, fixedBits, fixedVals, row_mk, dP0, dO0, dP1, dO1, dP2,
    dO2, dP3, dO3, out, gates0, gates1, gates2, gates3, Trail.tied, LinTrail.huntStep, huntAt, hunts,
    hunt, List.foldl, List.getD_cons_zero, List.getD_cons_succ, row_setRow, row_xorState]
  simp [move]
  generalize row x 0 = x0; generalize row x 1 = x1; generalize row x 2 = x2; generalize row x 3 = x3; generalize row x 4 = x4; generalize row x 5 = x5; generalize row x 6 = x6; generalize row x 7 = x7
  generalize row t.b 0 = b0; generalize row t.b 1 = b1; generalize row t.b 2 = b2; generalize row t.b 3 = b3; generalize row t.b 4 = b4; generalize row t.b 5 = b5; generalize row t.b 6 = b6; generalize row t.b 7 = b7
  generalize row t.c 0 = c0; generalize row t.c 1 = c1; generalize row t.c 2 = c2; generalize row t.c 3 = c3; generalize row t.c 4 = c4; generalize row t.c 5 = c5; generalize row t.c 6 = c6; generalize row t.c 7 = c7
  bv_decide

/-! ## The coordinates are a bijection -/

set_option maxRecDepth 100000 in
theorem seenInv_seen (x : State) : seenInv (seen x) = x := by
  rw [state_eq_rows]
  simp only [seen, seenInv, LinTrail.huntStep, huntAt, hunts, List.getD_cons_zero,
    List.getD_cons_succ, row_setRow]
  simp [move]
  generalize row x 0 = x0; generalize row x 1 = x1; generalize row x 2 = x2; generalize row x 3 = x3; generalize row x 4 = x4; generalize row x 5 = x5; generalize row x 6 = x6; generalize row x 7 = x7
  bv_decide

set_option maxRecDepth 100000 in
theorem seen_seenInv (x : State) : seen (seenInv x) = x := by
  rw [state_eq_rows]
  simp only [seen, seenInv, LinTrail.huntStep, huntAt, hunts, List.getD_cons_zero,
    List.getD_cons_succ, row_setRow]
  simp [move]
  generalize row x 0 = x0; generalize row x 1 = x1; generalize row x 2 = x2; generalize row x 3 = x3; generalize row x 4 = x4; generalize row x 5 = x5; generalize row x 6 = x6; generalize row x 7 = x7
  bv_decide

set_option maxRecDepth 100000 in
theorem shear_shear (t : Step) (y : State) : shear t (shear t y) = y := by
  rw [state_eq_rows]
  simp only [shear, row_mk]
  generalize row y 0 = y0; generalize row y 1 = y1; generalize row y 2 = y2; generalize row y 3 = y3; generalize row y 4 = y4; generalize row y 5 = y5; generalize row y 6 = y6; generalize row y 7 = y7
  generalize dP0 t = p0; generalize dO0 t = o0; generalize dP1 t = p1; generalize dO1 t = o1
  generalize dP2 t = p2; generalize dO2 t = o2; generalize dP3 t = p3; generalize dO3 t = o3
  simp [move]
  bv_decide

theorem coords_inv (t : Step) (x : State) : coordsInv t (coords t x) = x := by
  rw [coordsInv, coords, shear_shear, seenInv_seen]

theorem inv_coords (t : Step) (w : State) : coords t (coordsInv t w) = w := by
  rw [coordsInv, coords, seen_seenInv, shear_shear]

/-! ## The conditions can be met -/

set_option maxRecDepth 100000 in
/-- No value is asked of a bit that is not fixed, and where two gates fix
the same bit (a tied pair) they ask the same value. -/
theorem fixed_consistent (t : Step) (hv : Valid t) : Fixed t (fixedVals t) := by
  obtain ⟨_, k0, k2, k3, k6, g0, g1, g2, g3, ties⟩ := hv
  revert k0 k2 k3 k6 g0 g1 g2 g3 ties
  simp only [Fixed, fixedBits, fixedVals, row_mk, dP0, dO0, dP1, dO1, dP2,
    dO2, dP3, dO3, out, gates0, gates1, gates2, gates3, Trail.tied]
  simp [move]
  generalize row t.b 0 = b0; generalize row t.b 1 = b1; generalize row t.b 2 = b2; generalize row t.b 3 = b3; generalize row t.b 4 = b4; generalize row t.b 5 = b5; generalize row t.b 6 = b6; generalize row t.b 7 = b7
  generalize row t.c 0 = c0; generalize row t.c 1 = c1; generalize row t.c 2 = c2; generalize row t.c 3 = c3; generalize row t.c 4 = c4; generalize row t.c 5 = c5; generalize row t.c 6 = c6; generalize row t.c 7 = c7
  bv_decide

/-! ## Counting the fixed bits -/

theorem all_words (p : Word → Bool)
    (h : (List.range 65536).all (fun n => p (BitVec.ofNat 16 n)) = true) (w : Word) :
    p w = true := by
  have k := List.all_eq_true.mp h w.toNat (List.mem_range.mpr w.isLt)
  simpa using k

/-- A move permutes the bits of a row, so it keeps their number. -/
theorem pop_move (w : Word) :
    pop (move w (0, 0)) = pop w ∧ pop (move w (2, 1)) = pop w ∧ pop (move w (0, 1)) = pop w ∧
    pop (move w (1, 1)) = pop w ∧ pop (move w (-1, -1)) = pop w ∧ pop (move w (0, 2)) = pop w ∧
    pop (move w (1, 0)) = pop w := by
  have h := all_words (fun w =>
    pop (move w (0, 0)) == pop w && pop (move w (2, 1)) == pop w &&
    pop (move w (0, 1)) == pop w && pop (move w (1, 1)) == pop w &&
    pop (move w (-1, -1)) == pop w && pop (move w (0, 2)) == pop w &&
    pop (move w (1, 0)) == pop w) (by native_decide) w
  simpa [and_assoc] using h

theorem pop_or (a b : Word) : pop (a ||| b) + pop (a &&& b) = pop a + pop b := by
  unfold pop
  generalize List.range 16 = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and] at ih
    simp only [List.filter_cons, BitVec.getLsbD_or, BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> simp <;> omega

theorem pop_zero : pop 0 = 0 := by decide

/-- The gates with a difference on an input: those with one on the first
input, and the rest. -/
theorem pop_split (p o : Word) : pop (p ||| o) = pop p + pop (~~~ p &&& o) := by
  have h := pop_or p (~~~ p &&& o)
  have e1 : p ||| (~~~ p &&& o) = p ||| o := by bv_decide
  have e2 : p &&& (~~~ p &&& o) = 0 := by bv_decide
  rw [e1, e2, pop_zero] at h
  omega

/-- The number of fixed bits. -/
def fixedCount (t : Step) : Nat :=
  pop (row (fixedBits t) 0) + pop (row (fixedBits t) 1) + pop (row (fixedBits t) 2) +
  pop (row (fixedBits t) 3) + pop (row (fixedBits t) 4) + pop (row (fixedBits t) 5) +
  pop (row (fixedBits t) 6) + pop (row (fixedBits t) 7)

set_option maxRecDepth 100000 in
/-- **The number of fixed bits is the weight the model charges**: the
gates with a difference on an input, less the tied pairs. -/
theorem fixed_count (t : Step) : fixedCount t = huntWeight t := by
  have s0 := pop_split (dP0 t) (dO0 t)
  have s1 := pop_split (dP1 t) (dO1 t)
  have s2 := pop_split (dP2 t) (dO2 t)
  have s3 := pop_split (dO3 t) (dP3 t)
  have c3 : dO3 t ||| dP3 t = dP3 t ||| dO3 t := by
    generalize dO3 t = a; generalize dP3 t = b; bv_decide
  have c3' : ~~~ dO3 t &&& dP3 t = dP3 t &&& ~~~ dO3 t := by
    generalize dO3 t = a; generalize dP3 t = b; bv_decide
  rw [c3, c3'] at s3
  have o6 := pop_or (move (~~~ dP2 t &&& dO2 t) (0, 1)) (move (dP3 t &&& ~~~ dO3 t) (0, 2))
  have tie : move (~~~ dP2 t &&& dO2 t) (0, 1) &&& move (dP3 t &&& ~~~ dO3 t) (0, 2)
      = move (Trail.tied t) (0, 2) := by
    simp only [Trail.tied, dP2, dO2, dP3, dO3]
    generalize row t.b 6 = b6; generalize row t.c 5 = c5; generalize row t.c 7 = c7
    simp [move]
    bv_decide
  rw [tie] at o6
  have e0 : gates0 t = dP0 t ||| dO0 t := rfl
  have e1 : gates1 t = dP1 t ||| dO1 t := rfl
  have e2 : gates2 t = dP2 t ||| dO2 t := rfl
  have e3 : gates3 t = dP3 t ||| dO3 t := rfl
  simp only [fixedCount, fixedBits, row_mk, Trail.huntWeight, e0, e1, e2, e3]
  generalize Trail.tied t = τ at *
  generalize dP0 t = p0 at *; generalize dO0 t = o0 at *
  generalize dP1 t = p1 at *; generalize dO1 t = o1 at *
  generalize dP2 t = p2 at *; generalize dO2 t = o2 at *
  generalize dP3 t = p3 at *; generalize dO3 t = o3 at *
  simp only [(pop_move _).1, (pop_move _).2.1, (pop_move _).2.2.1, (pop_move _).2.2.2.1,
    (pop_move _).2.2.2.2.1, (pop_move _).2.2.2.2.2.1, (pop_move _).2.2.2.2.2.2, pop_zero] at *
  omega

/-- The case of `Dependence.lean`: two gates, tied, one fixed bit. -/
theorem dep_count : fixedCount Trail.depStep = 1 := by decide

end PheroHash.HuntCost
