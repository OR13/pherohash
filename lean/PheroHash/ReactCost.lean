import PheroHash.Trail
import PheroHash.ReactCells

/-!
# The differential cost of React (PH-32.unconfirmed)

`Trail.lean` charges the React step of a differential trail 2 bits for
each active cell (`reactWeight`). This file proves what that rests on.

Take a round `t` of a trail, with the difference `t.a` going into React
and `t.b` coming out. A state `x` follows it when `x` and `x ⊕ t.a` come
out of React with the difference `t.b`. The theorems:

* `react_follows_iff`: `x` follows exactly when every one of the 16
  cells follows on its own: the 8 chemicals `v` of the cell, with the
  cell's 8 bits `a` of the input difference and `b` of the output
  difference, satisfy `κ(v ⊕ a) ⊕ κ(v) = b`. The cells do not share
  bits, so they are independent conditions.
* `cell_count`: for a cell with a difference (`a ≠ 0`), at most 56 of the
  256 values `v` do so, whatever `b` is. That is less than a quarter:
  more than 2 bits.
* `cell_free`: a cell with no difference follows for every `v`, and only
  with no difference out.
* `active_iff`: the cells with a difference are the ones `reactWeight`
  counts.

So a React step is followed by at most the fraction `(56 / 256) ^ n` of
all states, `n` the number of active cells, and `(56 / 256) ^ n` is less
than `2 ^ -(2 n) = 2 ^ -reactWeight`. That last step, from "each of `n`
separate cells allows at most 56 of 256 values" to the fraction, is
counting and is not written in Lean.

**Not proven here:** that the cost of React and the cost of Hunt in the
same round, and the costs of different rounds, multiply (the usual
independence assumption).
-/

namespace PheroHash.ReactCost

open PheroHash PheroHash.Trail

/-! ## Cells -/

theorem cellOf_getLsbD (s : State) (c : Nat) (i : Fin 8) :
    (cellOf s c).getLsbD i.val = (s.get i).getLsbD c := by
  rcases i with ⟨i, hi⟩
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [cellOf, BitVec.getLsbD_append, BitVec.getLsbD_ofBool]; simp)

/-- Two states with the same 16 cells are the same state. -/
theorem state_eq_cells (s u : State) (h : ∀ c, c < 16 → cellOf s c = cellOf u c) : s = u := by
  apply ext_get
  intro i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [← cellOf_getLsbD, ← cellOf_getLsbD, h j hj]

theorem cellOf_xor (s d : State) (c : Nat) :
    cellOf (xorState s d) c = cellOf s c ^^^ cellOf d c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := cellOf_getLsbD (xorState s d) c ⟨i, hi⟩
  have e1 := cellOf_getLsbD s c ⟨i, hi⟩
  have e2 := cellOf_getLsbD d c ⟨i, hi⟩
  simp only at e e1 e2
  rw [e, BitVec.getLsbD_xor, e1, e2, xorState, get_ofFn, BitVec.getLsbD_xor]

/-! ## Following React, cell by cell -/

/-- The 8 chemicals `v` of a cell follow the cell's input difference `a`
to its output difference `b`. -/
def cellFollows (a b v : BitVec 8) : Bool := kappa (v ^^^ a) ^^^ kappa v == b

/-- **A state follows a React step exactly when each cell does.** -/
theorem react_follows_iff (x a b : State) :
    xorState (react (xorState x a)) (react x) = b ↔
      ∀ c, c < 16 → cellFollows (cellOf a c) (cellOf b c) (cellOf x c) = true := by
  simp only [cellFollows, beq_iff_eq]
  constructor
  · intro h c hc
    rw [← h, cellOf_xor, react_cell _ _ hc, react_cell _ _ hc, cellOf_xor]
  · intro h
    apply state_eq_cells
    intro c hc
    rw [cellOf_xor, react_cell _ _ hc, react_cell _ _ hc, cellOf_xor]
    exact h c hc

/-! ## One cell -/

/-- How many of the 256 values of a cell follow `a` to `b`. -/
def cellCount (a b : BitVec 8) : Nat :=
  ((List.range 256).filter fun n => cellFollows a b (BitVec.ofNat 8 n)).length

theorem all_bytes (p : BitVec 8 → Bool)
    (h : (List.range 256).all (fun n => p (BitVec.ofNat 8 n)) = true) (w : BitVec 8) :
    p w = true := by
  have k := List.all_eq_true.mp h w.toNat (List.mem_range.mpr w.isLt)
  simpa using k

/-- **A cell with a difference is followed by at most 56 of its 256
values**, whatever the output difference: fewer than a quarter. -/
theorem cell_count (a b : BitVec 8) (ha : a ≠ 0) : cellCount a b ≤ 56 := by
  have h := all_bytes (fun a => (List.range 256).all fun n =>
      a == 0 || decide (cellCount a (BitVec.ofNat 8 n) ≤ 56)) (by native_decide) a
  have h2 := all_bytes (fun b => a == 0 || decide (cellCount a b ≤ 56)) h b
  have h3 : a = 0 ∨ cellCount a b ≤ 56 := by simpa using h2
  rcases h3 with h3 | h3
  · exact absurd h3 ha
  · exact h3

/-- A cell with no difference: every value follows, and only to no
difference. -/
theorem cell_free (b v : BitVec 8) : cellFollows 0 b v = (b == 0) := by
  have e : (0#8 == b) = (b == 0#8) := BEq.comm
  simp [cellFollows, e]

/-! ## The cells that are charged -/

/-- The cells with a difference are the bits of `activeCells`, the ones
`reactWeight` counts twice. -/
theorem active_iff (a : State) (c : Nat) :
    (activeCells a).getLsbD c = true ↔ cellOf a c ≠ 0 := by
  have r0 : row a 0 = a.get 0 := by simp [row, Vector.getD, Vector.get] <;> rfl
  have r1 : row a 1 = a.get 1 := by simp [row, Vector.getD, Vector.get] <;> rfl
  have r2 : row a 2 = a.get 2 := by simp [row, Vector.getD, Vector.get] <;> rfl
  have r3 : row a 3 = a.get 3 := by simp [row, Vector.getD, Vector.get] <;> rfl
  have r4 : row a 4 = a.get 4 := by simp [row, Vector.getD, Vector.get] <;> rfl
  have r5 : row a 5 = a.get 5 := by simp [row, Vector.getD, Vector.get] <;> rfl
  have r6 : row a 6 = a.get 6 := by simp [row, Vector.getD, Vector.get] <;> rfl
  have r7 : row a 7 = a.get 7 := by simp [row, Vector.getD, Vector.get] <;> rfl
  simp only [activeCells, r0, r1, r2, r3, r4, r5, r6, r7, BitVec.getLsbD_or, cellOf]
  generalize (a.get 0).getLsbD c = b0; generalize (a.get 1).getLsbD c = b1
  generalize (a.get 2).getLsbD c = b2; generalize (a.get 3).getLsbD c = b3
  generalize (a.get 4).getLsbD c = b4; generalize (a.get 5).getLsbD c = b5
  generalize (a.get 6).getLsbD c = b6; generalize (a.get 7).getLsbD c = b7
  revert b0 b1 b2 b3 b4 b5 b6 b7
  decide

end PheroHash.ReactCost
