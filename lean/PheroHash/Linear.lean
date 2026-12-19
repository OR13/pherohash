import PheroHash.Bijection

/-!
# Leak, spread and add-constant pass differences through exactly (PH-32.unconfirmed)

The trail model treats leak and spread as exact: a difference `d` at their
input gives the difference `L d` at their output, with certainty, whatever
the state. That is true because both steps are linear over XOR, and adding
a constant does not change a difference at all. These are the theorems.

They are part of what "the model never overstates a real trail's weight"
needs. The matching statement for linear masks (the transposed map) and the
composition into one theorem about trails are not written yet.
-/

namespace PheroHash

/-- XOR of two states, row by row. -/
def xorState (s d : State) : State := Vector.ofFn fun i => s.get i ^^^ d.get i

theorem move_xor (x y : Word) (m : Move) : move (x ^^^ y) m = move x m ^^^ move y m := by
  unfold move
  have ha : (m.1 % 4).toNat < 4 := by omega
  have hb : (m.2 % 4).toNat < 4 := by omega
  generalize (m.1 % 4).toNat = a at *
  generalize (m.2 % 4).toNat = b at *
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
    (simp; try bv_decide)

theorem moved_xor (x y : Word) (ms : List Move) (d : Move) (r : Nat) :
    moved (x ^^^ y) ms d r = moved x ms d r ^^^ moved y ms d r := by
  unfold moved
  have gen : ∀ (a b : Word),
      ms.foldl (fun acc m => acc ^^^ move (x ^^^ y) (drifted m d r)) (a ^^^ b)
        = ms.foldl (fun acc m => acc ^^^ move x (drifted m d r)) a
          ^^^ ms.foldl (fun acc m => acc ^^^ move y (drifted m d r)) b := by
    induction ms with
    | nil => intro a b; rfl
    | cons m ms ih =>
      intro a b
      simp only [List.foldl_cons]
      have e : a ^^^ b ^^^ move (x ^^^ y) (drifted m d r)
          = (a ^^^ move x (drifted m d r)) ^^^ (b ^^^ move y (drifted m d r)) := by
        rw [move_xor]; ac_rfl
      rw [e]
      exact ih _ _
  simpa using gen 0 0

theorem row_xorState (s d : State) (i : Nat) : row (xorState s d) i = row s i ^^^ row d i := by
  have h : i % 8 < 8 := Nat.mod_lt _ (by decide)
  simp [row, xorState, Vector.getD, h, Vector.get]

theorem setRow_xorState (s d : State) (i : Nat) (a b : Word) :
    setRow (xorState s d) i (a ^^^ b) = xorState (setRow s i a) (setRow d i b) := by
  apply ext_rows
  intro j _
  by_cases h : i % 8 = j % 8
  · have e : row (setRow (xorState s d) i (a ^^^ b)) j = a ^^^ b := by
      simp [row, setRow, Vector.getD, h, Nat.mod_lt]
    rw [e, row_xorState]
    simp [row, setRow, Vector.getD, h, Nat.mod_lt]
  · rw [row_setRow_ne _ _ _ _ h, row_xorState, row_xorState,
      row_setRow_ne _ _ _ _ h, row_setRow_ne _ _ _ _ h]

/-- A fold of steps `row (dst k) ^= M k (row (src k))`, with each `M k` linear
over XOR, is linear over XOR. Leak and spread are both of this form. -/
theorem foldl_xor (dst src : Nat → Nat) (M : Nat → Word → Word)
    (hM : ∀ k x y, M k (x ^^^ y) = M k x ^^^ M k y) (l : List Nat) :
    ∀ s d : State,
      l.foldl (fun s k => setRow s (dst k) (row s (dst k) ^^^ M k (row s (src k)))) (xorState s d)
        = xorState
            (l.foldl (fun s k => setRow s (dst k) (row s (dst k) ^^^ M k (row s (src k)))) s)
            (l.foldl (fun s k => setRow s (dst k) (row s (dst k) ^^^ M k (row s (src k)))) d) := by
  induction l with
  | nil => intro s d; rfl
  | cons k l ih =>
    intro s d
    simp only [List.foldl_cons]
    have e : row (xorState s d) (dst k) ^^^ M k (row (xorState s d) (src k))
        = (row s (dst k) ^^^ M k (row s (src k))) ^^^ (row d (dst k) ^^^ M k (row d (src k))) := by
      rw [row_xorState, row_xorState, hM]; ac_rfl
    rw [e, setRow_xorState]
    exact ih _ _

/-- Leak: a difference `d` in gives the difference `leakStep r d` out, for every state. -/
theorem leakStep_xor (r : Nat) (s d : State) :
    leakStep r (xorState s d) = xorState (leakStep r s) (leakStep r d) :=
  foldl_xor (fun k => k + jump) (fun k => k)
    (fun k w => moved w (leak.getD k []) (leakDrift.getD k (0, 0)) r)
    (fun _ x y => moved_xor x y _ _ r) _ s d

/-- Spread: a difference `d` in gives the difference `spreadStep r d` out, for every state. -/
theorem spreadStep_xor (r : Nat) (s d : State) :
    spreadStep r (xorState s d) = xorState (spreadStep r s) (spreadStep r d) :=
  foldl_xor (fun k => k) (fun k => k)
    (fun k w => moved w (spread.getD k []) (spreadDrift.getD k (0, 0)) r)
    (fun _ x y => moved_xor x y _ _ r) _ s d

/-- Add constant: a difference passes through unchanged. -/
theorem addConstant_xor (r : Nat) (s d : State) :
    addConstant r (xorState s d) = xorState (addConstant r s) d := by
  apply ext_get
  intro i
  have h1 : ∀ u : State, (addConstant r u).get i = u.get i ^^^ rc r i :=
    fun u => by rw [addConstant, get_ofFn]
  have h2 : ∀ u v : State, (xorState u v).get i = u.get i ^^^ v.get i :=
    fun u v => by rw [xorState, get_ofFn]
  rw [h1, h2, h2, h1]
  generalize rc r i = c
  generalize s.get i = a
  generalize d.get i = b
  bv_decide

/-- The three steps after hunt, together: the output difference is a fixed
linear image of the input difference, the same for every state. -/
theorem afterHunt_xor (r : Nat) (s d : State) :
    addConstant r (spreadStep r (leakStep r (xorState s d)))
      = xorState (addConstant r (spreadStep r (leakStep r s))) (spreadStep r (leakStep r d)) := by
  rw [leakStep_xor, spreadStep_xor, addConstant_xor]

end PheroHash
