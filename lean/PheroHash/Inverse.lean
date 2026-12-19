import PheroHash.Bijection

/-!
# An explicit inverse of the PH-32.unconfirmed permutation

`Bijection.lean` proves the permutation injective. Here each step gets an
explicit inverse, so the permutation is a bijection in the plain sense:
`permuteInv (permute s) = s` and `permute (permuteInv s) = s`.

* React: the inverse of κ on 8 bits, as a formula (39 terms, degree 5; the
  same formula for every chemical, with the indices shifted).
* Hunt, leak: the same steps in reverse order.
* Spread: each row map applied three more times (its fourth power is the
  identity).
* Add constant: itself.
-/

namespace PheroHash

/-- The inverse of React: κ⁻¹ on the 8 chemicals of every cell. -/
def reactInv (s : State) : State :=
  Vector.ofFn fun i =>
    let g := fun (k : Fin 8) => s.get (i + k)
    (g 0) ^^^
    (g 2 &&& g 3) ^^^
    (g 1 &&& g 2 &&& g 3) ^^^
    (g 4) ^^^
    (g 1 &&& g 4) ^^^
    (g 3 &&& g 4) ^^^
    (g 1 &&& g 3 &&& g 4) ^^^
    (g 2 &&& g 5) ^^^
    (g 1 &&& g 2 &&& g 5) ^^^
    (g 2 &&& g 3 &&& g 5) ^^^
    (g 1 &&& g 2 &&& g 3 &&& g 5) ^^^
    (g 4 &&& g 5) ^^^
    (g 1 &&& g 4 &&& g 5) ^^^
    (g 3 &&& g 4 &&& g 5) ^^^
    (g 1 &&& g 3 &&& g 4 &&& g 5) ^^^
    (g 6) ^^^
    (g 1 &&& g 6) ^^^
    (g 3 &&& g 6) ^^^
    (g 1 &&& g 3 &&& g 6) ^^^
    (g 5 &&& g 6) ^^^
    (g 1 &&& g 5 &&& g 6) ^^^
    (g 3 &&& g 5 &&& g 6) ^^^
    (g 1 &&& g 3 &&& g 5 &&& g 6) ^^^
    (g 2 &&& g 7) ^^^
    (g 1 &&& g 2 &&& g 7) ^^^
    (g 2 &&& g 3 &&& g 7) ^^^
    (g 1 &&& g 2 &&& g 3 &&& g 7) ^^^
    (g 4 &&& g 7) ^^^
    (g 1 &&& g 4 &&& g 7) ^^^
    (g 3 &&& g 4 &&& g 7) ^^^
    (g 1 &&& g 3 &&& g 4 &&& g 7) ^^^
    (g 2 &&& g 5 &&& g 7) ^^^
    (g 1 &&& g 2 &&& g 5 &&& g 7) ^^^
    (g 2 &&& g 3 &&& g 5 &&& g 7) ^^^
    (g 1 &&& g 2 &&& g 3 &&& g 5 &&& g 7) ^^^
    (g 4 &&& g 5 &&& g 7) ^^^
    (g 1 &&& g 4 &&& g 5 &&& g 7) ^^^
    (g 3 &&& g 4 &&& g 5 &&& g 7) ^^^
    (g 1 &&& g 3 &&& g 4 &&& g 5 &&& g 7)

theorem react_reactInv (s : State) : react (reactInv s) = s := by
  have h0 : (react (reactInv s)).get 0 = s.get 0 := by
    simp only [react, reactInv, get_ofFn]; simp
    generalize s.get 0 = a0; generalize s.get 1 = a1; generalize s.get 2 = a2
    generalize s.get 3 = a3; generalize s.get 4 = a4; generalize s.get 5 = a5
    generalize s.get 6 = a6; generalize s.get 7 = a7
    bv_decide
  have h1 : (react (reactInv s)).get 1 = s.get 1 := by
    simp only [react, reactInv, get_ofFn]; simp
    generalize s.get 0 = a0; generalize s.get 1 = a1; generalize s.get 2 = a2
    generalize s.get 3 = a3; generalize s.get 4 = a4; generalize s.get 5 = a5
    generalize s.get 6 = a6; generalize s.get 7 = a7
    bv_decide
  have h2 : (react (reactInv s)).get 2 = s.get 2 := by
    simp only [react, reactInv, get_ofFn]; simp
    generalize s.get 0 = a0; generalize s.get 1 = a1; generalize s.get 2 = a2
    generalize s.get 3 = a3; generalize s.get 4 = a4; generalize s.get 5 = a5
    generalize s.get 6 = a6; generalize s.get 7 = a7
    bv_decide
  have h3 : (react (reactInv s)).get 3 = s.get 3 := by
    simp only [react, reactInv, get_ofFn]; simp
    generalize s.get 0 = a0; generalize s.get 1 = a1; generalize s.get 2 = a2
    generalize s.get 3 = a3; generalize s.get 4 = a4; generalize s.get 5 = a5
    generalize s.get 6 = a6; generalize s.get 7 = a7
    bv_decide
  have h4 : (react (reactInv s)).get 4 = s.get 4 := by
    simp only [react, reactInv, get_ofFn]; simp
    generalize s.get 0 = a0; generalize s.get 1 = a1; generalize s.get 2 = a2
    generalize s.get 3 = a3; generalize s.get 4 = a4; generalize s.get 5 = a5
    generalize s.get 6 = a6; generalize s.get 7 = a7
    bv_decide
  have h5 : (react (reactInv s)).get 5 = s.get 5 := by
    simp only [react, reactInv, get_ofFn]; simp
    generalize s.get 0 = a0; generalize s.get 1 = a1; generalize s.get 2 = a2
    generalize s.get 3 = a3; generalize s.get 4 = a4; generalize s.get 5 = a5
    generalize s.get 6 = a6; generalize s.get 7 = a7
    bv_decide
  have h6 : (react (reactInv s)).get 6 = s.get 6 := by
    simp only [react, reactInv, get_ofFn]; simp
    generalize s.get 0 = a0; generalize s.get 1 = a1; generalize s.get 2 = a2
    generalize s.get 3 = a3; generalize s.get 4 = a4; generalize s.get 5 = a5
    generalize s.get 6 = a6; generalize s.get 7 = a7
    bv_decide
  have h7 : (react (reactInv s)).get 7 = s.get 7 := by
    simp only [react, reactInv, get_ofFn]; simp
    generalize s.get 0 = a0; generalize s.get 1 = a1; generalize s.get 2 = a2
    generalize s.get 3 = a3; generalize s.get 4 = a4; generalize s.get 5 = a5
    generalize s.get 6 = a6; generalize s.get 7 = a7
    bv_decide
  apply ext_get
  intro i
  rcases i with ⟨i, hi⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

/-- Undo a fold step by step, in reverse order. -/
theorem foldl_rightInv {α : Type} (f g : State → α → State) (l : List α)
    (h : ∀ a, a ∈ l → ∀ s, f (g s a) a = s) :
    ∀ s, l.foldl f (l.reverse.foldl g s) = s := by
  induction l with
  | nil => intro s; rfl
  | cons a l ih =>
    intro s
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h a (by simp)]
    exact ih (fun b hb => h b (by simp [hb])) s

def huntStep (s : State) (h : Hunt) : State :=
  setRow s h.prey (row s h.prey ^^^ (move (row s h.pred) h.pm &&& ~~~ move (row s h.other) h.om))

/-- The inverse of Hunt: the same hunts, last first. -/
def huntInv (s : State) : State := hunts.reverse.foldl huntStep s

theorem hunt_huntInv (s : State) : hunt (huntInv s) = s := by
  unfold hunt huntInv
  apply foldl_rightInv huntStep huntStep
  intro h hm s
  have key : h.prey % 8 ≠ h.pred % 8 ∧ h.prey % 8 ≠ h.other % 8 := by
    simp [hunts] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  exact xorStep_involution h.prey
    (fun s => move (row s h.pred) h.pm &&& ~~~ move (row s h.other) h.om)
    (by intro s w; simp [row_setRow_ne _ _ _ _ key.1, row_setRow_ne _ _ _ _ key.2]) s

def leakOne (r : Nat) (s : State) (k : Nat) : State :=
  setRow s (k + jump) (row s (k + jump) ^^^ moved (row s k) (leak.getD k []) (leakDrift.getD k (0, 0)) r)

/-- The inverse of Leak: the same steps, last first. -/
def leakInv (r : Nat) (s : State) : State := (List.range 8).reverse.foldl (leakOne r) s

theorem leakStep_leakInv (r : Nat) (s : State) : leakStep r (leakInv r s) = s := by
  unfold leakStep leakInv
  apply foldl_rightInv (leakOne r) (leakOne r)
  intro k hk s
  have key : (k + jump) % 8 ≠ k % 8 := by
    simp [jump] at hk ⊢; omega
  exact xorStep_involution (k + jump)
    (fun s => moved (row s k) (leak.getD k []) (leakDrift.getD k (0, 0)) r)
    (by intro s w; simp [row_setRow_ne _ _ _ _ key]) s

/-- One row of spread. -/
def spreadRow (i r : Nat) (w : Word) : Word :=
  w ^^^ moved w (spread.getD i []) (spreadDrift.getD i (0, 0)) r

set_option maxHeartbeats 4000000 in
/-- Applying one row of spread four times gives the row back. -/
theorem spreadRow_pow4 (i : Nat) (hi : i < 8) (r : Nat) (x : Word) :
    spreadRow i r (spreadRow i r (spreadRow i r (spreadRow i r x))) = x := by
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with hk | hk | hk | hk <;>
      (simp [spreadRow, moved, spread, spreadDrift, drifted, move, hk]; bv_decide)

def spreadOne (r : Nat) (s : State) (i : Nat) : State := setRow s i (spreadRow i r (row s i))

def spreadOneInv (r : Nat) (s : State) (i : Nat) : State :=
  setRow s i (spreadRow i r (spreadRow i r (spreadRow i r (row s i))))

/-- The inverse of Spread: every row map applied three more times. -/
def spreadInv (r : Nat) (s : State) : State := (List.range 8).reverse.foldl (spreadOneInv r) s

theorem spreadStep_spreadInv (r : Nat) (s : State) : spreadStep r (spreadInv r s) = s := by
  unfold spreadStep spreadInv
  apply foldl_rightInv (spreadOne r) (spreadOneInv r)
  intro i hi s
  have hi : i < 8 := by simpa using hi
  simp only [spreadOne, spreadOneInv, row_setRow_self, setRow_setRow, spreadRow_pow4 i hi, setRow_row]

theorem addConstant_addConstant (r : Nat) (s : State) : addConstant r (addConstant r s) = s := by
  apply ext_get
  intro i
  have h1 : ∀ u : State, (addConstant r u).get i = u.get i ^^^ rc r i :=
    fun u => by rw [addConstant, get_ofFn]
  rw [h1, h1]
  generalize rc r i = c
  generalize s.get i = a
  bv_decide

/-- The inverse of round `r`. -/
def roundInv (r : Nat) (s : State) : State :=
  reactInv (huntInv (leakInv r (spreadInv r (addConstant r s))))

theorem round_roundInv (r : Nat) (s : State) : round r (roundInv r s) = s := by
  simp only [round, roundInv, react_reactInv, hunt_huntInv, leakStep_leakInv,
    spreadStep_spreadInv, addConstant_addConstant]

/-- The inverse permutation: the inverse rounds, last first. -/
def permuteInv (s : State) : State :=
  (List.range rounds).reverse.foldl (fun s r => roundInv r s) s

/-- `permute` undoes `permuteInv`: the permutation is surjective. -/
theorem permute_permuteInv (s : State) : permute (permuteInv s) = s := by
  unfold permute permuteInv
  exact foldl_rightInv (fun s r => round r s) (fun s r => roundInv r s) _
    (fun r _ s => round_roundInv r s) s

/-- `permuteInv` undoes `permute`. With `permute_permuteInv`:
**the permutation of PH-32.unconfirmed is a bijection.** -/
theorem permuteInv_permute (s : State) : permuteInv (permute s) = s :=
  permute_injective _ _ (permute_permuteInv (permute s))

end PheroHash
