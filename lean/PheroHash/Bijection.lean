import PheroHash.Spec
import Std.Tactic.BVDecide

/-!
# The permutation of PH-32.unconfirmed is injective

Every step of a round of `Spec.lean` is injective, so the round and the
44-round permutation are. The state set is finite and the permutation maps
it to itself, so injective means bijective.

* React: κ is injective on the 8 chemicals of each cell (`bv_decide`).
* Hunt, leak: each step XORs into one row a function of other rows, so it
  undoes itself.
* Spread: each row map `x ↦ x ^ (moved copies of x)` is injective, for every
  row and every `r mod 4` (`bv_decide`, 32 cases).
* Add constant: XOR with a constant.

`bv_decide` turns a bit-vector goal into a SAT problem, runs the CaDiCaL
bundled with Lean and checks its LRAT proof with the verified checker; the
check runs as compiled code (`Lean.ofReduceBool`), as in `Certs.lean`.
-/

namespace PheroHash

theorem row_setRow_self (s : State) (i : Nat) (w : Word) : row (setRow s i w) i = w := by
  have h : i % 8 < 8 := Nat.mod_lt _ (by decide)
  simp [row, setRow, Vector.getD, h]

theorem row_setRow_ne (s : State) (i j : Nat) (w : Word) (h : i % 8 ≠ j % 8) :
    row (setRow s i w) j = row s j := by
  have hj : j % 8 < 8 := Nat.mod_lt _ (by decide)
  simp [row, setRow, Vector.getD, hj, h]

theorem setRow_setRow (s : State) (i : Nat) (w w' : Word) :
    setRow (setRow s i w) i w' = setRow s i w' := by
  simp [setRow]

theorem setRow_row (s : State) (i : Nat) : setRow s i (row s i) = s := by
  have h : i % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [row, setRow, Vector.getD]
  apply Vector.ext
  intro j hj
  by_cases e : i % 8 = j <;> simp [e, hj]

theorem ext_rows (s t : State) (h : ∀ i, i < 8 → row s i = row t i) : s = t := by
  apply Vector.ext
  intro i hi
  have := h i hi
  simpa [row, Vector.getD, hi, Nat.mod_eq_of_lt hi] using this

/-- A step `row p ^= g s`, where `g` does not look at row `p`, undoes itself. -/
theorem xorStep_involution (p : Nat) (g : State → Word)
    (hg : ∀ s w, g (setRow s p w) = g s) (s : State) :
    (fun s => setRow s p (row s p ^^^ g s)) ((fun s => setRow s p (row s p ^^^ g s)) s) = s := by
  simp only [row_setRow_self, hg, setRow_setRow, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, setRow_row]

theorem injective_of_involution {f : State → State} (h : ∀ s, f (f s) = s) :
    ∀ s t, f s = f t → s = t := by
  intro s t e
  rw [← h s, ← h t, e]

/-- A step `row i := L (row i)` with `L` injective is injective. -/
theorem mapRow_injective (i : Nat) (L : Word → Word) (hL : ∀ x y, L x = L y → x = y) :
    ∀ s t : State, setRow s i (L (row s i)) = setRow t i (L (row t i)) → s = t := by
  intro s t e
  apply ext_rows
  intro j _
  by_cases h : i % 8 = j % 8
  · have := congrArg (fun u => row u i) e
    simp only [row_setRow_self] at this
    have := hL _ _ this
    simpa [row, h] using this
  · have := congrArg (fun u => row u j) e
    simpa only [row_setRow_ne _ _ _ _ h] using this

theorem foldl_injective {α : Type} (f : State → α → State) (l : List α)
    (h : ∀ a, a ∈ l → ∀ s t, f s a = f t a → s = t) :
    ∀ s t, l.foldl f s = l.foldl f t → s = t := by
  induction l with
  | nil => intro s t e; simpa using e
  | cons a l ih =>
    intro s t e
    simp only [List.foldl_cons] at e
    exact h a (by simp) _ _ (ih (fun b hb => h b (by simp [hb])) _ _ e)

theorem xorStep_injective (p : Nat) (g : State → Word)
    (hg : ∀ s w, g (setRow s p w) = g s) :
    ∀ s t : State, setRow s p (row s p ^^^ g s) = setRow t p (row t p ^^^ g t) → s = t :=
  injective_of_involution (f := fun s => setRow s p (row s p ^^^ g s)) (xorStep_involution p g hg)

/-- Hunt is injective: each hunt changes one row by a function of two other rows. -/
theorem hunt_injective : ∀ s t, hunt s = hunt t → s = t := by
  unfold hunt
  apply foldl_injective
  intro h hm
  have key : h.prey % 8 ≠ h.pred % 8 ∧ h.prey % 8 ≠ h.other % 8 := by
    simp [hunts] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  intro s t e
  exact xorStep_injective h.prey
    (fun s => move (row s h.pred) h.pm &&& ~~~ move (row s h.other) h.om)
    (by intro s w; simp [row_setRow_ne _ _ _ _ key.1, row_setRow_ne _ _ _ _ key.2]) s t e

/-- Leak is injective: each step changes row `k + jump` by a function of row `k`. -/
theorem leakStep_injective (r : Nat) : ∀ s t, leakStep r s = leakStep r t → s = t := by
  unfold leakStep
  apply foldl_injective
  intro k hk
  have key : (k + jump) % 8 ≠ k % 8 := by
    simp [jump] at hk ⊢; omega
  intro s t e
  exact xorStep_injective (k + jump)
    (fun s => moved (row s k) (leak.getD k []) (leakDrift.getD k (0, 0)) r)
    (by intro s w; simp [row_setRow_ne _ _ _ _ key]) s t e

/-- One row of spread, `x ↦ x ^ (moved copies of x)`, is injective, for every
row and every round (the moves depend on `r mod 4`). -/
theorem spreadRow_injective (i : Nat) (hi : i < 8) (r : Nat) (x y : Word)
    (h : x ^^^ moved x (spread.getD i []) (spreadDrift.getD i (0, 0)) r
       = y ^^^ moved y (spread.getD i []) (spreadDrift.getD i (0, 0)) r) : x = y := by
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with hk | hk | hk | hk <;>
      (simp [moved, spread, spreadDrift, drifted, move, hk] at h; bv_decide)

/-- Spread is injective. -/
theorem spreadStep_injective (r : Nat) : ∀ s t, spreadStep r s = spreadStep r t → s = t := by
  unfold spreadStep
  apply foldl_injective
  intro i hi
  have hi : i < 8 := by simpa using hi
  intro s t e
  exact mapRow_injective i
    (fun w => w ^^^ moved w (spread.getD i []) (spreadDrift.getD i (0, 0)) r)
    (spreadRow_injective i hi r) s t e

theorem get_ofFn (f : Fin 8 → Word) (i : Fin 8) : (Vector.ofFn f).get i = f i := by
  cases i; simp [Vector.get]; rfl

theorem ext_get (s t : State) (h : ∀ i : Fin 8, s.get i = t.get i) : s = t := by
  apply Vector.ext
  intro i hi
  simpa [Vector.get] using h ⟨i, hi⟩

/-- React is injective: κ is injective on the 8 chemicals of each cell. -/
theorem react_injective : ∀ s t, react s = react t → s = t := by
  intro s t e
  have g : ∀ i : Fin 8, (react s).get i = (react t).get i := fun i => by rw [e]
  have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := g 3
  have g4 := g 4; have g5 := g 5; have g6 := g 6; have g7 := g 7
  simp only [react, get_ofFn] at g0 g1 g2 g3 g4 g5 g6 g7
  simp at g0 g1 g2 g3 g4 g5 g6 g7
  have all : s.get 0 = t.get 0 ∧ s.get 1 = t.get 1 ∧ s.get 2 = t.get 2 ∧ s.get 3 = t.get 3 ∧
      s.get 4 = t.get 4 ∧ s.get 5 = t.get 5 ∧ s.get 6 = t.get 6 ∧ s.get 7 = t.get 7 := by
    generalize s.get 0 = a0 at *; generalize s.get 1 = a1 at *
    generalize s.get 2 = a2 at *; generalize s.get 3 = a3 at *
    generalize s.get 4 = a4 at *; generalize s.get 5 = a5 at *
    generalize s.get 6 = a6 at *; generalize s.get 7 = a7 at *
    generalize t.get 0 = b0 at *; generalize t.get 1 = b1 at *
    generalize t.get 2 = b2 at *; generalize t.get 3 = b3 at *
    generalize t.get 4 = b4 at *; generalize t.get 5 = b5 at *
    generalize t.get 6 = b6 at *; generalize t.get 7 = b7 at *
    bv_decide
  apply ext_get
  intro i
  rcases i with ⟨i, hi⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact all.1
  · exact all.2.1
  · exact all.2.2.1
  · exact all.2.2.2.1
  · exact all.2.2.2.2.1
  · exact all.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.2

/-- Adding a constant is injective. -/
theorem addConstant_injective (r : Nat) : ∀ s t, addConstant r s = addConstant r t → s = t := by
  intro s t e
  apply ext_get
  intro i
  have g : (addConstant r s).get i = (addConstant r t).get i := by rw [e]
  simp only [addConstant, get_ofFn] at g
  generalize s.get i = a at *
  generalize t.get i = b at *
  generalize rc r i = c at *
  bv_decide

/-- Every round is injective. -/
theorem round_injective (r : Nat) : ∀ s t, round r s = round r t → s = t := by
  intro s t e
  exact react_injective _ _ (hunt_injective _ _ (leakStep_injective r _ _
    (spreadStep_injective r _ _ (addConstant_injective r _ _ e))))

/-- **The permutation of PH-32.unconfirmed is injective.** Its domain and
codomain are the same finite set (128-bit states), so it is a bijection. -/
theorem permute_injective : ∀ s t, permute s = permute t → s = t := by
  unfold permute
  exact foldl_injective _ _ (fun r _ => round_injective r)

end PheroHash
