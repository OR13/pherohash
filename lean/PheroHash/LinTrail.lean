import PheroHash.Trail
import PheroHash.Masks
import PheroHash.Inverse

/-!
# Linear trails of PH-32 and their weight

The same as `Trail.lean`, for masks. A mask `β` selects bits of the state;
`dotS x β` is the XOR of the selected bits. A linear trail gives a mask at
every point of the round, and each step of the round is approximated by
"the bits the input mask selects XOR to the bits the output mask selects".

An `LStep` is one round: the mask `a` before React, and the masks `m0` to
`m4` before the first hunt and after each of the four hunts. The four
hunts are separate steps here because the third and fourth read rows that
earlier hunts wrote. The mask after Hunt (`m4`) is `linT r` of the next
round's `a`: leak and spread carry masks exactly (`Masks.lean`).

`LBasic` is what the model allows for one trail, clause for clause what
`Encoder.lean` writes:

* a cell is active in the mask after React exactly when it is before;
* a hunt `prey ^= MOVE(pred) AND NOT MOVE(other)` keeps the mask of every
  row, except that the predator and other rows may each gain a mask bit
  where the gate's prey bit is in the mask.

`LValid` adds the model's clause for tied gates, and `weight` is what the
model charges: 2 bits for each active cell, 2 bits for each gate whose
prey bit is in the mask, a tied pair as one gate.

Proven here (`refused`): **a step that `LBasic` refuses has correlation
exactly zero.** If a round of a trail breaks a clause of `LBasic`, the
approximation of React or of one of the four hunts is true for exactly
half of all states: there is a way to pair up the states (`Balanced`) so
that the approximation holds for one state of each pair and fails for the
other. So only trails the model allows contribute to a correlation.

The exact signed composition and basic-refusal link are proved in
`Security/LinearComposition.lean`. Exact React and whole-Hunt
coefficients, tied-mask cancellation, and the grouped path contribution
bound for a round are proved in `Security/LinearLocal.lean`. These
results do not bound the sum over complete multi-round hulls and are
not a proof that the formulas of `Encoder.lean` say `LValid` and
`weight`.
-/

namespace PheroHash.LinTrail

open PheroHash PheroHash.Trail

/-- `g` is true for exactly half of all states: the states pair up
(`π` swaps the two of each pair) and `g` differs on each pair. -/
def Balanced (g : State → Bool) : Prop :=
  ∃ π : State → State, (∀ x, π (π x) = x) ∧ ∀ x, g (π x) = !g x

/-! ## One set bit of a nonzero state -/

/-- The lowest set bit of a row. -/
def low (w : Word) : Word := w &&& (0 - w)

theorem low_props (w : Word) (h : w ≠ 0) :
    low w ≠ 0 ∧ low w &&& (low w - 1) = 0 ∧ low w &&& ~~~ w = 0 := by
  unfold low; bv_decide

/-- The state with the bits `e` in row `i` and nothing else. -/
def bit (i : Nat) (e : Word) : State := setRow (Vector.replicate 8 0#16) i e

theorem row_bit (i j : Nat) (e : Word) : row (bit i e) j = if i % 8 = j % 8 then e else 0 := by
  have hj : j % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [bit, row_setRow]
  by_cases h : i % 8 = j % 8
  · simp [h]
  · simp [h, row, Vector.getD, hj]

/-- A state with an active cell has a row with a set bit: `e` is one bit
(`e &&& (e - 1) = 0`) of row `i`. -/
theorem exists_bit (v : State) (h : activeCells v ≠ 0) :
    ∃ i e, i < 8 ∧ e ≠ 0 ∧ e &&& (e - 1) = 0 ∧ e &&& ~~~ row v i = 0 := by
  have step : ∀ i, i < 8 → row v i ≠ 0 →
      ∃ i e, i < 8 ∧ e ≠ 0 ∧ e &&& (e - 1) = 0 ∧ e &&& ~~~ row v i = 0 :=
    fun i hi hr => ⟨i, low (row v i), hi, (low_props _ hr).1, (low_props _ hr).2.1,
      (low_props _ hr).2.2⟩
  by_cases h0 : row v 0 = 0
  · by_cases h1 : row v 1 = 0
    · by_cases h2 : row v 2 = 0
      · by_cases h3 : row v 3 = 0
        · by_cases h4 : row v 4 = 0
          · by_cases h5 : row v 5 = 0
            · by_cases h6 : row v 6 = 0
              · by_cases h7 : row v 7 = 0
                · exact absurd (by simp [activeCells, h0, h1, h2, h3, h4, h5, h6, h7]) h
                · exact step 7 (by decide) h7
              · exact step 6 (by decide) h6
            · exact step 5 (by decide) h5
          · exact step 4 (by decide) h4
        · exact step 3 (by decide) h3
      · exact step 2 (by decide) h2
    · exact step 1 (by decide) h1
  · exact step 0 (by decide) h0

/-- The rows of `a`, kept only in the cells of `m`. -/
def restrict (a : State) (m : Word) : State := Vector.ofFn fun i : Fin 8 => row a i.val &&& m

theorem row_restrict (a : State) (m : Word) (i : Nat) (hi : i < 8) :
    row (restrict a m) i = row a i &&& m := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [row, restrict, Vector.getD]

/-! ## The steps and their approximations -/

/-- React approximated by the masks `a` (in) and `b` (out). -/
def reactApprox (a b : State) (x : State) : Bool := dotS x a ^^ dotS (react x) b

/-- One hunt. -/
def huntStep (h : Hunt) (s : State) : State :=
  setRow s h.prey (row s h.prey ^^^ (move (row s h.pred) h.pm &&& ~~~ move (row s h.other) h.om))

theorem hunt_steps (s : State) : hunt s = hunts.foldl (fun s h => huntStep h s) s := rfl

/-- The `k`-th hunt of the design. -/
def huntAt (k : Nat) : Hunt := hunts.getD k ⟨0, 0, (0, 0), 0, (0, 0)⟩

/-- One hunt approximated by the masks `mi` (in) and `mo` (out). -/
def huntApprox (h : Hunt) (mi mo : State) (x : State) : Bool :=
  dotS x mi ^^ dotS (huntStep h x) mo

/-- The mask bits that break the model's clause for one hunt: any change
of mask outside the predator and other rows, and any change in those two
rows at a bit whose gate has no mask on its prey bit. -/
def viol (h : Hunt) (mi mo : State) : State :=
  Vector.ofFn fun i : Fin 8 =>
    let d := row mi i.val ^^^ row mo i.val
    if i.val = h.pred % 8 then d &&& ~~~ move (row mo h.prey) (neg h.pm)
    else if i.val = h.other % 8 then d &&& ~~~ move (row mo h.prey) (neg h.om)
    else d

/-- The model's clause for one hunt. -/
def HuntOK (h : Hunt) (mi mo : State) : Prop := activeCells (viol h mi mo) = 0

instance (h : Hunt) (mi mo : State) : Decidable (HuntOK h mi mo) :=
  inferInstanceAs (Decidable (activeCells (viol h mi mo) = 0))

/-- One round of a linear trail. -/
structure LStep where
  a : State
  m0 : State
  m1 : State
  m2 : State
  m3 : State
  m4 : State

/-- What the model allows for one trail in one round. -/
structure LBasic (t : LStep) : Prop where
  cells : activeCells t.a = activeCells t.m0
  hunt0 : HuntOK (huntAt 0) t.m0 t.m1
  hunt1 : HuntOK (huntAt 1) t.m1 t.m2
  hunt2 : HuntOK (huntAt 2) t.m2 t.m3
  hunt3 : HuntOK (huntAt 3) t.m3 t.m4

/-- Tied pairs, one bit per cell of the fourth hunt: this gate and the
gate of the third hunt that reads the same bit of row 6 both have their
prey bit in the mask. -/
def tied (t : LStep) : Word := row t.m4 4 &&& move (row t.m3 5) (0, -1)

/-- The mask bit each gate of the fourth hunt puts on its predator
(row 5), and each gate of the third hunt on its other (row 7): the inputs
the two tied gates do not share. One bit per cell. -/
def far3 (t : LStep) : Word := move (row t.m3 5 ^^^ row t.m4 5) (1, 1)
def far2 (t : LStep) : Word := move (row t.m2 7 ^^^ row t.m3 7) (-1, 0)

/-- What the model allows: `LBasic`, and for a tied pair the masks on the
two inputs that are not shared differ. -/
structure LValid (t : LStep) : Prop extends LBasic t where
  ties : tied t &&& ~~~ (far3 t ^^^ move (far2 t) (0, -1)) = 0

/-- Bits charged for React: 2 for each active cell. -/
def reactWeight (t : LStep) : Nat := 2 * pop (activeCells t.a)

/-- Bits charged for Hunt: 2 for each gate whose prey bit is in the mask,
a tied pair counted as one gate. -/
def huntWeight (t : LStep) : Nat :=
  2 * (pop (row t.m1 7) + pop (row t.m2 1) + pop (row t.m3 5) + pop (row t.m4 4))
    - 2 * pop (tied t)

def weight (t : LStep) : Nat := reactWeight t + huntWeight t

/-- The mask after Hunt that leak and spread turn into the mask `a` going
into the next round. -/
def linT (r : Nat) (a : State) : State := leakT r (spreadT r a)

/-- Leak, spread and the constant are exact on masks: the approximation
with the mask `linT r β` holds for every state, or fails for every state
(the constant decides which). -/
theorem lin_exact (r : Nat) (s β : State) :
    dotS (addConstant r (spreadStep r (leakStep r s))) β
      = (dotS s (linT r β) ^^ dotS (constState r) β) := afterHunt_dot r s β

/-- A trail starting at round `r`. -/
def Chain : Nat → List LStep → Prop
  | _, [] => True
  | _, [t] => LValid t
  | r, t :: u :: rest => LValid t ∧ t.m4 = linT r u.a ∧ Chain (r + 1) (u :: rest)

def total (l : List LStep) : Nat := (l.map weight).sum

/-! ## A refused step has correlation zero -/

theorem xor_self_right (y d : State) : xorState (xorState y d) d = y := by
  apply ext_rows
  intro j _
  rw [row_xorState, row_xorState]
  generalize row y j = p; generalize row d j = q
  bv_decide

theorem xor_xor_left (y d : State) : xorState (xorState y d) y = d := by
  apply ext_rows
  intro j _
  rw [row_xorState, row_xorState]
  generalize row y j = p; generalize row d j = q
  bv_decide

/-- Flipping the bits `d` of every state pairs the states up. -/
theorem balanced_of_flip (g : State → Bool) (d : State)
    (h : ∀ x, g (xorState x d) = !g x) : Balanced g :=
  ⟨fun x => xorState x d, fun x => xor_self_right x d, h⟩

theorem row_viol (h : Hunt) (mi mo : State) (i : Nat) (hi : i < 8) :
    row (viol h mi mo) i =
      if i = h.pred % 8 then (row mi i ^^^ row mo i) &&& ~~~ move (row mo h.prey) (neg h.pm)
      else if i = h.other % 8 then (row mi i ^^^ row mo i) &&& ~~~ move (row mo h.prey) (neg h.om)
      else row mi i ^^^ row mo i := by
  have h' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [row, viol, Vector.getD]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **A refused hunt step has correlation zero.** If the masks break the
model's clause for the `k`-th hunt, flipping one bit of the state always
flips the approximation. -/
theorem hunt_refused (k : Nat) (hk : k < 4) (mi mo : State)
    (hv : ¬ HuntOK (huntAt k) mi mo) : Balanced (huntApprox (huntAt k) mi mo) := by
  obtain ⟨i, e, hi, he, h1, h2⟩ := exists_bit _ hv
  apply balanced_of_flip _ (bit i e)
  intro x
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hk' with rfl | rfl | rfl | rfl <;>
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [row_viol _ _ _ _ (by decide)] at h2
     revert h2
     simp only [huntApprox, huntStep, huntAt, hunts, List.getD_cons_zero,
       List.getD_cons_succ, dotS, row_setRow, row_xorState, row_bit]
     simp [move, neg, dot, par]
     generalize row x 0 = x0; generalize row x 1 = x1; generalize row x 2 = x2; generalize row x 3 = x3; generalize row x 4 = x4; generalize row x 5 = x5; generalize row x 6 = x6; generalize row x 7 = x7
     generalize row mi 0 = p0; generalize row mi 1 = p1; generalize row mi 2 = p2; generalize row mi 3 = p3; generalize row mi 4 = p4; generalize row mi 5 = p5; generalize row mi 6 = p6; generalize row mi 7 = p7
     generalize row mo 0 = q0; generalize row mo 1 = q1; generalize row mo 2 = q2; generalize row mo 3 = q3; generalize row mo 4 = q4; generalize row mo 5 = q5; generalize row mo 6 = q6; generalize row mo 7 = q7
     bv_decide)

/-! ### React -/

theorem active_restrict (a : State) (m : Word) :
    activeCells (restrict a m) = activeCells a &&& m := by
  simp only [activeCells, row_restrict _ _ _ (by decide : 0 < 8),
    row_restrict _ _ _ (by decide : 1 < 8), row_restrict _ _ _ (by decide : 2 < 8),
    row_restrict _ _ _ (by decide : 3 < 8), row_restrict _ _ _ (by decide : 4 < 8),
    row_restrict _ _ _ (by decide : 5 < 8), row_restrict _ _ _ (by decide : 6 < 8),
    row_restrict _ _ _ (by decide : 7 < 8)]
  generalize row a 0 = a0; generalize row a 1 = a1; generalize row a 2 = a2; generalize row a 3 = a3; generalize row a 4 = a4; generalize row a 5 = a5; generalize row a 6 = a6; generalize row a 7 = a7
  bv_decide

theorem active_bit (i : Nat) (e : Word) : activeCells (bit i e) = e := by
  have hi : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨
      i % 8 = 6 ∨ i % 8 = 7 := by omega
  simp only [activeCells, row_bit]
  rcases hi with h | h | h | h | h | h | h | h <;> simp [h]

theorem dot_single (e w : Word) (he : e ≠ 0) (h1 : e &&& (e - 1) = 0) (h2 : e &&& ~~~ w = 0) :
    dot e w = true := by
  unfold dot par; bv_decide

theorem dotS_bit (i : Nat) (hi : i < 8) (e : Word) (β : State) :
    dotS (bit i e) β = dot e (row β i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  simp only [dotS, row_bit]
  have z : ∀ y : Word, dot (0#16) y = false := dot_zero_left
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [z]

/-- Two states that differ only in cells the mask does not touch have the
same masked parity. -/
theorem dotS_cells (u v β : State) (h : activeCells (xorState u v) &&& activeCells β = 0) :
    dotS u β = dotS v β := by
  revert h
  simp only [activeCells, dotS, row_xorState, dot, par]
  generalize row u 0 = u0; generalize row u 1 = u1; generalize row u 2 = u2; generalize row u 3 = u3; generalize row u 4 = u4; generalize row u 5 = u5; generalize row u 6 = u6; generalize row u 7 = u7
  generalize row v 0 = v0; generalize row v 1 = v1; generalize row v 2 = v2; generalize row v 3 = v3; generalize row v 4 = v4; generalize row v 5 = v5; generalize row v 6 = v6; generalize row v 7 = v7
  generalize row β 0 = b0; generalize row β 1 = b1; generalize row β 2 = b2; generalize row β 3 = b3; generalize row β 4 = b4; generalize row β 5 = b5; generalize row β 6 = b6; generalize row β 7 = b7
  bv_decide

theorem reactInv_react (s : State) : reactInv (react s) = s :=
  react_injective _ _ (react_reactInv (react s))

/-- One bit of `v`, restricted to the cells `m`, when there is one. -/
theorem exists_bit_in (v : State) (m : Word) (h : activeCells v &&& m ≠ 0) :
    ∃ i e, i < 8 ∧ e ≠ 0 ∧ e &&& (e - 1) = 0 ∧ e &&& ~~~ row v i = 0 ∧ e &&& ~~~ m = 0 := by
  have h' : activeCells (restrict v m) ≠ 0 := by rw [active_restrict]; exact h
  obtain ⟨i, e, hi, he, h1, h2⟩ := exists_bit _ h'
  rw [row_restrict _ _ _ hi] at h2
  refine ⟨i, e, hi, he, h1, ?_, ?_⟩
  · revert h2; generalize row v i = w; intro h2; bv_decide
  · revert h2; generalize row v i = w; intro h2; bv_decide

theorem zero_of_sub (e m c : Word) (h : e &&& ~~~ (m &&& ~~~ c) = 0) : e &&& c = 0 := by
  bv_decide

/-- **A refused React step has correlation zero.** If a cell is active in
the mask on one side of React and not on the other, the approximation is
balanced. -/
theorem react_refused (a b : State) (h : activeCells a ≠ activeCells b) :
    Balanced (reactApprox a b) := by
  have split : activeCells a &&& (activeCells a &&& ~~~ activeCells b) ≠ 0 ∨
      activeCells b &&& (activeCells b &&& ~~~ activeCells a) ≠ 0 := by
    revert h
    generalize activeCells a = p; generalize activeCells b = q
    intro h
    by_cases c : p &&& (p &&& ~~~ q) = 0
    · right; bv_decide
    · left; exact c
  rcases split with h1 | h1
  · -- a cell of the input mask that the output mask does not touch
    obtain ⟨i, e, hi, he, hs, hr, hm⟩ := exists_bit_in _ _ h1
    apply balanced_of_flip _ (bit i e)
    intro x
    have hb : e &&& activeCells b = 0 := zero_of_sub _ _ _ hm
    have same : dotS (react (xorState x (bit i e))) b = dotS (react x) b := by
      apply dotS_cells
      rw [Trail.react_cells, active_bit]; exact hb
    simp only [reactApprox, same, dotS_xorState, dotS_bit i hi, dot_single e _ he hs hr]
    cases dotS x a <;> cases dotS (react x) b <;> rfl
  · -- a cell of the output mask that the input mask does not touch
    obtain ⟨i, e, hi, he, hs, hr, hm⟩ := exists_bit_in _ _ h1
    have ha : e &&& activeCells a = 0 := zero_of_sub _ _ _ hm
    refine ⟨fun x => reactInv (xorState (react x) (bit i e)), ?_, ?_⟩
    · intro x
      simp only [react_reactInv, xor_self_right, reactInv_react]
    · intro x
      have cells : activeCells (xorState (reactInv (xorState (react x) (bit i e))) x) = e := by
        have k := Trail.react_cells x (xorState (reactInv (xorState (react x) (bit i e))) x)
        rw [Trail.xorState_cancel, react_reactInv, xor_xor_left, active_bit] at k
        exact k.symm
      have same : dotS (reactInv (xorState (react x) (bit i e))) a = dotS x a := by
        apply dotS_cells
        rw [cells]; exact ha
      simp only [reactApprox, same, react_reactInv, dotS_xorState, dotS_bit i hi,
        dot_single e _ he hs hr]
      cases dotS x a <;> cases dotS (react x) b <;> rfl

/-! ### One round -/

/-- **A round that the model refuses has a step with correlation zero**:
React, or one of the four hunts. -/
theorem refused (t : LStep) (h : ¬ LBasic t) :
    Balanced (reactApprox t.a t.m0) ∨ Balanced (huntApprox (huntAt 0) t.m0 t.m1) ∨
      Balanced (huntApprox (huntAt 1) t.m1 t.m2) ∨ Balanced (huntApprox (huntAt 2) t.m2 t.m3) ∨
      Balanced (huntApprox (huntAt 3) t.m3 t.m4) := by
  by_cases c : activeCells t.a = activeCells t.m0
  · by_cases h0 : HuntOK (huntAt 0) t.m0 t.m1
    · by_cases h1 : HuntOK (huntAt 1) t.m1 t.m2
      · by_cases h2 : HuntOK (huntAt 2) t.m2 t.m3
        · by_cases h3 : HuntOK (huntAt 3) t.m3 t.m4
          · exact absurd ⟨c, h0, h1, h2, h3⟩ h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (hunt_refused 3 (by decide) _ _ h3))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hunt_refused 2 (by decide) _ _ h2))))
      · exact Or.inr (Or.inr (Or.inl (hunt_refused 1 (by decide) _ _ h1)))
    · exact Or.inr (Or.inl (hunt_refused 0 (by decide) _ _ h0))
  · exact Or.inl (react_refused _ _ c)

/-- The four hunt steps, one after the other, are Hunt. -/
theorem hunt_four (s : State) :
    hunt s = huntStep (huntAt 3) (huntStep (huntAt 2) (huntStep (huntAt 1) (huntStep (huntAt 0) s))) :=
  rfl

/-! ## A small case

The fourth hunt is `row 4 ^= MOVE(row 5, (1, 1)) AND NOT MOVE(row 6, (0, -2))`.
With the mask on bit 0 of row 4 after it, the mask before it may gain
bit 15 of row 5 (the bit that gate reads) and no other bit of row 5.
That bit is a prey bit of the third hunt, so two gates are charged:
4 bits. They read different bits of row 6 and are not tied. -/

def exOut : State := #v[0, 0, 0, 0, 0x0001, 0, 0, 0]
def exIn : State := #v[0, 0, 0, 0, 0x0001, 0x8000, 0, 0]
def exBad : State := #v[0, 0, 0, 0, 0x0001, 0x4000, 0, 0]

theorem ex_allowed : HuntOK (huntAt 3) exIn exOut ∧ ¬ HuntOK (huntAt 3) exBad exOut ∧
    huntWeight ⟨exIn, exIn, exIn, exIn, exIn, exOut⟩ = 4 := by
  decide

end PheroHash.LinTrail
