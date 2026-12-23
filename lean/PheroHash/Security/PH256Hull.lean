import PheroHash.Security.PH256Trace

/-!
# A PH-256 one-round endpoint differential bound

Nine chemicals are never written by Hunt. Their output differences constrain
React, even after summing over every intermediate gate trace. For every
active input chemical at least one untouched output is within the preceding
four positions of the local rule. Its bit derivative has probability <=3/4,
checked on an eight-bit projected table. This gives an actual (weak)
one-round hull bound, without assuming independence between gates/rounds.
-/
namespace PheroHash.Security.PH256Hull
open PheroHash.General
open PheroHash.Security.LocalCounts
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Hunt
open PheroHash.Security.PH256Trace

def kept : List (Fin 16) := [0,1,4,5,6,7,8,10,14]
def cover (j : Fin 16) : Fin 16 × Nat :=
  ([(14,2),(0,1),(1,1),(1,2),(1,3),(4,1),(5,1),(6,1),
    (7,1),(8,1),(8,2),(10,1),(10,2),(10,3),(10,4),(14,1)] :
    List (Fin 16 × Nat)).getD j.val (0,1)

theorem cover_ok (j : Fin 16) :
    (cover j).1 ∈ kept ∧ 1 ≤ (cover j).2 ∧ (cover j).2 ≤ 4 ∧
    next (cover j).1 (cover j).2 = j := by
  rcases j with ⟨j,hj⟩
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
    j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +revert

theorem hunt_keeps (x : S) (i : Fin 16) (hi : i ∈ kept) :
    PheroHash.General.hunt PheroHash.General.PH256.design x i = x i := by
  simp [kept] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def bitFollows (a : BitVec 8) (v : Bool) (x : BitVec 8) : Bool :=
  (PheroHash.kappa (x ^^^ a) ^^^ PheroHash.kappa x).getLsbD 0 == v

def bitCount (a : BitVec 8) (v : Bool) : Nat := bytes.countP (bitFollows a v)

/-- For any nonzero difference on the four nonlinear inputs of
the first projected output, its derivative takes either value at
most 192 times out of 256. -/
theorem bit_count_bound (a : BitVec 8) (v : Bool)
    (h : ∃ k, 1 ≤ k ∧ k ≤ 4 ∧ a.getLsbD k = true) :
    bitCount a v ≤ 192 := by
  have check := PheroHash.ReactCost.all_bytes (fun a =>
    !(a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3 || a.getLsbD 4) ||
    (decide (bitCount a false ≤ 192) && decide (bitCount a true ≤ 192)))
    (by native_decide) a
  obtain ⟨k,h1,h4,hk⟩ := h
  have e : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have ha : (a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3 || a.getLsbD 4) = true := by
    rcases e with rfl|rfl|rfl|rfl <;> simp [hk]
  rw [ha] at check
  have hb : bitCount a false ≤ 192 ∧ bitCount a true ≤ 192 := by simpa using check
  cases v <;> first | exact hb.1 | exact hb.2

def projectedFollows (a b x : Chemical) : Bool :=
  kept.all fun i => derivative a x i == b i

def projectedCellCount (a b : Chemical) : Nat :=
  cellInputs.countP (projectedFollows a b)

theorem projectedFollows_iff (a b x : Chemical) :
    projectedFollows a b x = true ↔ ∀ i ∈ kept, derivative a x i = b i := by
  simp [projectedFollows, List.all_eq_true]

theorem projected_bit (a x : Chemical) (i : Fin 16) :
    (PheroHash.kappa (half i x 0 ^^^ half i a 0) ^^^
      PheroHash.kappa (half i x 0)).getLsbD 0 = derivative a x i := by
  rw [BitVec.getLsbD_xor, ← half_xor, kappa_half_bit _ _ _ (by decide : 0 < 4),
    kappa_half_bit _ _ _ (by decide : 0 < 4)]
  have e : next i 0 = i := by
    apply Fin.ext
    simp [next, Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
  rw [e]
  rfl

theorem projected_cell_bound (a b : Chemical) (h : ∃ j, a j = true) :
    projectedCellCount a b ≤ 49152 := by
  obtain ⟨j,hj⟩ := h
  let i := (cover j).1
  let k := (cover j).2
  obtain ⟨hi,hk1,hk4,he⟩ := cover_ok j
  have hbit : (half i a 0).getLsbD k = true := by
    rw [half_get _ _ _ (by omega)]
    exact he ▸ hj
  have hcount : projectedCellCount a b ≤
      cellInputs.countP (fun x => bitFollows (half i a 0) (b i) (half i x 0)) := by
    unfold projectedCellCount
    apply count_mono
    intro x hx
    rw [bitFollows, projected_bit, beq_iff_eq]
    exact (projectedFollows_iff _ _ _).mp hx i hi
  rw [half_count] at hcount
  exact Nat.le_trans hcount (Nat.mul_le_mul_right 256 (bit_count_bound _ _ ⟨k,hk1,hk4,hbit⟩))

noncomputable def projectedCount (a b : S) : Nat := by
  classical
  exact stateInputs.countP fun x => decide (∀ p,
    projectedFollows (PheroHash.General.cellOf a p) (PheroHash.General.cellOf b p)
      (PheroHash.General.cellOf x p) = true)

theorem projected_count_exact (a b : S) :
    projectedCount a b = (List.ofFn fun i : Fin 64 =>
      projectedCellCount (cellView a i) (cellView b i)).prod := by
  classical
  unfold projectedCount projectedCellCount stateInputs
  rw [List.countP_map, ← assignment_count cellInputs 64]
  apply List.countP_congr
  intro f _
  simp only [Function.comp_apply, decide_eq_true_eq, accepts_iff, cellView]
  have e (c : Cell 8) : PheroHash.General.cellOf (stateView f) c = f (cellIndex c) := rfl
  constructor
  · intro h i
    have hh := h (indexCell i)
    rw [e, cell_index] at hh
    exact hh
  · intro h c
    have hh := h (cellIndex c)
    rw [index_cell] at hh
    rw [e]
    exact hh

theorem projected_count_bound (a b : S) :
    projectedCount a b ≤ 49152^activeReact a * 65536^(64-activeReact a) := by
  rw [projected_count_exact]
  have h := prod_le 64 (fun i => projectedCellCount (cellView a i) (cellView b i))
      (fun i => if active (cellView a i) then 49152 else 65536) (by
    intro i
    cases he : active (cellView a i)
    · simp only [projectedCellCount, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans List.countP_le_length (by rw [cellInputs_length]; exact Nat.le_refl _)
    · simp only [↓reduceIte]
      exact projected_cell_bound _ _ ((active_iff _).mp he))
  have eq : (List.ofFn fun i : Fin 64 => if active (cellView a i) then 49152 else 65536) =
      ((List.ofFn fun i : Fin 64 => active (cellView a i)).map fun e => if e then 49152 else 65536) := by
    rw [List.map_ofFn]; rfl
  rw [eq, chosen_product, List.length_ofFn] at h
  exact h

def afterHunt (s : S) : S :=
  PheroHash.General.hunt PheroHash.General.PH256.design (PheroHash.General.react s)

noncomputable def afterHuntCount (a b : S) : Nat := by
  classical
  exact stateInputs.countP fun x => decide (sxor (afterHunt (sxor x a)) (afterHunt x) = b)

/-- Every actual React/Hunt endpoint satisfies all nine unchanged
chemical constraints simultaneously, before any numerical relaxation. -/
theorem afterHunt_projected_upper (a b : S) :
    afterHuntCount a b ≤ projectedCount a b := by
  classical
  unfold afterHuntCount projectedCount
  refine count_mono stateInputs _ _ ?_
  intro x h
  have he := decide_eq_true_eq.mp h
  apply decide_eq_true_eq.mpr
  intro p
  apply (projectedFollows_iff _ _ _).mpr
  intro i hi
  have hh := congrFun (congrFun he i) p
  change (afterHunt (sxor x a) i p ^^ afterHunt x i p) = b i p at hh
  rw [afterHunt, afterHunt, hunt_keeps _ _ hi, hunt_keeps _ _ hi] at hh
  exact hh

theorem afterHunt_hull (a b : S) :
    afterHuntCount a b ≤ 49152^activeReact a * 65536^(64-activeReact a) :=
  Nat.le_trans (afterHunt_projected_upper a b) (projected_count_bound a b)

abbrev D := PheroHash.General.PH256.design

def lin (r : Nat) (x : S) : S :=
  PheroHash.General.spreadStep D r (PheroHash.General.leakStep D r x)

theorem row_sxor (x y : S) (i : Nat) :
    PheroHash.General.row (sxor x y) i =
      PheroHash.General.xr (PheroHash.General.row x i) (PheroHash.General.row y i) := rfl

theorem setRow_sxor (x y : S) (i : Nat) (a b : Row 8) :
    sxor (PheroHash.General.setRow x i a) (PheroHash.General.setRow y i b) =
      PheroHash.General.setRow (sxor x y) i (PheroHash.General.xr a b) := by
  funext j p
  by_cases h : j = Fin.ofNat 16 i <;> simp [PheroHash.General.setRow, sxor, PheroHash.General.xr,h]

theorem moved_xor (ms : List (Cell 8)) (x y : Row 8) :
    PheroHash.General.moved ms (PheroHash.General.xr x y) =
      PheroHash.General.xr (PheroHash.General.moved ms x) (PheroHash.General.moved ms y) := by
  unfold PheroHash.General.moved
  simp only [shift_xr, xsum_xr]

theorem xr_rearrange (a b c d : Row 8) :
    PheroHash.General.xr (PheroHash.General.xr a b) (PheroHash.General.xr c d) =
      PheroHash.General.xr (PheroHash.General.xr a c) (PheroHash.General.xr b d) := by
  funext p
  unfold PheroHash.General.xr
  generalize a p = w
  generalize b p = x
  generalize c p = y
  generalize d p = z
  cases w <;> cases x <;> cases y <;> cases z <;> rfl

theorem fold_sxor (f : S → Nat → S) (l : List Nat)
    (h : ∀ i x y, sxor (f x i) (f y i) = f (sxor x y) i)
    (x y : S) : sxor (l.foldl f x) (l.foldl f y) = l.foldl f (sxor x y) := by
  induction l generalizing x y with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih, h]

theorem leakStep_sxor (r : Nat) (x y : S) :
    sxor (PheroHash.General.leakStep D r x) (PheroHash.General.leakStep D r y) =
      PheroHash.General.leakStep D r (sxor x y) := by
  unfold PheroHash.General.leakStep
  apply fold_sxor
  intro i a b
  rw [setRow_sxor, row_sxor, row_sxor, moved_xor, xr_rearrange]

theorem spreadStep_sxor (r : Nat) (x y : S) :
    sxor (PheroHash.General.spreadStep D r x) (PheroHash.General.spreadStep D r y) =
      PheroHash.General.spreadStep D r (sxor x y) := by
  unfold PheroHash.General.spreadStep
  apply fold_sxor
  intro i a b
  rw [setRow_sxor, row_sxor]
  unfold PheroHash.General.spreadRow
  rw [moved_xor, xr_rearrange]

theorem afterLinear_sxor (r : Nat) (x y : S) :
    sxor (PheroHash.General.addConstant D r (lin r x))
      (PheroHash.General.addConstant D r (lin r y)) = lin r (sxor x y) := by
  have h : sxor (PheroHash.General.addConstant D r (lin r x))
      (PheroHash.General.addConstant D r (lin r y)) = sxor (lin r x) (lin r y) := by
    funext i p
    unfold sxor PheroHash.General.addConstant PheroHash.General.xr
    generalize lin r x i p = a
    generalize lin r y i p = b
    generalize D.rc r i.val p = c
    cases a <;> cases b <;> cases c <;> rfl
  rw [h, lin, lin, lin, spreadStep_sxor, leakStep_sxor]

theorem lin_injective (r : Nat) (x y : S) (h : lin r x = lin r y) : x = y := by
  exact PheroHash.General.leakStep_injective D PheroHash.General.PH256.valid.jump r _ _
    (PheroHash.General.spreadStep_injective D 3 PheroHash.General.PH256.valid.side
      PheroHash.General.PH256.valid.spread r _ _ h)

theorem lin_surjective (r : Nat) (y : S) : ∃ x, lin r x = y := by
  have h := injective_enumeration (lin r) (lin_injective r)
  have e : y ∈ stateInputs.map (lin r) := h.symm.subset (stateInputs_complete y)
  obtain ⟨x, _, hx⟩ := List.mem_map.mp e
  exact ⟨x,hx⟩

noncomputable def roundCount (r : Nat) (a b : S) : Nat := by
  classical
  exact stateInputs.countP fun x =>
    decide (sxor (PheroHash.General.round D r (sxor x a)) (PheroHash.General.round D r x) = b)

/-- An actual full-round endpoint differential count equals the
React/Hunt endpoint count after transporting the output difference
through the bijective linear part. -/
theorem round_count_exact (r : Nat) (a b : S) :
    roundCount r a (lin r b) = afterHuntCount a b := by
  classical
  unfold roundCount afterHuntCount
  apply List.countP_congr
  intro x _
  simp only [decide_eq_true_eq]
  change sxor (PheroHash.General.addConstant D r (lin r (afterHunt (sxor x a))))
      (PheroHash.General.addConstant D r (lin r (afterHunt x))) = lin r b ↔ _
  rw [afterLinear_sxor]
  exact ⟨lin_injective r _ _, congrArg (lin r)⟩

/-- Keep the joint projected cell counts, not merely their common
upper bound. Because the affine tail is invertible, every output
difference is covered by choosing its unique pre-tail difference.
This only concerns one actual round; no multi-round composition. -/
theorem round_projected_product (r : Nat) (a b : S) :
    roundCount r a (lin r b) ≤ (List.ofFn fun i : Fin 64 =>
      projectedCellCount (cellView a i) (cellView b i)).prod := by
  rw [round_count_exact, ← projected_count_exact]
  exact afterHunt_projected_upper a b

theorem projected_product_le_uniform (a b : S) :
    (List.ofFn fun i : Fin 64 =>
      projectedCellCount (cellView a i) (cellView b i)).prod ≤
        49152^activeReact a * 65536^(64-activeReact a) := by
  rw [← projected_count_exact]
  exact projected_count_bound a b

/-- A weak but unconditional one-round differential hull bound for
any PH-256 endpoint, covering every intermediate gate trace. Normalize
by 2^1024 to obtain (3/4)^k for k active input cells. -/
theorem one_round_hull (r : Nat) (a b : S) :
    roundCount r a b ≤ 49152^activeReact a * 65536^(64-activeReact a) := by
  obtain ⟨c,h⟩ := lin_surjective r b
  rw [← h, round_count_exact]
  exact afterHunt_hull a c

end PheroHash.Security.PH256Hull
