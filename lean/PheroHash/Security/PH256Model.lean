import PheroHash.Security.PH256Hull

/-!
# Semantic coverage of PH-256 differential traces

The relaxation in the Rust trail encoder uses only cell activity
preservation through React, active Hunt gates, five tied signs, and
the actual linear difference propagation. This file proves coverage
of these semantic constraints including the initial-cell
translation normalization and weight convention, before CNF allocation. It does not yet prove the Rust or DIMACS
encoder correct.
-/
namespace PheroHash.Security.PH256Model
open PheroHash.General
open PheroHash.Security.LocalCounts
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Hunt
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256Hull

def cellActive (s : S) (p : Cell 8) : Bool := active (PheroHash.General.cellOf s p)

theorem active_xor_false (a b : Chemical) :
    active (cxor a b) = false ↔ a = b := by
  constructor
  · intro h
    funext i
    apply Classical.byContradiction
    intro he
    have e : cxor a b i = true := by
      unfold cxor
      generalize a i = x at *
      generalize b i = y at *
      cases x <;> cases y <;> simp_all
    have hh := (active_iff _).mpr ⟨i,e⟩
    rw [h] at hh
    contradiction
  · intro h
    subst b
    cases e : active (cxor a a)
    · rfl
    · obtain ⟨i,hi⟩ := (active_iff _).mp e
      unfold cxor at hi
      cases hbit : a i <;> simp [hbit] at hi

/-- React is a permutation separately in each 16-chemical cell. -/
theorem react_activity (x y : S) (p : Cell 8) :
    cellActive (sxor x y) p =
    cellActive (sxor (PheroHash.General.react x) (PheroHash.General.react y)) p := by
  change active (cxor (PheroHash.General.cellOf x p) (PheroHash.General.cellOf y p)) =
    active (cxor (PheroHash.General.kappa (PheroHash.General.cellOf x p)) (PheroHash.General.kappa (PheroHash.General.cellOf y p)))
  have h : active (cxor (PheroHash.General.cellOf x p) (PheroHash.General.cellOf y p)) = false ↔
      active (cxor (PheroHash.General.kappa (PheroHash.General.cellOf x p)) (PheroHash.General.kappa (PheroHash.General.cellOf y p))) = false := by
    rw [active_xor_false, active_xor_false]
    exact ⟨congrArg PheroHash.General.kappa, PheroHash.General.PH256.kappa16_injective _ _⟩
  cases ha : active (cxor (PheroHash.General.cellOf x p) (PheroHash.General.cellOf y p)) <;>
    cases hb : active (cxor (PheroHash.General.kappa (PheroHash.General.cellOf x p)) (PheroHash.General.kappa (PheroHash.General.cellOf y p))) <;>
      simp_all

/-- The gate-level constraints of the relaxed model, in the already
verified aligned coordinates. Inputs to gate 2 include the preceding
write to row 15. -/
def localOK (d : Chemical) (z : Fin 8 → Bool) : Prop :=
  (∀ j, act d j = false → z j = false) ∧
  (d 14 = false → d 9 = true → d 5 = true → z 0 ≠ z 3) ∧
  (d 3 = false → d 8 = true → d 0 = true → z 1 = z 4) ∧
  (d 10 = false → d 15 = true → d 7 = true → z 2 ≠ z 7) ∧
  (d 5 = false → d 14 = true → d 0 = true → z 3 = z 6) ∧
  (d 0 = false → d 3 = true → d 5 = true → z 4 ≠ z 6)

theorem local_admitted (x d : Chemical) (z : Fin 8 → Bool)
    (h : cellRealizes x d z = true) : localOK d z := by
  exact ⟨(inactiveOK_iff _ _).mp ((cell_constraint _ _ _).mp h).1,
    realized_tie_signs _ _ _ h⟩

def huntOK (d : S) (z : GateTrace) : Prop :=
  ∀ p : Cell 8, localOK (PheroHash.General.cellOf (aligned (seenDiff d z)) p) (alignedTrace z p)

theorem hunt_admitted (x d : S) (z : GateTrace) (h : realizes x d z) :
    huntOK d z := by
  intro p
  exact local_admitted _ _ _
    ((inSeen_iff_cells _ _ _).mp ((realizes_iff_seen _ _ _).mp h) p)

/-- Encoder charges one literal for each active gate unless a previously
read shared input makes it tied. Gate 6 has two candidate ties, which
cannot be simultaneous. -/
def charge (d : Chemical) (j : Fin 8) : Bool :=
  act d j &&
    !(match j.val with
      | 3 => !d 14 && d 9 && d 5
      | 4 => !d 3 && d 8 && d 0
      | 6 => (!d 5 && d 14 && d 0) || (!d 0 && d 3 && d 5)
      | 7 => !d 10 && d 15 && d 7
      | _ => false)

def chargeCount (d : Chemical) : Nat := (List.ofFn (charge d)).countP id

theorem charge_expand (d : Chemical) : charge (expand (compact d)) = charge d := by
  funext j
  have e := congrFun (expand_act d) j
  unfold charge
  rw [e]
  rfl

theorem charge_count_exact (d : Chemical) : chargeCount d = modelCost d := by
  have h : (assignments bools 11).all
      (fun x => chargeCount (expand x) == modelCost (expand x)) = true := by native_decide
  have e := beq_iff_eq.mp (List.all_eq_true.mp h (compact d)
    (assignments_complete bools bools_complete 11 (compact d)))
  rwa [chargeCount, charge_expand, ← chargeCount, (cost_expand d).2] at e

def roundOK (r : Nat) (o : RoundObservation) (b : S) : Prop :=
  (∀ p, cellActive o.a p = cellActive o.b p) ∧
  huntOK o.b o.z ∧ b = lin r (traceStage o.b o.z 8)

/-- Actual paired states satisfy every semantic constraint of a model
round and the next-state difference is its exact predicted endpoint. -/
theorem actual_round_admitted (r : Nat) (x y : S) :
    let o : RoundObservation :=
      ⟨sxor y x, sxor (PheroHash.General.react y) (PheroHash.General.react x),
        gateDelta (PheroHash.General.react x)
          (sxor (PheroHash.General.react y) (PheroHash.General.react x))⟩
    roundOK r o (sxor (PheroHash.General.round D r y) (PheroHash.General.round D r x)) := by
  dsimp only
  constructor
  · exact react_activity y x
  constructor
  · exact hunt_admitted _ _ _ (fun _ _ => rfl)
  · have e := sxor_recover _ _ _ (rfl : sxor (PheroHash.General.react y)
        (PheroHash.General.react x) = _)
    have h := realized_hunt_endpoint (PheroHash.General.react x)
      (sxor (PheroHash.General.react y) (PheroHash.General.react x))
      (gateDelta _ _) (fun _ _ => rfl)
    rw [← e] at h
    change sxor (PheroHash.General.addConstant D r (lin r (afterHunt y)))
      (PheroHash.General.addConstant D r (lin r (afterHunt x))) = _
    rw [afterLinear_sxor]
    exact congrArg (lin r) h

def diffAt (r n : Nat) (d x : S) : S :=
  sxor (runPrefix r n (sxor x d)) (runPrefix r n x)

theorem observation_admitted (r n : Nat) (d x : S) :
    roundOK (r+n) (observation r n d x) (diffAt r (n+1) d x) :=
  actual_round_admitted _ _ _

/-- Model cost uses two charges per active React cell and one per
untied active Hunt gate, giving the actual local charge count.
No product of round probabilities is inferred. -/
def roundCost (o : RoundObservation) : Nat :=
  2 * activeReact o.a + huntCost o.b o.z

theorem hunt_charge_count (d : S) (z : GateTrace) :
    (List.ofFn fun i : Fin 64 => chargeCount (cellView (aligned (seenDiff d z)) i)).sum =
      huntCost d z := by
  simp only [charge_count_exact, huntCost]


/-! Translation normalization of the relaxation. This is not a
symmetry assertion about the fixed permutation with round constants. -/
def translate (g : Cell 8) (s : S) : S := fun i p => s i (cadd p g)
def translateZ (g : Cell 8) (z : GateTrace) : GateTrace := fun j p => z j (cadd p g)

theorem translate_setRow (g : Cell 8) (s : S) (i : Nat) (a : Row 8) :
    translate g (PheroHash.General.setRow s i a) =
      PheroHash.General.setRow (translate g s) i (PheroHash.General.shift g a) := by
  funext j p
  by_cases h : j = Fin.ofNat 16 i <;>
    simp [translate, PheroHash.General.setRow, PheroHash.General.shift, h]

theorem translate_row (g : Cell 8) (s : S) (i : Nat) :
    PheroHash.General.row (translate g s) i =
      PheroHash.General.shift g (PheroHash.General.row s i) := rfl

theorem translate_seenDiff (g : Cell 8) (d : S) (z : GateTrace) :
    seenDiff (translate g d) (translateZ g z) = translate g (seenDiff d z) := by
  unfold seenDiff atRow
  rw [translate_setRow, translate_row, shift_xr]
  rfl

theorem translate_aligned (g : Cell 8) (s : S) :
    aligned (translate g s) = translate g (aligned s) := by
  funext i p
  simp only [aligned, translate]
  rw [cadd_assoc, cadd_assoc, cadd_comm (alignment i) g]

theorem translate_alignedTrace (g p : Cell 8) (z : GateTrace) :
    alignedTrace (translateZ g z) p = alignedTrace z (cadd p g) := by
  funext j
  unfold alignedTrace translateZ
  rw [cadd_assoc, cadd_assoc, cadd_comm (origin j) g]

theorem translate_huntOK (g : Cell 8) (d : S) (z : GateTrace) (h : huntOK d z) :
    huntOK (translate g d) (translateZ g z) := by
  intro p
  rw [translate_seenDiff, translate_aligned, translate_alignedTrace]
  exact h (cadd p g)

theorem translate_traceStage (g : Cell 8) (d : S) (z : GateTrace) (n : Nat) :
    traceStage (translate g d) (translateZ g z) n = translate g (traceStage d z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [traceStage, traceStage, ih]
    unfold applyGateDifference
    rw [translate_setRow, shift_xr]
    rfl

theorem shift_moved (g : Cell 8) (ms : List (Cell 8)) (a : Row 8) :
    PheroHash.General.shift g (PheroHash.General.moved ms a) =
      PheroHash.General.moved ms (PheroHash.General.shift g a) := by
  unfold PheroHash.General.moved
  rw [shift_xsum]
  apply congrArg (PheroHash.General.xsum ms)
  funext m
  rw [shift_shift, shift_shift, cadd_comm g m]

theorem fold_translate (g : Cell 8) (f : S → Nat → S) (l : List Nat)
    (h : ∀ i x, f (translate g x) i = translate g (f x i)) (x : S) :
    l.foldl f (translate g x) = translate g (l.foldl f x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, h, ih]

theorem translate_leak (g : Cell 8) (r : Nat) (s : S) :
    PheroHash.General.leakStep D r (translate g s) =
      translate g (PheroHash.General.leakStep D r s) := by
  unfold PheroHash.General.leakStep
  apply fold_translate
  intro i x
  rw [translate_setRow, shift_xr, shift_moved, translate_row, translate_row]

theorem translate_spread (g : Cell 8) (r : Nat) (s : S) :
    PheroHash.General.spreadStep D r (translate g s) =
      translate g (PheroHash.General.spreadStep D r s) := by
  unfold PheroHash.General.spreadStep
  apply fold_translate
  intro i x
  rw [translate_setRow]
  unfold PheroHash.General.spreadRow
  rw [shift_xr, shift_moved, translate_row]

theorem translate_lin (g : Cell 8) (r : Nat) (s : S) :
    lin r (translate g s) = translate g (lin r s) := by
  unfold PH256Hull.lin
  rw [translate_leak, translate_spread]

def translateObs (g : Cell 8) (o : RoundObservation) : RoundObservation :=
  ⟨translate g o.a, translate g o.b, translateZ g o.z⟩

theorem translated_admitted (g : Cell 8) (r : Nat) (o : RoundObservation) (b : S)
    (h : roundOK r o b) : roundOK r (translateObs g o) (translate g b) := by
  refine ⟨fun p => h.1 (cadd p g), translate_huntOK _ _ _ h.2.1, ?_⟩
  change translate g b = lin r (traceStage (translate g o.b) (translateZ g o.z) 8)
  rw [translate_traceStage, translate_lin, ← h.2.2]



def cells : List (Cell 8) := List.ofFn indexCell

theorem cells_complete (p : Cell 8) : p ∈ cells :=
  List.mem_ofFn.mpr ⟨cellIndex p, index_cell p⟩

theorem cells_nodup : cells.Nodup := by
  have e : cells = (List.finRange 64).map indexCell := by
    unfold cells
    rw [show List.finRange 64 = List.ofFn (fun i : Fin 64 => i) from rfl, List.map_ofFn]
    rfl
  rw [e]
  exact List.Pairwise.map _ (fun a b h e => h (by
    have he := congrArg cellIndex e
    rwa [cell_index, cell_index] at he)) (List.nodup_finRange _)

theorem translate_cells (g : Cell 8) : (cells.map (fun p => cadd p g)).Perm cells := by
  have hn : (cells.map (fun p => cadd p g)).Nodup := List.Pairwise.map _
    (fun a b h e => h (by
      have he := congrArg (fun p => cadd p (negCell g)) e
      rwa [cadd_neg, cadd_neg] at he)) cells_nodup
  apply (List.perm_ext_iff_of_nodup hn cells_nodup).mpr
  intro p
  exact ⟨fun _ => cells_complete p, fun _ => List.mem_map.mpr
    ⟨cadd p (negCell g), cells_complete _, cadd_neg' _ _⟩⟩

theorem activeReact_cells (d : S) :
    activeReact d = cells.countP (cellActive d) := by
  simp only [activeReact, cells]
  rfl

theorem translate_activeReact (g : Cell 8) (d : S) :
    activeReact (translate g d) = activeReact d := by
  rw [activeReact_cells, activeReact_cells, ← (translate_cells g).countP_eq (cellActive d),
    List.countP_map]
  rfl

theorem sum_perm {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem huntCost_cells (d : S) (z : GateTrace) :
    huntCost d z =
      (cells.map (fun p => modelCost (PheroHash.General.cellOf (aligned (seenDiff d z)) p))).sum := by
  simp only [huntCost, cells, List.map_ofFn]
  rfl

theorem translate_huntCost (g : Cell 8) (d : S) (z : GateTrace) :
    huntCost (translate g d) (translateZ g z) = huntCost d z := by
  rw [huntCost_cells, huntCost_cells, translate_seenDiff, translate_aligned]
  have e := sum_perm ((translate_cells g).map
    (fun p => modelCost (PheroHash.General.cellOf (aligned (seenDiff d z)) p)))
  rw [List.map_map] at e
  exact e

theorem translate_roundCost (g : Cell 8) (o : RoundObservation) :
    roundCost (translateObs g o) = roundCost o := by
  unfold roundCost translateObs
  rw [translate_activeReact, translate_huntCost]

theorem diffAt_zero (r : Nat) (d x : S) : diffAt r 0 d x = d := by
  funext j p
  change ((x j p ^^ d j p) ^^ x j p) = d j p
  cases x j p <;> cases d j p <;> rfl

/-- Shift an actual nonzero trail to the model's mandatory active
cell (0,0). This preserves relaxation membership and every cost, not
necessarily actual realizability under the fixed round constants. -/
theorem normalized_actual (r : Nat) (d x : S) (h : ∃ p, cellActive d p = true) :
    ∃ g : Cell 8,
      cellActive (translate g (diffAt r 0 d x)) (0,0) = true ∧
      ∀ i,
        roundOK (r+i) (translateObs g (observation r i d x))
          (translate g (diffAt r (i+1) d x)) ∧
        roundCost (translateObs g (observation r i d x)) =
          roundCost (observation r i d x) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g, ?_, fun i => ⟨translated_admitted _ _ _ _ (observation_admitted _ _ _ _),
    translate_roundCost _ _⟩⟩
  rw [diffAt_zero]
  change active (PheroHash.General.cellOf d (cadd (0,0) g)) = true
  have e : cadd (0,0) g = g := by
    apply Prod.ext <;> apply Fin.ext <;> simp [cadd]
  rwa [e]


theorem nonzero_active (d : S) (h : d ≠ fun _ _ => false) :
    ∃ p, cellActive d p = true := by
  apply Classical.byContradiction
  intro hn
  apply h
  funext j p
  cases e : d j p
  · rfl
  · exact False.elim (hn ⟨p, (active_iff _).mpr ⟨j,e⟩⟩)

def windowCost (n : Nat) (obs : Nat → RoundObservation) : Nat :=
  ((List.range n).map fun i => 2 * activeReact (obs i).a).sum +
  ((List.range (n-1)).map fun i => huntCost (obs i).b (obs i).z).sum

theorem translated_windowCost (g : Cell 8) (n : Nat) (obs : Nat → RoundObservation) :
    windowCost n (fun i => translateObs g (obs i)) = windowCost n obs := by
  unfold windowCost
  simp only [translateObs, translate_activeReact, translate_huntCost]

/-- A semantic witness for every nonzero realized trace window, with
the exact initial-cell normalization and cost convention of model():
n React charges and n-1 Hunt charges, omitting the final Hunt. -/
theorem actual_window_admitted (r n : Nat) (d x : S) (hd : d ≠ fun _ _ => false) :
    ∃ obs : Nat → RoundObservation,
      cellActive (obs 0).a (0,0) = true ∧
      (∀ i, roundOK (r+i) (obs i) (obs (i+1)).a) ∧
      windowCost n obs = windowCost n (fun i => observation r i d x) := by
  obtain ⟨g,hg,h⟩ := normalized_actual r d x (nonzero_active d hd)
  exact ⟨fun i => translateObs g (observation r i d x), hg,
    fun i => (h i).1, translated_windowCost _ _ _⟩



/-! Boolean clause semantics for the encoder's elementary gadgets.
This verifies the logical gadgets, not variable allocation or serializing
the complete Rust CNF. -/
def clause (xs : List Bool) : Bool := xs.any id

theorem xor_clauses (a b t : Bool) :
    (clause [!t,a,b] && clause [!t,!a,!b] &&
     clause [t,!a,b] && clause [t,a,!b]) = true ↔ t = (a ^^ b) := by
  cases a <;> cases b <;> cases t <;> decide

theorem or_clauses (xs : List Bool) (y : Bool) :
    ((xs.all fun x => clause [!x,y]) && clause ((!y) :: xs)) = true ↔ y = xs.any id := by
  induction xs with
  | nil => cases y <;> decide
  | cons a xs ih =>
    cases y <;> cases a <;> simp_all [clause, List.all_eq_true, List.any_eq_true]

theorem maybe_clause (active z : Bool) :
    clause [!z,active] = true ↔ (active = false → z = false) := by
  cases active <;> cases z <;> decide

/-- The Rust tied-pair gadget expresses either opposite or equal
gate-output differences precisely when the shared input is inactive
and both private inputs active. Its additional charge is disabled
exactly on that tie. -/
theorem tie_clauses (mine theirs theirOther z oldZ opposite charged : Bool) :
    let notTied := clause [mine,!theirs,!theirOther]
    let parityOK := if opposite then z ^^ oldZ else !(z ^^ oldZ)
    (clause [notTied,parityOK] = true ↔
      (mine = false → theirs = true → theirOther = true →
        (if opposite then z ≠ oldZ else z = oldZ))) ∧
    (!(clause [!charged,!notTied])) = (charged && notTied) := by
  cases mine <;> cases theirs <;> cases theirOther <;>
    cases z <;> cases oldZ <;> cases opposite <;> cases charged <;> decide

-- The assignment used by the sequential cardinality counter:
-- counter row j is true iff the prefix has at least j+1 true bits.
def counter (xs : List Bool) (j : Nat) : Bool := decide (j < xs.countP id)

theorem counter_initial (x : Bool) :
    clause [!x,counter [x] 0] = true ∧
    ∀ j, 0 < j → counter [x] j = false := by
  constructor
  · cases x <;> decide
  · intro j hj
    cases x <;> simp [counter] <;> omega

theorem counter_step (x : Bool) (xs : List Bool) (k : Nat)
    (hk : 0 < k) (hweight : (x::xs).countP id ≤ k) :
    clause [!x, counter (x::xs) 0] = true ∧
    clause [!(counter xs 0), counter (x::xs) 0] = true ∧
    (∀ j, 0 < j → j < k →
      clause [!x, !(counter xs (j-1)), counter (x::xs) j] = true ∧
      clause [!(counter xs j), counter (x::xs) j] = true) ∧
    clause [!x, !(counter xs (k-1))] = true := by
  cases x <;>
    simp [clause, counter] at *
  constructor
  · intro j hj hjk
    omega
  · omega


end PheroHash.Security.PH256Model
