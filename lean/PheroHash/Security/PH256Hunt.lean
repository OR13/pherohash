import PheroHash.Security.PH256React

/-!
# Exact PH-256 Hunt differential counts for a specified gate trace

The PH-256 Hunt sequence contains eight gates per cell. Some share inputs,
and row 12 is written twice. A gate trace specifies all eight output
differences, not merely the final state difference. The coordinate change
below accounts for row 15 being read after it is written and aligns the
three connected paths of gate inputs. The enumeration is symbolic.
-/
namespace PheroHash.Security.PH256Hunt
open PheroHash.General
open PheroHash.Security.LocalCounts
open PheroHash.Security.PH256React
abbrev G := PheroHash.General.Hunt 8
abbrev GateTrace := Fin 8 → Row 8

def gate (j : Fin 8) : G := PheroHash.General.PH256.hunts.getD j.val (⟨0,0,(0,0),0,(0,0)⟩)
def atRow (s : S) (j : Nat) : Row 8 := PheroHash.General.row s j

def gateValue (s : S) (g : G) (p : Cell 8) : Bool :=
  atRow s g.pred (cadd p g.pm) && !(atRow s g.other (cadd p g.om))

def stage (s : S) (j : Nat) : S :=
  (PheroHash.General.PH256.hunts.take j).foldl PheroHash.General.huntStep s

def gateDelta (s d : S) (j : Fin 8) (p : Cell 8) : Bool :=
  gateValue (stage (sxor s d) j.val) (gate j) p ^^ gateValue (stage s j.val) (gate j) p

def realizes (s d : S) (z : GateTrace) : Prop := ∀ j p, gateDelta s d j p = z j p

/-- The only written row subsequently read by the gate sequence is
row 15, written by gate 1 and read by gate 2. -/
def seen (s : S) : S := PheroHash.General.huntStep s (gate 1)

theorem seen_at (s : S) (j : Fin 16) (p : Cell 8) :
    seen s j p = if j = 15 then s j p ^^ gateValue s (gate 1) p else s j p := by
  by_cases h : j = 15
  · subst j
    rfl
  · simp [seen, gate, PheroHash.General.PH256.hunts, PheroHash.General.huntStep,
      PheroHash.General.setRow, h]

theorem gate1_seen (s : S) (p : Cell 8) :
    gateValue (seen s) (gate 1) p = gateValue s (gate 1) p := by rfl

theorem seen_twice (s : S) : seen (seen s) = s := by
  funext j p
  rw [seen_at, gate1_seen, seen_at]
  by_cases h : j = 15 <;> simp only [h, ↓reduceIte]
  · generalize s j p = a
    generalize gateValue s (gate 1) p = b
    bv_decide
theorem seen_enumeration : (stateInputs.map seen).Perm stateInputs := by
  have hn : (stateInputs.map seen).Nodup := List.Pairwise.map _
    (fun a b h e => h (by simpa [seen_twice] using congrArg seen e)) stateInputs_nodup
  apply (List.perm_ext_iff_of_nodup hn stateInputs_nodup).2
  intro x
  exact ⟨fun _ => stateInputs_complete x, fun _ => List.mem_map.mpr
    ⟨seen x, stateInputs_complete _, seen_twice x⟩⟩

-- Express the input to each gate in the seen coordinates.
theorem gate_seen (s : S) (j : Fin 8) (p : Cell 8) :
    gateValue (stage s j.val) (gate j) p = gateValue (seen s) (gate j) p := by
  rcases j with ⟨j,hj⟩
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rfl

def seenDiff (d : S) (z : GateTrace) : S :=
  PheroHash.General.setRow d 15 (PheroHash.General.xr (atRow d 15) (z 1))

theorem seen_diff (s d : S) (z : GateTrace)
    (h : ∀ p, gateDelta s d 1 p = z 1 p) :
    sxor (seen (sxor s d)) (seen s) = seenDiff d z := by
  funext j p
  have h' := h p
  have hg : gateDelta s d 1 p = (gateValue (sxor s d) (gate 1) p ^^ gateValue s (gate 1) p) := by rfl
  rw [hg] at h'
  unfold sxor
  rw [seen_at, seen_at]
  by_cases hj : j = 15
  · subst j
    simp only [seenDiff, PheroHash.General.setRow, atRow, PheroHash.General.row,
      ↓reduceIte] 
    change (((s 15 p ^^ d 15 p) ^^ gateValue (sxor s d) (gate 1) p) ^^
      (s 15 p ^^ gateValue s (gate 1) p)) = (d 15 p ^^ z 1 p)
    rw [← h']
    generalize s 15 p = a
    generalize d 15 p = b
    generalize gateValue (sxor s d) (gate 1) p = c
    generalize gateValue s (gate 1) p = e
    bv_decide
  · have hj' : j ≠ Fin.ofNat 16 15 := hj
    simp only [hj, hj', ↓reduceIte, seenDiff, PheroHash.General.setRow]
    change ((s j p ^^ d j p) ^^ s j p) = d j p
    generalize s j p = a
    generalize d j p = b
    bv_decide


def gateDerivative (x d : S) (j : Fin 8) (p : Cell 8) : Bool :=
  gateValue (sxor x d) (gate j) p ^^ gateValue x (gate j) p

def inSeen (x d : S) (z : GateTrace) : Prop :=
  ∀ j p, gateDerivative x (seenDiff d z) j p = z j p

theorem sxor_recover (x y d : S) (h : sxor x y = d) : x = sxor y d := by
  rw [← h]
  funext j p
  unfold sxor
  generalize x j p = a
  generalize y j p = b
  bv_decide

theorem seen_gate1_diff (x d : S) (z : GateTrace) (p : Cell 8) :
    gateDerivative (seen x) (seenDiff d z) 1 p = gateDelta x d 1 p := by rfl

theorem realizes_iff_seen (x d : S) (z : GateTrace) :
    realizes x d z ↔ inSeen (seen x) d z := by
  constructor
  · intro h
    have e := sxor_recover _ _ _ (seen_diff x d z (h 1))
    intro j p
    unfold gateDerivative
    rw [← e, ← gate_seen (sxor x d), ← gate_seen x]
    exact h j p
  · intro h
    have h1 : ∀ p, gateDelta x d 1 p = z 1 p := by
      intro p
      rw [← seen_gate1_diff x d z]
      exact h 1 p
    have e := sxor_recover _ _ _ (seen_diff x d z h1)
    intro j p
    unfold gateDelta
    rw [gate_seen, gate_seen, e]
    exact h j p

/-! The actual input graph forms three paths:
9–14–5–0–3–8, 15–10–7, and 1–4.
Choose one shift per chemical so that all gates of a path read bits at
the same logical cell. The gate-output trace is shifted correspondingly. -/
def alignment (i : Fin 16) : Cell 8 :=
  ([(6,4),(0,0),(0,0),(6,3),(2,0),(4,7),(0,0),(2,5),
    (3,0),(0,0),(5,5),(0,0),(0,0),(0,0),(3,0),(0,0)] : List (Cell 8)).getD i.val (0,0)

def origin (j : Fin 8) : Cell 8 :=
  ([(0,4),(1,1),(4,2),(1,0),(2,7),(0,0),(7,5),(2,2)] : List (Cell 8)).getD j.val (0,0)

def negCell (p : Cell 8) : Cell 8 :=
  (⟨(8-p.1.val)%8, by omega⟩,⟨(8-p.2.val)%8, by omega⟩)

theorem cadd_neg (p g : Cell 8) : cadd (cadd p g) (negCell g) = p := by
  apply Prod.ext <;> apply Fin.ext <;> simp [cadd, negCell, Fin.val_add] <;> omega

theorem cadd_neg' (p g : Cell 8) : cadd (cadd p (negCell g)) g = p := by
  rw [cadd_assoc, cadd_comm (negCell g) g, ← cadd_assoc, cadd_neg]

def aligned (x : S) : S := fun i p => x i (cadd p (alignment i))
def unaligned (x : S) : S := fun i p => x i (cadd p (negCell (alignment i)))

theorem aligned_unaligned (x : S) : aligned (unaligned x) = x := by
  funext i p
  simp [aligned, unaligned, cadd_neg]

theorem unaligned_aligned (x : S) : unaligned (aligned x) = x := by
  funext i p
  simp [aligned, unaligned, cadd_neg']

theorem alignment_ok (j : Fin 8) :
    cadd (origin j) (gate j).pm = alignment (Fin.ofNat 16 (gate j).pred) ∧
    cadd (origin j) (gate j).om = alignment (Fin.ofNat 16 (gate j).other) := by
  rcases j with ⟨j,hj⟩
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +revert

def pred (j : Fin 8) : Fin 16 := Fin.ofNat 16 (gate j).pred
def other (j : Fin 8) : Fin 16 := Fin.ofNat 16 (gate j).other

def cellGate (x : Chemical) (j : Fin 8) : Bool := x (pred j) && !x (other j)
def cellGateDerivative (x d : Chemical) (j : Fin 8) : Bool :=
  cellGate (cxor x d) j ^^ cellGate x j

def alignedTrace (z : GateTrace) (p : Cell 8) : Fin 8 → Bool :=
  fun j => z j (cadd p (origin j))

theorem gate_align (x : S) (j : Fin 8) (p : Cell 8) :
    gateValue x (gate j) (cadd p (origin j)) =
      cellGate (PheroHash.General.cellOf (aligned x) p) j := by
  simp only [gateValue, atRow, PheroHash.General.row, cellGate, PheroHash.General.cellOf,
    aligned, pred, other, cadd_assoc]
  rw [(alignment_ok j).1, (alignment_ok j).2]

theorem gate_derivative_align (x d : S) (j : Fin 8) (p : Cell 8) :
    gateDerivative x d j (cadd p (origin j)) =
      cellGateDerivative (PheroHash.General.cellOf (aligned x) p)
        (PheroHash.General.cellOf (aligned d) p) j := by
  rw [gateDerivative, gate_align, gate_align]
  rfl

def cellRealizes (x d : Chemical) (z : Fin 8 → Bool) : Bool :=
  accepts (fun j v => v == z j) (cellGateDerivative x d)

theorem cellRealizes_iff (x d : Chemical) (z : Fin 8 → Bool) :
    cellRealizes x d z = true ↔ ∀ j, cellGateDerivative x d j = z j := by
  simp only [cellRealizes, accepts_iff, beq_iff_eq]

theorem inSeen_iff_cells (x d : S) (z : GateTrace) :
    inSeen x d z ↔ ∀ p, cellRealizes (PheroHash.General.cellOf (aligned x) p)
      (PheroHash.General.cellOf (aligned (seenDiff d z)) p) (alignedTrace z p) = true := by
  constructor
  · intro h p
    rw [cellRealizes_iff]
    intro j
    rw [← gate_derivative_align]
    exact h j (cadd p (origin j))
  · intro h j p
    have he := (cellRealizes_iff _ _ _).mp (h (cadd p (negCell (origin j)))) j
    rw [← gate_derivative_align, cadd_neg'] at he
    unfold alignedTrace at he
    rw [cadd_neg'] at he
    exact he

noncomputable def huntTraceCount (d : S) (z : GateTrace) : Nat := by
  classical
  exact stateInputs.countP fun x => decide (realizes x d z)

def cellTraceCount (d : Chemical) (z : Fin 8 → Bool) : Nat :=
  cellInputs.countP fun x => cellRealizes x d z

theorem aligned_enumeration : (stateInputs.map aligned).Perm stateInputs := by
  have hn : (stateInputs.map aligned).Nodup := List.Pairwise.map _
    (fun a b h e => h (by simpa [unaligned_aligned] using congrArg unaligned e)) stateInputs_nodup
  apply (List.perm_ext_iff_of_nodup hn stateInputs_nodup).2
  intro x
  exact ⟨fun _ => stateInputs_complete x, fun _ => List.mem_map.mpr
    ⟨unaligned x, stateInputs_complete _, aligned_unaligned x⟩⟩

/-- Exact full-state count for a specified sequence of all eight Hunt
gate output differences. No independence assumed between gates; all
shared inputs remain together in the 16-chemical cell count. -/
theorem hunt_trace_exact (d : S) (z : GateTrace) :
    huntTraceCount d z = (List.ofFn fun i : Fin 64 =>
      cellTraceCount (cellView (aligned (seenDiff d z)) i)
        (alignedTrace z (indexCell i))).prod := by
  classical
  unfold huntTraceCount cellTraceCount
  let p : S → Bool := fun x => decide (∀ c,
    cellRealizes (PheroHash.General.cellOf x c)
      (PheroHash.General.cellOf (aligned (seenDiff d z)) c) (alignedTrace z c) = true)
  have he : stateInputs.countP (fun x => decide (realizes x d z)) =
      stateInputs.countP (p ∘ aligned ∘ seen) := by
    apply List.countP_congr
    intro x _
    simp only [p, Function.comp_apply, decide_eq_true_eq]
    exact (realizes_iff_seen x d z).trans (inSeen_iff_cells (seen x) d z)
  rw [he]
  change stateInputs.countP ((p ∘ aligned) ∘ seen) = _
  rw [← List.countP_map (f := seen), seen_enumeration.countP_eq, ← List.countP_map (f := aligned), aligned_enumeration.countP_eq]
  unfold stateInputs
  rw [List.countP_map, ← assignment_count cellInputs 64]
  apply List.countP_congr
  intro f _
  simp only [Function.comp_apply, p, decide_eq_true_eq, accepts_iff,
    cellView]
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


/-! Convert each active/active edge to a single coordinate equation
by a reversible shear along the forest. Leaves precede roots, so
when a child is changed its parent still holds the original bit. -/
abbrev Edge := Fin 16 × Fin 16
def edges : List Edge := [(8,3),(3,0),(0,5),(5,14),(14,9),(7,10),(10,15),(4,1)]

def shear (d x : Chemical) (e : Edge) : Chemical := fun i =>
  if i = e.1 then x i ^^ (d i && d e.2 && x e.2) else x i

def coords (d x : Chemical) : Chemical := edges.foldl (shear d) x
def coordsInv (d x : Chemical) : Chemical := edges.reverse.foldl (shear d) x

theorem shear_twice (d x : Chemical) (e : Edge) (h : e.1 ≠ e.2) :
    shear d (shear d x e) e = x := by
  funext i
  by_cases hi : i = e.1
  · subst i
    have h' : e.2 ≠ e.1 := Ne.symm h
    simp only [shear, ↓reduceIte, h']
    generalize x e.1 = a
    generalize x e.2 = b
    generalize d e.1 = c
    generalize d e.2 = f
    bv_decide
  · simp [shear, hi]

theorem fold_inverse (d : Chemical) (l : List Edge)
    (h : ∀ e ∈ l, e.1 ≠ e.2) (x : Chemical) :
    l.reverse.foldl (shear d) (l.foldl (shear d) x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    rw [ih (fun f hf => h f (by simp [hf]))]
    exact shear_twice d x e (h e (by simp))

theorem edges_distinct : ∀ e ∈ edges, e.1 ≠ e.2 := by
  intro e he
  simp [edges] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem coords_inv (d x : Chemical) : coordsInv d (coords d x) = x :=
  fold_inverse d edges edges_distinct x

theorem inv_coords (d x : Chemical) : coords d (coordsInv d x) = x := by
  simpa [coords, coordsInv] using fold_inverse d edges.reverse
    (fun e he => edges_distinct e (List.mem_reverse.mp he)) x

theorem coords_enum (d : Chemical) : (cellInputs.map (coords d)).Perm cellInputs := by
  have hn : (cellInputs.map (coords d)).Nodup := List.Pairwise.map _
    (fun a b h e => h (by simpa [coords_inv] using congrArg (coordsInv d) e)) cellInputs_nodup
  apply (List.perm_ext_iff_of_nodup hn cellInputs_nodup).2
  intro x
  exact ⟨fun _ => cellInputs_complete x, fun _ => List.mem_map.mpr
    ⟨coordsInv d x, cellInputs_complete _, inv_coords d x⟩⟩

def child (j : Fin 8) : Fin 16 :=
  ([14,8,10,5,3,4,0,7] : List (Fin 16)).getD j.val 0

def act (d : Chemical) (j : Fin 8) : Bool := d (pred j) || d (other j)

/-- If the two input differences are both active the sheared child
coordinate carries their parity. Otherwise the fixed coordinate is
the inactive input. Inactive gates have no fixed coordinate. -/
def wire (d : Chemical) (j : Fin 8) : Fin 16 :=
  if d (pred j) then if d (other j) then child j else other j else pred j

def want (d : Chemical) (z : Fin 8 → Bool) (j : Fin 8) : Bool :=
  if d (pred j) && !(d (other j)) then !(z j) else z j

def parent (j : Fin 8) : Fin 16 :=
  ([9,3,15,14,0,1,5,10] : List (Fin 16)).getD j.val 0

theorem child_parent (j : Fin 8) :
    (child j = pred j ∧ parent j = other j) ∨
    (child j = other j ∧ parent j = pred j) := by
  rcases j with ⟨j,hj⟩
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +revert

theorem coords_child (d x : Chemical) (j : Fin 8) :
    coords d x (child j) = (x (child j) ^^ (d (child j) && d (parent j) && x (parent j))) := by
  rcases j with ⟨j,hj⟩
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem inactive_fold (d x : Chemical) (i : Fin 16) (h : d i = false) (es : List Edge) :
    es.foldl (shear d) x i = x i := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    by_cases hi : i = e.1
    · subst i; simp [shear, h]
    · simp [shear, hi]

theorem coords_inactive (d x : Chemical) (i : Fin 16) (h : d i = false) :
    coords d x i = x i := inactive_fold d x i h edges

theorem gate_constraint (x d : Chemical) (z : Fin 8 → Bool) (j : Fin 8) :
    cellGateDerivative x d j = z j ↔
      if act d j then coords d x (wire d j) = want d z j else z j = false := by
  cases hp : d (pred j) <;> cases ho : d (other j)
  all_goals
    simp only [cellGateDerivative, cellGate, cxor, act, wire, want, hp, ho,
      Bool.false_eq_true, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and,
      Bool.not_true, Bool.not_false, ↓reduceIte]
  · generalize x (pred j) = p
    generalize x (other j) = o
    generalize z j = v
    decide +revert
  · rw [coords_inactive d x (pred j) hp]
    generalize x (pred j) = p
    generalize x (other j) = o
    generalize z j = v
    decide +revert
  · rw [coords_inactive d x (other j) ho]
    generalize x (pred j) = p
    generalize x (other j) = o
    generalize z j = v
    decide +revert
  · rw [coords_child]
    rcases child_parent j with ⟨hc,hr⟩ | ⟨hc,hr⟩ <;>
      rw [hc,hr,hp,ho] <;>
      generalize x (pred j) = p <;>
      generalize x (other j) = o <;>
      generalize z j = v <;> decide +revert

def wireUsed (d : Chemical) (i : Fin 16) : Bool :=
  (List.ofFn fun j : Fin 8 => act d j && (wire d j == i)).any id

def rowAccepts (d : Chemical) (z : Fin 8 → Bool) (i : Fin 16) (b : Bool) : Bool :=
  (List.ofFn fun j : Fin 8 => !(act d j && (wire d j == i)) || (b == want d z j)).all id

def inactiveOK (d : Chemical) (z : Fin 8 → Bool) : Bool :=
  (List.ofFn fun j : Fin 8 => act d j || !z j).all id

theorem rowAccepts_iff (d : Chemical) (z : Fin 8 → Bool) (i : Fin 16) (b : Bool) :
    rowAccepts d z i b = true ↔ ∀ j, act d j = true → wire d j = i → b = want d z j := by
  simp only [rowAccepts, List.all_eq_true, List.mem_ofFn, id_eq]
  constructor
  · intro h j ha hw
    have e := h _ ⟨j,rfl⟩
    simpa [ha, hw] using e
  · intro h v ⟨j,hj⟩
    subst v
    by_cases ha : act d j = true
    · by_cases hw : wire d j = i
      · simpa [ha, hw] using h j ha hw
      · simp [hw]
    · simp [Bool.eq_false_iff.mpr ha]

theorem inactiveOK_iff (d : Chemical) (z : Fin 8 → Bool) :
    inactiveOK d z = true ↔ ∀ j, act d j = false → z j = false := by
  simp only [inactiveOK, List.all_eq_true, List.mem_ofFn, id_eq]
  constructor
  · intro h j hj
    have k := h _ ⟨j,rfl⟩
    simpa [hj] using k
  · intro h v ⟨j,hj⟩
    subst v
    cases e : act d j
    · simp [h j e]
    · rfl

theorem cell_constraint (x d : Chemical) (z : Fin 8 → Bool) :
    cellRealizes x d z = true ↔
      inactiveOK d z = true ∧ accepts (rowAccepts d z) (coords d x) = true := by
  rw [cellRealizes_iff, inactiveOK_iff, accepts_iff]
  constructor
  · intro h
    constructor
    · intro j hj
      have e := (gate_constraint x d z j).mp (h j)
      simpa [hj] using e
    · intro i
      apply (rowAccepts_iff d z i _).mpr
      intro j ha hw
      have e := (gate_constraint x d z j).mp (h j)
      simpa [ha, hw] using e
  · intro ⟨h0,h1⟩ j
    apply (gate_constraint x d z j).mpr
    cases ha : act d j
    · simpa [ha] using h0 j ha
    · simp only [↓reduceIte]
      exact (rowAccepts_iff d z _ _).mp (h1 (wire d j)) j ha rfl

theorem cell_trace_product (d : Chemical) (z : Fin 8 → Bool) :
    cellTraceCount d z =
      if inactiveOK d z then (List.ofFn fun i : Fin 16 => bools.countP (rowAccepts d z i)).prod else 0 := by
  unfold cellTraceCount
  cases hi : inactiveOK d z
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply List.countP_eq_zero.mpr
    intro x _ h
    have h' := (cell_constraint x d z).mp h
    rw [hi] at h'
    exact Bool.false_ne_true h'.1
  · simp only [↓reduceIte]
    have e : cellInputs.countP (fun x => cellRealizes x d z) =
        (cellInputs.map (coords d)).countP (accepts (rowAccepts d z)) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro x _
      rw [cell_constraint, hi, Function.comp_apply]
      simp
    rw [e, (coords_enum d).countP_eq, cellInputs, assignment_count]


theorem wireUsed_iff (d : Chemical) (i : Fin 16) :
    wireUsed d i = true ↔ ∃ j, act d j = true ∧ wire d j = i := by
  simp only [wireUsed, List.any_eq_true, List.mem_ofFn, id_eq]
  constructor
  · intro ⟨v,⟨j,hj⟩,hv⟩
    rw [← hj, Bool.and_eq_true, beq_iff_eq] at hv
    exact ⟨j,hv⟩
  · intro ⟨j,ha,hw⟩
    refine ⟨true,⟨j,?_⟩,rfl⟩
    simp [ha, hw]

/-- For consistent constraints on a coordinate there is one choice if
    any gate fixes that bit, and two choices if it is not fixed. -/
theorem row_count (d : Chemical) (z : Fin 8 → Bool) (i : Fin 16)
    (h : ∃ v, rowAccepts d z i v = true) :
    bools.countP (rowAccepts d z i) = if wireUsed d i then 1 else 2 := by
  obtain ⟨v,hv⟩ := h
  cases hu : wireUsed d i
  · have alle (b : Bool) : rowAccepts d z i b = true := by
      apply (rowAccepts_iff d z i b).mpr
      intro j ha hw
      have hh := (wireUsed_iff d i).mpr ⟨j,ha,hw⟩
      rw [hu] at hh
      contradiction
    simp [bools, alle]
  · obtain ⟨j,ha,hw⟩ := (wireUsed_iff d i).mp hu
    have eq (b : Bool) : rowAccepts d z i b = (b == v) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq]
      constructor
      · intro hb
        exact ((rowAccepts_iff d z i b).mp hb j ha hw).trans
          (((rowAccepts_iff d z i v).mp hv j ha hw).symm)
      · intro e
        rwa [e]
    cases v <;> simp [bools, eq]

def fixedCost (d : Chemical) : Nat := (List.ofFn (wireUsed d)).countP id
def activeCost (d : Chemical) : Nat := (List.ofFn (act d)).countP id

/-- Five repeated-read pairs in PH-256. Each is tied precisely when
    their shared input difference is zero and both private inputs
    have nonzero differences. Row 15's difference is in seen coordinates. -/
def tieFlags (d : Chemical) : List Bool :=
  [!d 14 && d 9 && d 5, !d 3 && d 8 && d 0,
   !d 10 && d 15 && d 7, !d 5 && d 14 && d 0,
   !d 0 && d 3 && d 5]

def tieCost (d : Chemical) : Nat := (tieFlags d).countP id
def modelCost (d : Chemical) : Nat := activeCost d - tieCost d

/-! Only eleven chemical rows are read by the gate forest. Project
    them explicitly and establish that no omitted bit affects costs. -/
def readRows : List (Fin 16) := [0,1,3,4,5,7,8,9,10,14,15]
def readSlots : List (Option (Fin 11)) :=
  [some 0,some 1,none,some 2,some 3,some 4,none,some 5,some 6,some 7,some 8,none,none,none,some 9,some 10]

def compact (d : Chemical) : Fin 11 → Bool := fun i => d (readRows.getD i.val 0)
def expand (d : Fin 11 → Bool) : Chemical := fun i =>
  match readSlots.getD i.val none with
  | none => false
  | some j => d j

theorem expand_pred (d : Chemical) (j : Fin 8) : expand (compact d) (pred j) = d (pred j) := by
  rcases j with ⟨j,hj⟩
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem expand_other (d : Chemical) (j : Fin 8) : expand (compact d) (other j) = d (other j) := by
  rcases j with ⟨j,hj⟩
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem expand_act (d : Chemical) : act (expand (compact d)) = act d := by
  funext j
  simp only [act, expand_pred, expand_other]

theorem expand_wire (d : Chemical) : wire (expand (compact d)) = wire d := by
  funext j
  simp only [wire, expand_pred, expand_other]

theorem expand_ties (d : Chemical) : tieFlags (expand (compact d)) = tieFlags d := by rfl

theorem cost_expand (d : Chemical) : fixedCost (expand (compact d)) = fixedCost d ∧
    modelCost (expand (compact d)) = modelCost d := by
  have e : wireUsed (expand (compact d)) = wireUsed d := by
    funext i
    unfold wireUsed
    rw [expand_act, expand_wire]
  simp only [fixedCost, modelCost, activeCost, tieCost, e, expand_act, expand_ties, and_self]

/-- Exhaust the eleven relevant difference flags, not the 1024-bit
    state space. The number of distinct fixed coordinate bits equals
    precisely the active-gate count less tied pairs. -/
theorem fixed_cost_exact (d : Chemical) : fixedCost d = modelCost d := by
  have h : (assignments bools 11).all
      (fun x => fixedCost (expand x) == modelCost (expand x)) = true := by native_decide
  have e := beq_iff_eq.mp (List.all_eq_true.mp h (compact d)
    (assignments_complete bools bools_complete 11 (compact d)))
  rwa [(cost_expand d).1, (cost_expand d).2] at e

theorem fixedCost_le (d : Chemical) : fixedCost d ≤ 16 := by
  unfold fixedCost
  exact Nat.le_trans List.countP_le_length (by simp)

theorem cell_trace_cost (d : Chemical) (z : Fin 8 → Bool) (x : Chemical)
    (h : cellRealizes x d z = true) :
    cellTraceCount d z = 2^(16 - modelCost d) := by
  obtain ⟨h0,h1⟩ := (cell_constraint x d z).mp h
  have row (i : Fin 16) : bools.countP (rowAccepts d z i) =
      if wireUsed d i then 1 else 2 :=
    row_count d z i ⟨coords d x i, (accepts_iff _ _).mp h1 i⟩
  rw [cell_trace_product, h0]
  simp only [↓reduceIte]
  have e : (List.ofFn fun i : Fin 16 => bools.countP (rowAccepts d z i)) =
      (List.ofFn (wireUsed d)).map (fun b : Bool => if b then 1 else 2) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact row i
  rw [e, fixed_product, List.length_ofFn, ← fixedCost, fixed_cost_exact]

theorem cell_trace_zero (d : Chemical) (z : Fin 8 → Bool)
    (h : ¬ ∃ x, cellRealizes x d z = true) : cellTraceCount d z = 0 := by
  apply List.countP_eq_zero.mpr
  intro x _ hx
  exact h ⟨x,hx⟩

def huntCost (d : S) (z : GateTrace) : Nat :=
  (List.ofFn fun i : Fin 64 => modelCost (cellView (aligned (seenDiff d z)) i)).sum

theorem modelCost_le (d : Chemical) : modelCost d ≤ 16 := by
  rw [← fixed_cost_exact]
  exact fixedCost_le d

theorem pow_product (l : List Nat) (m : Nat) (h : ∀ n ∈ l, n ≤ m) :
    (l.map fun n => 2^(m-n)).prod = 2^(m*l.length-l.sum) := by
  have sum_le (l : List Nat) (h : ∀ n ∈ l, n ≤ m) : l.sum ≤ m*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have h0 := h a (by simp)
      have ht := ih (fun n hn => h n (by simp [hn]))
      simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  induction l with
  | nil => simp
  | cons a l ih =>
    have h0 := h a (by simp)
    have ht : ∀ n ∈ l, n ≤ m := fun n hn => h n (by simp [hn])
    have hs := sum_le l ht
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ih ht]
    rw [← Nat.pow_add]
    congr 1
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- For every realized exact gate trace, the actual 1024-bit uniform
    input population is 2^(1024 - active gates + tied pairs).
    We count the intermediate gate outputs, so this is not a differential
    hull bound for the final Hunt output, especially with two writes to
    row 12. -/
theorem realized_hunt_cost (d : S) (z : GateTrace) (x : S) (h : realizes x d z) :
    huntTraceCount d z = 2^(1024 - huntCost d z) := by
  rw [hunt_trace_exact]
  have hc (i : Fin 64) := (inSeen_iff_cells (seen x) d z).mp
    ((realizes_iff_seen x d z).mp h) (indexCell i)
  have ee : (List.ofFn fun i : Fin 64 =>
      cellTraceCount (cellView (aligned (seenDiff d z)) i) (alignedTrace z (indexCell i))) =
      (List.ofFn fun i : Fin 64 => modelCost (cellView (aligned (seenDiff d z)) i)).map
        (fun n => 2^(16-n)) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact cell_trace_cost _ _ _ (hc i)
  rw [ee, pow_product _ 16 (by
    intro n hn
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hn
    rw [← hi]
    exact modelCost_le _), List.length_ofFn]
  rfl


/-! A realized gate trace determines its actual Hunt-layer endpoint,
even though the endpoint alone may not determine the trace. -/

def applyGateDifference (d : S) (g : G) (z : Row 8) : S :=
  PheroHash.General.setRow d g.prey (PheroHash.General.xr (atRow d g.prey) z)

theorem one_gate_diff (x y : S) (g : G) :
    sxor (PheroHash.General.huntStep x g) (PheroHash.General.huntStep y g) =
      applyGateDifference (sxor x y) g (fun p => gateValue x g p ^^ gateValue y g p) := by
  funext j p
  by_cases hj : j = Fin.ofNat 16 g.prey
  · subst j
    simp only [sxor, PheroHash.General.huntStep, PheroHash.General.setRow,
      applyGateDifference, atRow, PheroHash.General.row, ↓reduceIte,
      PheroHash.General.xr, PheroHash.General.an, PheroHash.General.nt,
      PheroHash.General.shift, gateValue]
    generalize x (Fin.ofNat 16 g.prey) p = a
    generalize y (Fin.ofNat 16 g.prey) p = b
    generalize x (Fin.ofNat 16 g.pred) (cadd p g.pm) = c
    generalize y (Fin.ofNat 16 g.pred) (cadd p g.pm) = d
    generalize x (Fin.ofNat 16 g.other) (cadd p g.om) = e
    generalize y (Fin.ofNat 16 g.other) (cadd p g.om) = f
    bv_decide
  · simp [sxor, PheroHash.General.huntStep, PheroHash.General.setRow, applyGateDifference, hj]

theorem stage_succ (x : S) (j : Nat) (hj : j < 8) :
    stage x (j+1) = PheroHash.General.huntStep (stage x j) (gate ⟨j,hj⟩) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def traceStage (d : S) (z : GateTrace) : Nat → S
  | 0 => d
  | j+1 => applyGateDifference (traceStage d z j) (gate (Fin.ofNat 8 j)) (z (Fin.ofNat 8 j))

theorem trace_stage_actual (x d : S) (z : GateTrace) (h : realizes x d z)
    (j : Nat) (hj : j ≤ 8) :
    sxor (stage (sxor x d) j) (stage x j) = traceStage d z j := by
  induction j with
  | zero =>
    change sxor (sxor x d) x = d
    funext i p
    unfold sxor
    generalize x i p = a
    generalize d i p = b
    bv_decide
  | succ j ih =>
    have h8 : j < 8 := by omega
    rw [stage_succ _ _ h8, stage_succ _ _ h8, one_gate_diff, ih (by omega)]
    have e : Fin.ofNat 8 j = ⟨j,h8⟩ := by
      apply Fin.ext
      simp [Fin.ofNat, Nat.mod_eq_of_lt h8]
    have hh : (fun p => gateValue (stage (sxor x d) j) (gate ⟨j,h8⟩) p ^^
        gateValue (stage x j) (gate ⟨j,h8⟩) p) = z ⟨j,h8⟩ := by
      funext p
      exact h ⟨j,h8⟩ p
    rw [hh, traceStage, e]

theorem realized_hunt_endpoint (x d : S) (z : GateTrace) (h : realizes x d z) :
    sxor (PheroHash.General.hunt PheroHash.General.PH256.design (sxor x d))
      (PheroHash.General.hunt PheroHash.General.PH256.design x) = traceStage d z 8 :=
  trace_stage_actual x d z h 8 (by decide)


theorem modelCost_le_gates (d : Chemical) : modelCost d ≤ 8 := by
  unfold modelCost activeCost
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans List.countP_le_length (by simp))

theorem sum_le_mul (l : List Nat) (m : Nat) (h : ∀ n ∈ l, n ≤ m) :
    l.sum ≤ m*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h0 := h a (by simp)
    have ht := ih (fun n hn => h n (by simp [hn]))
    simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem huntCost_le_gates (d : S) (z : GateTrace) : huntCost d z ≤ 512 := by
  unfold huntCost
  have h := sum_le_mul
    (List.ofFn fun i : Fin 64 => modelCost (cellView (aligned (seenDiff d z)) i)) 8 (by
      intro n hn
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hn
      rw [← hi]
      exact modelCost_le_gates _)
  simpa only [List.length_ofFn] using h

/-- The exact gate-trace probability is 2^(-huntCost) for
    uniform input to Hunt alone, expressed without fractions. -/
theorem realized_hunt_probability (d : S) (z : GateTrace) (x : S) (h : realizes x d z) :
    huntTraceCount d z * 2^huntCost d z = 2^1024 := by
  rw [realized_hunt_cost d z x h, ← Nat.pow_add]
  rw [Nat.sub_add_cancel (Nat.le_trans (huntCost_le_gates d z) (by decide : 512 ≤ 1024))]

theorem impossible_hunt_zero (d : S) (z : GateTrace) (h : ¬ ∃ x, realizes x d z) :
    huntTraceCount d z = 0 := by
  classical
  unfold huntTraceCount
  apply List.countP_eq_zero.mpr
  intro x _ hx
  exact h ⟨x, decide_eq_true_eq.mp hx⟩


/-- Each actual trace respects exactly the five tied-pair sign
relations used in the differential model. These are necessary
conditions on realizable gate traces, not encoder equivalence. -/
theorem realized_tie_signs (x d : Chemical) (z : Fin 8 → Bool)
    (h : cellRealizes x d z = true) :
    (d 14 = false → d 9 = true → d 5 = true → z 0 ≠ z 3) ∧
    (d 3 = false → d 8 = true → d 0 = true → z 1 = z 4) ∧
    (d 10 = false → d 15 = true → d 7 = true → z 2 ≠ z 7) ∧
    (d 5 = false → d 14 = true → d 0 = true → z 3 = z 6) ∧
    (d 0 = false → d 3 = true → d 5 = true → z 4 ≠ z 6) := by
  have hh := (cellRealizes_iff x d z).mp h
  have step (j : Fin 8) := (gate_constraint x d z j).mp (hh j)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hd ha hb
    have a := step 0
    have b := step 3
    change (if d 14 || d 9 then coords d x (if d 14 then if d 9 then 14 else 9 else 14) =
      (if d 14 && !d 9 then !z 0 else z 0) else z 0 = false) at a
    change (if d 5 || d 14 then coords d x (if d 5 then if d 14 then 5 else 14 else 5) =
      (if d 5 && !d 14 then !z 3 else z 3) else z 3 = false) at b
    simp [hd,ha,hb] at a b
    generalize z 0 = q at *
    generalize z 3 = r at *
    cases q <;> cases r <;> simp_all
  · intro hd ha hb
    have a := step 1
    have b := step 4
    change (if d 8 || d 3 then coords d x (if d 8 then if d 3 then 8 else 3 else 8) =
      (if d 8 && !d 3 then !z 1 else z 1) else z 1 = false) at a
    change (if d 0 || d 3 then coords d x (if d 0 then if d 3 then 3 else 3 else 0) =
      (if d 0 && !d 3 then !z 4 else z 4) else z 4 = false) at b
    simp [hd,ha,hb] at a b
    have e := a.symm.trans b
    generalize z 1 = q at *
    generalize z 4 = r at *
    cases q <;> cases r <;> simp_all
  · intro hd ha hb
    have a := step 2
    have b := step 7
    change (if d 10 || d 15 then coords d x (if d 10 then if d 15 then 10 else 15 else 10) =
      (if d 10 && !d 15 then !z 2 else z 2) else z 2 = false) at a
    change (if d 7 || d 10 then coords d x (if d 7 then if d 10 then 7 else 10 else 7) =
      (if d 7 && !d 10 then !z 7 else z 7) else z 7 = false) at b
    simp [hd,ha,hb] at a b
    generalize z 2 = q at *
    generalize z 7 = r at *
    cases q <;> cases r <;> simp_all
  · intro hd ha hb
    have a := step 3
    have b := step 6
    change (if d 5 || d 14 then coords d x (if d 5 then if d 14 then 5 else 14 else 5) =
      (if d 5 && !d 14 then !z 3 else z 3) else z 3 = false) at a
    change (if d 5 || d 0 then coords d x (if d 5 then if d 0 then 0 else 0 else 5) =
      (if d 5 && !d 0 then !z 6 else z 6) else z 6 = false) at b
    simp [hd,ha,hb] at a b
    exact a.symm.trans b
  · intro hd ha hb
    have a := step 4
    have b := step 6
    change (if d 0 || d 3 then coords d x (if d 0 then if d 3 then 3 else 3 else 0) =
      (if d 0 && !d 3 then !z 4 else z 4) else z 4 = false) at a
    change (if d 5 || d 0 then coords d x (if d 5 then if d 0 then 0 else 0 else 5) =
      (if d 5 && !d 0 then !z 6 else z 6) else z 6 = false) at b
    simp [hd,ha,hb] at a b
    generalize z 4 = q at *
    generalize z 6 = r at *
    cases q <;> cases r <;> simp_all

end PheroHash.Security.PH256Hunt
