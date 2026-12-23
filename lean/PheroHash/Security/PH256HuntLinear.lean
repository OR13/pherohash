import PheroHash.Security.PH256Hunt
import PheroHash.Security.PH256Linear

/-!
# Exact PH-256 whole-Hunt signed correlations

The actual eight ordered Hunt operations factor into 64 independent
sixteen-chemical signed sums after the seen and aligned coordinate
changes. This is a whole-layer endpoint coefficient, not a product of
eight gate correlations, and not a multi-round hull bound.
-/
namespace PheroHash.Security.PH256HuntLinear

open PheroHash.General
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Hunt
open PheroHash.Security.PH256Linear
open PheroHash.Security.LocalCounts
open PheroHash.Security.LinearComposition
open PheroHash.Security.LinearLocal (xorList sign_xor sign_xorList map_prod_ofFn
  prod_ofFn_mul xor_ofFn_pair assignment_sum product)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

theorem xor_ofFn_swap (n m : Nat) (f : Fin n → Fin m → Bool) :
    xorList (List.ofFn fun i => xorList (List.ofFn fun j => f i j)) =
      xorList (List.ofFn fun j => xorList (List.ofFn fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero]
    change false = xorList (List.ofFn fun (_ : Fin m) => false)
    exact (xorList_false m).symm
  | succ n ih =>
    have e : xorList (List.ofFn fun i : Fin (n+1) =>
        xorList (List.ofFn fun j => f i j)) =
      (xorList (List.ofFn fun j => f 0 j) ^^
        xorList (List.ofFn fun i : Fin n => xorList (List.ofFn fun j => f i.succ j))) := by
      rw [List.ofFn_succ]; rfl
    rw [e, ih, xor_ofFn_pair]
    apply congrArg xorList
    apply congrArg List.ofFn
    funext j
    rw [List.ofFn_succ]
    rfl

def rowDot (x a : Row 8) : Bool :=
  xorList (List.ofFn fun i : Fin 64 => x (indexCell i) && a (indexCell i))

theorem dotState_rows (x a : S) : dotState x a =
    xorList (List.ofFn fun j : Fin 16 => rowDot (x j) (a j)) := by
  unfold dotState dotCell rowDot cellView PheroHash.General.cellOf
  exact xor_ofFn_swap 64 16 _

theorem rowDot_xor (x a b : Row 8) :
    rowDot (xr x a) b = (rowDot x b ^^ rowDot a b) := by
  unfold rowDot
  rw [xor_ofFn_pair]
  apply congrArg xorList
  apply congrArg List.ofFn
  funext i
  simp only [xr]
  bv_decide

theorem rowDot_xor_right (x a b : Row 8) :
    rowDot x (xr a b) = (rowDot x a ^^ rowDot x b) := by
  unfold rowDot
  rw [xor_ofFn_pair]
  apply congrArg xorList
  apply congrArg List.ofFn
  funext i
  simp only [xr]
  bv_decide

theorem dotState_xor (x a b : S) :
    dotState x (sxor a b) = (dotState x a ^^ dotState x b) := by
  rw [dotState_rows, dotState_rows, dotState_rows, xor_ofFn_pair]
  apply congrArg xorList
  apply congrArg List.ofFn
  funext i
  exact rowDot_xor_right _ _ _

theorem xorList_single (n : Nat) (i : Fin n) (b : Fin n → Bool) :
    xorList (List.ofFn fun j => if j = i then b j else false) = b i := by
  have e : (List.ofFn fun j => if j = i then b j else false) =
      (List.ofFn fun j => (j == i) && b j) := by
    apply congrArg List.ofFn
    funext j
    by_cases h : j = i
    · subst j; simp
    · rw [ite_eq_right h, beq_false_of_ne h, Bool.false_and]
  rw [e, xorList_one]

/-- Each ordered gate changes the mask phase by its actual output
bit multiplied by the mask at its prey row. -/
theorem gate_dot (s b : S) (g : G) :
    dotState (PheroHash.General.huntStep s g) b =
      (dotState s b ^^ rowDot (gateValue s g) (atRow b g.prey)) := by
  rw [dotState_rows, dotState_rows]
  let k := Fin.ofNat 16 g.prey
  let extra : Fin 16 → Bool := fun j =>
    if j = k then rowDot (gateValue s g) (b j) else false
  have e : xorList (List.ofFn extra) = rowDot (gateValue s g) (atRow b g.prey) := by
    unfold extra at *
    exact xorList_single _ _ _
  rw [← e, xor_ofFn_pair]
  apply congrArg xorList
  apply congrArg List.ofFn
  funext j
  by_cases h : j = k
  · have hj : PheroHash.General.huntStep s g j = xr (s j) (gateValue s g) := by
      funext p
      simp only [PheroHash.General.huntStep, PheroHash.General.setRow, k] at *
      rw [ite_eq_left h]
      change (s (Fin.ofNat 16 g.prey) p ^^ gateValue s g p) =
        (s j p ^^ gateValue s g p)
      rw [h]
    rw [hj]
    simp only [extra, h, ↓reduceIte]
    exact rowDot_xor (s k) (gateValue s g) (b k)
  · have hj : PheroHash.General.huntStep s g j = s j := by
      simp only [PheroHash.General.huntStep, PheroHash.General.setRow, k] at *
      rw [ite_eq_right h]
    rw [hj]
    simp only [extra, h, ↓reduceIte, Bool.xor_false]

def gateMask (a b : S) (j : Fin 8) : Row 8 :=
  if j = 1 then atRow a 15 else atRow b (gate j).prey

def seenPhase (a b y : S) : Bool :=
  dotState y (sxor a b) ^^ xorList (List.ofFn fun j : Fin 8 =>
    rowDot (gateValue y (gate j)) (gateMask a b j))

/-- For a fixed mask b, telescope the actual ordered Hunt steps. Each
gate's evaluated row is exactly the row computed in seen coordinates. -/
theorem stage_dot (s b : S) (j : Nat) (hj : j ≤ 8) :
    dotState (stage s j) b = (dotState s b ^^
      xorList (List.ofFn fun i : Fin j =>
        rowDot (gateValue (seen s) (gate ⟨i.val, by omega⟩))
          (atRow b (gate ⟨i.val, by omega⟩).prey))) := by
  induction j with
  | zero => simp [stage, xorList]
  | succ j ih =>
    have jlt : j < 8 := by omega
    rw [stage_succ _ _ jlt, gate_dot, ih (by omega)]
    have eg : gateValue (stage s j) (gate ⟨j,jlt⟩) = gateValue (seen s) (gate ⟨j,jlt⟩) := by
      funext p
      exact gate_seen s ⟨j,jlt⟩ p
    rw [eg]
    -- Append the last gate to the previous parity sum.
    rw [List.ofFn_succ_last]
    simp only [xorList, List.foldr_append, List.foldr_cons, List.foldr_nil]
    -- Foldr XOR with a final seed factors out that seed.
    have fold_seed (l : List Bool) (x : Bool) :
        l.foldr (· ^^ ·) x = (l.foldr (· ^^ ·) false ^^ x) := by
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.foldr_cons, ih]; ac_rfl
    simp only [Fin.val_castSucc, Fin.val_last, Bool.xor_false]
    rw [fold_seed (List.ofFn fun i : Fin j =>
      rowDot (gateValue (seen s) (gate ⟨i.val, by omega⟩))
        (atRow b (gate ⟨i.val, by omega⟩).prey))
      (rowDot (gateValue (seen s) (gate ⟨j,jlt⟩)) (atRow b (gate ⟨j,jlt⟩).prey))]
    ac_rfl

theorem dot_seen (s a : S) :
    dotState s a = (dotState (seen s) a ^^ rowDot (gateValue (seen s) (gate 1)) (atRow a 15)) := by
  have e := gate_dot (seen s) a (gate 1)
  change dotState (seen (seen s)) a = _ at e
  rw [seen_twice] at e
  exact e

theorem hunt_seen_phase (a b s : S) :
    (dotState s a ^^ dotState (PheroHash.General.hunt PheroHash.General.PH256.design s) b) =
      seenPhase a b (seen s) := by
  change (dotState s a ^^ dotState (stage s 8) b) = _
  have hs : dotState (stage s 8) b = (dotState s b ^^
    xorList (List.ofFn fun j : Fin 8 =>
      rowDot (gateValue (seen s) (gate j)) (atRow b (gate j).prey))) := stage_dot s b 8 (by decide)
  rw [hs, dot_seen s a, dot_seen s b]
  unfold seenPhase
  rw [dotState_xor]
  simp only [gateMask, xorList, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Bool.xor_false]
  have n1 : Fin.succ (0 : Fin 7) = (1 : Fin 8) := by decide
  have e1 : (gate 1).prey = 15 := rfl
  have h0 : ((0 : Fin 8) : Fin 8) ≠ 1 := by decide
  have h2 : ((0 : Fin 6).succ.succ : Fin 8) ≠ 1 := by decide
  have h3 : ((0 : Fin 5).succ.succ.succ : Fin 8) ≠ 1 := by decide
  have h4 : ((0 : Fin 4).succ.succ.succ.succ : Fin 8) ≠ 1 := by decide
  have h5 : ((0 : Fin 3).succ.succ.succ.succ.succ : Fin 8) ≠ 1 := by decide
  have h6 : ((0 : Fin 2).succ.succ.succ.succ.succ.succ : Fin 8) ≠ 1 := by decide
  have h7 : ((0 : Fin 1).succ.succ.succ.succ.succ.succ.succ : Fin 8) ≠ 1 := by decide
  simp only [n1, e1, h0, h2, h3, h4, h5, h6, h7, ↓reduceIte]
  -- The Gate 1 term for b appears twice and cancels.
  bv_decide

/-! ## Translating coordinates preserves the mask pairing. -/

def allCells : List (Cell 8) := (List.finRange 64).map indexCell

theorem allCells_complete (p : Cell 8) : p ∈ allCells :=
  List.mem_map.mpr ⟨cellIndex p, List.mem_finRange _, index_cell p⟩

theorem allCells_nodup : allCells.Nodup := by
  unfold allCells
  apply List.Pairwise.map _ _ (List.nodup_finRange _)
  intro a b h e
  apply h
  have h' := congrArg cellIndex e
  simpa only [cell_index] using h'

theorem cellTranslate_perm (g : Cell 8) :
    (allCells.map (fun p => cadd p g)).Perm allCells := by
  have hn : (allCells.map (fun p => cadd p g)).Nodup := by
    apply List.Pairwise.map _ _ allCells_nodup
    intro a b h e
    apply h
    have h' := congrArg (fun p => cadd p (negCell g)) e
    simpa only [cadd_neg] using h'
  apply (List.perm_ext_iff_of_nodup hn allCells_nodup).mpr
  intro p
  exact ⟨fun _ => allCells_complete _, fun _ => List.mem_map.mpr
    ⟨cadd p (negCell g), allCells_complete _, cadd_neg' p g⟩⟩

theorem xorList_perm {l l' : List Bool} (h : l.Perm l') : xorList l = xorList l' := by
  induction h with
  | nil => rfl
  | cons x h ih => unfold xorList at *; simp only [List.foldr_cons, ih]
  | swap x y l => unfold xorList; simp only [List.foldr_cons]; ac_rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem rowDot_list (x a : Row 8) : rowDot x a = xorList (allCells.map fun p => x p && a p) := by
  simp only [rowDot, allCells, List.finRange, List.map_ofFn, Function.comp_def]

theorem rowDot_translate (x a : Row 8) (g : Cell 8) :
    rowDot (fun p => x (cadd p g)) (fun p => a (cadd p g)) = rowDot x a := by
  rw [rowDot_list, rowDot_list]
  have e := xorList_perm ((cellTranslate_perm g).map (fun p => x p && a p))
  simpa only [List.map_map, Function.comp_def] using e

theorem dot_aligned (x a : S) : dotState (aligned x) (aligned a) = dotState x a := by
  rw [dotState_rows, dotState_rows]
  apply congrArg xorList
  apply congrArg List.ofFn
  funext i
  exact rowDot_translate (x i) (a i) (alignment i)

def alignedFlag (a b : S) (j : Fin 8) (p : Cell 8) : Bool :=
  gateMask a b j (cadd p (origin j))

theorem gateDot_aligned (a b y : S) (j : Fin 8) :
    rowDot (gateValue y (gate j)) (gateMask a b j) =
      rowDot (fun p => cellGate (PheroHash.General.cellOf (aligned y) p) j)
        (alignedFlag a b j) := by
  rw [← rowDot_translate (gateValue y (gate j)) (gateMask a b j) (origin j)]
  congr 1
  funext p
  exact gate_align y j p

def huntCellPhase (m x : Chemical) (flags : Fin 8 → Bool) : Bool :=
  dotCell x m ^^ xorList (List.ofFn fun j => cellGate x j && flags j)

theorem seen_cell_phase (a b y : S) :
    seenPhase a b y = xorList (List.ofFn fun i : Fin 64 =>
      huntCellPhase (cellView (aligned (sxor a b)) i)
        (cellView (aligned y) i) (fun j => alignedFlag a b j (indexCell i))) := by
  unfold seenPhase
  rw [← dot_aligned y (sxor a b)]
  have e : (List.ofFn fun j : Fin 8 => rowDot (gateValue y (gate j)) (gateMask a b j)) =
      (List.ofFn fun j : Fin 8 =>
        rowDot (fun p => cellGate (PheroHash.General.cellOf (aligned y) p) j) (alignedFlag a b j)) := by
    apply congrArg List.ofFn
    funext j
    exact gateDot_aligned a b y j
  rw [e]
  unfold rowDot dotState
  rw [xor_ofFn_swap 8 64, xor_ofFn_pair]
  rfl

noncomputable def huntWalsh (a b : S) : Int :=
  walsh stateInputs stateSign (PheroHash.General.hunt PheroHash.General.PH256.design) a b

def huntCellWalsh (m : Chemical) (flags : Fin 8 → Bool) : Int :=
  sumOver cellInputs (fun x => boolSign (huntCellPhase m x flags))

/-- Exact whole-Hunt coefficient, including the double write to row 12
and the read of row 15 after its earlier write. All shared input bits
remain together in the cell sums; independent cell assignments factor. -/
theorem hunt_exact (a b : S) :
    huntWalsh a b =
      (List.ofFn fun i : Fin 64 =>
        huntCellWalsh (cellView (aligned (sxor a b)) i)
          (fun j => alignedFlag a b j (indexCell i))).prod := by
  unfold huntWalsh walsh stateSign
  have e : sumOver stateInputs
      (fun x => boolSign (dotState x a) *
        boolSign (dotState (PheroHash.General.hunt PheroHash.General.PH256.design x) b)) =
      sumOver (stateInputs.map seen) (fun y => boolSign (seenPhase a b y)) := by
    rw [sum_map]
    apply sum_congr
    intro x _
    rw [← sign_xor, hunt_seen_phase]
  rw [e, sum_perm seen_enumeration]
  have e' : sumOver stateInputs (fun y => boolSign (seenPhase a b y)) =
      sumOver (stateInputs.map aligned) (fun y =>
        boolSign (xorList (List.ofFn fun i : Fin 64 =>
          huntCellPhase (cellView (aligned (sxor a b)) i) (cellView y i)
            (fun j => alignedFlag a b j (indexCell i))))) := by
    rw [sum_map]
    apply sum_congr
    intro x _
    rw [seen_cell_phase]
  rw [e', sum_perm aligned_enumeration]
  unfold stateInputs
  rw [sum_map]
  simp only [huntCellWalsh]
  rw [← assignment_sum cellInputs 64]
  apply sum_congr
  intro f _
  rw [sign_xorList, map_prod_ofFn, cell_state]
  rfl

/-! ## Project to the eleven chemical rows actually read by Hunt. -/

abbrev ReadBits := Fin 11 → Bool
abbrev FreeBits := Fin 5 → Bool

def freeRows : List (Fin 16) := [2,6,11,12,13]
def freePart (x : Chemical) : FreeBits := fun i => x (freeRows.getD i.val 0)
def freeSlots : List (Fin 5) := [0,0,0,0,0,0,1,0,0,0,0,2,3,4,0,0]

def merge (r : ReadBits) (f : FreeBits) : Chemical := fun i =>
  match readSlots.getD i.val none with
  | some j => r j
  | none => f (freeSlots.getD i.val 0)

theorem compact_merge (r : ReadBits) (f : FreeBits) : compact (merge r f) = r := by
  funext i
  rcases i with ⟨i,hi⟩
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem free_merge (r : ReadBits) (f : FreeBits) : freePart (merge r f) = f := by
  funext i
  rcases i with ⟨i,hi⟩
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem merge_parts (x : Chemical) : merge (compact x) (freePart x) = x := by
  funext i
  rcases i with ⟨i,hi⟩
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem merge_inj {r r' : ReadBits} {f f' : FreeBits}
    (h : merge r f = merge r' f') : r = r' ∧ f = f' := by
  constructor
  · simpa only [compact_merge] using congrArg compact h
  · simpa only [free_merge] using congrArg freePart h

theorem merge_gate (r : ReadBits) (f : FreeBits) (j : Fin 8) :
    cellGate (merge r f) j = cellGate (expand r) j := by
  rcases j with ⟨j,hj⟩
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem merge_dot (r : ReadBits) (f : FreeBits) (m : Chemical) :
    dotCell (merge r f) m = (dotFn 11 r (compact m) ^^ dotFn 5 f (freePart m)) := by
  change ((r 0 && m 0) ^^ ((r 1 && m 1) ^^ ((f 0 && m 2) ^^ ((r 2 && m 3) ^^ ((r 3 && m 4) ^^ ((r 4 && m 5) ^^ ((f 1 && m 6) ^^ ((r 5 && m 7) ^^ ((r 6 && m 8) ^^ ((r 7 && m 9) ^^ ((r 8 && m 10) ^^ ((f 2 && m 11) ^^ ((f 3 && m 12) ^^ ((f 4 && m 13) ^^ ((r 9 && m 14) ^^ ((r 10 && m 15) ^^ false)))))))))))))))) = (((r 0 && m 0) ^^ ((r 1 && m 1) ^^ ((r 2 && m 3) ^^ ((r 3 && m 4) ^^ ((r 4 && m 5) ^^ ((r 5 && m 7) ^^ ((r 6 && m 8) ^^ ((r 7 && m 9) ^^ ((r 8 && m 10) ^^ ((r 9 && m 14) ^^ ((r 10 && m 15) ^^ false))))))))))) ^^ ((f 0 && m 2) ^^ ((f 1 && m 6) ^^ ((f 2 && m 11) ^^ ((f 3 && m 12) ^^ ((f 4 && m 13) ^^ false))))))
  simp only [Bool.xor_false]
  ac_rfl

def projectedPhase (m x : ReadBits) (flags : Fin 8 → Bool) : Bool :=
  dotFn 11 x m ^^ xorList (List.ofFn fun j => cellGate (expand x) j && flags j)

def projectedWalsh (m : ReadBits) (flags : Fin 8 → Bool) : Int :=
  sumOver (assignments bools 11) fun x => boolSign (projectedPhase m x flags)

def freeWalsh (m : FreeBits) : Int :=
  sumOver (assignments bools 5) fun x => boolSign (dotFn 5 x m)

def mergedEnum : List Chemical :=
  (assignments bools 11).flatMap fun r => (assignments bools 5).map (merge r)

theorem merged_nodup : mergedEnum.Nodup := by
  unfold mergedEnum
  have h (xs : List ReadBits) (hx : xs.Nodup) :
      (xs.flatMap fun r => (assignments bools 5).map (merge r)).Nodup := by
    induction xs with
    | nil => simp
    | cons r rs ih =>
      obtain ⟨hr,hrs⟩ := List.nodup_cons.mp hx
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨List.Pairwise.map _ (fun f f' h e => h (merge_inj e).2)
        (assignments_nodup bools bools_nodup 5), ih hrs, ?_⟩
      intro x hx y hy e
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨r',hr',hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨f',_,rfl⟩ := List.mem_map.mp hy
      exact hr ((merge_inj e).1 ▸ hr')
  exact h _ (assignments_nodup bools bools_nodup 11)

theorem merged_complete (x : Chemical) : x ∈ mergedEnum := by
  apply List.mem_flatMap.mpr
  exact ⟨compact x, assignments_complete bools bools_complete _ _, List.mem_map.mpr
    ⟨freePart x, assignments_complete bools bools_complete _ _, merge_parts x⟩⟩

theorem merged_perm : mergedEnum.Perm cellInputs :=
  (List.perm_ext_iff_of_nodup merged_nodup cellInputs_nodup).mpr
    (fun _ => ⟨fun _ => cellInputs_complete _, fun _ => merged_complete _⟩)

theorem sum_flatMap_product (xs : List α) (ys : List β) (f : α → Int) (g : β → Int) (mk : α → β → γ)
    (h : γ → Int) (e : ∀ a b, h (mk a b) = f a * g b) :
    sumOver (xs.flatMap fun a => ys.map (mk a)) h =
      sumOver xs f * sumOver ys g := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, sum_append, sum_map, ih, sum_cons, Int.add_mul]
    congr 1
    simp only [e, sum_mul_left]

theorem huntCellWalsh_projected (m : Chemical) (flags : Fin 8 → Bool) :
    huntCellWalsh m flags = projectedWalsh (compact m) flags * freeWalsh (freePart m) := by
  unfold huntCellWalsh projectedWalsh freeWalsh
  rw [← sum_perm merged_perm]
  unfold mergedEnum
  apply sum_flatMap_product
  intro r f
  unfold huntCellPhase projectedPhase
  rw [merge_dot]
  simp only [merge_gate]
  rw [← sign_xor]
  congr 1
  ac_rfl

/-- Greedy matching count on the selected edges of a path. Choosing
the first selected edge skips its adjacent edge. The three fixed paths
are disjoint. The count is checked against the actual spectrum below. -/
def pathCost : List Bool → Nat
  | [] => 0
  | [b] => if b then 1 else 0
  | true :: _ :: xs => 1 + pathCost xs
  | false :: b :: xs => pathCost (b::xs)

def forestCost (flags : Fin 8 → Bool) : Nat :=
  pathCost [flags 0, flags 3, flags 6, flags 4, flags 1] +
    pathCost [flags 2, flags 7] + pathCost [flags 5]

def forestTruth (flags : Fin 8 → Bool) (x : ReadBits) : Int :=
  boolSign (xorList (List.ofFn fun j => cellGate (expand x) j && flags j))

theorem projectedWalsh_eq (m : ReadBits) (flags : Fin 8 → Bool) :
    projectedWalsh m flags = walshFn 11 (forestTruth flags) m := by
  unfold projectedWalsh walshFn projectedPhase forestTruth
  apply sum_congr
  intro x _
  rw [sign_xor]

def predSlot (j : Fin 8) : Fin 11 := ([9,6,8,4,0,3,4,5] : List (Fin 11)).getD j.val 0
def otherSlot (j : Fin 8) : Fin 11 := ([7,2,10,9,2,1,0,8] : List (Fin 11)).getD j.val 0

theorem projectedGate (x : ReadBits) (j : Fin 8) :
    cellGate (expand x) j = (x (predSlot j) && !x (otherSlot j)) := by
  rcases j with ⟨j,hj⟩
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def packedGate (x : BitVec 11) (j : Fin 8) : Bool :=
  x.getLsbD (predSlot j).val && !x.getLsbD (otherSlot j).val

def packedGateVector (x : BitVec 11) : BitVec 8 :=
  BitVec.ofBool (packedGate x 7) ++ BitVec.ofBool (packedGate x 6) ++
  BitVec.ofBool (packedGate x 5) ++ BitVec.ofBool (packedGate x 4) ++
  BitVec.ofBool (packedGate x 3) ++ BitVec.ofBool (packedGate x 2) ++
  BitVec.ofBool (packedGate x 1) ++ BitVec.ofBool (packedGate x 0)

theorem packedGateVector_get (x : BitVec 11) (j : Fin 8) :
    (packedGateVector x).getLsbD j.val = packedGate x j := by
  rcases j with ⟨j,hj⟩
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [packedGateVector, BitVec.getLsbD_append, BitVec.getLsbD_ofBool] <;> simp

theorem packedGateVector_eq (x : ReadBits) (j : Fin 8) :
    (packedGateVector (buildBits 11 x)).getLsbD j.val = cellGate (expand x) j := by
  rw [packedGateVector_get, projectedGate]
  simp only [packedGate, buildBits_get]

def forestTruthPacked (flags : BitVec 8) (w : BitVec 11) : Int :=
  boolSign (PheroHash.Security.LinearLocal.dot8 (packedGateVector w) flags)

theorem forestTruthPacked_eq (flags : Fin 8 → Bool) (x : ReadBits) :
    forestTruthPacked (buildBits 8 flags) (buildBits 11 x) = forestTruth flags x := by
  unfold forestTruthPacked forestTruth
  apply congrArg boolSign
  unfold PheroHash.Security.LinearLocal.dot8
  simp only [xorList, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, Bool.xor_false]
  have h (j : Fin 8) := packedGateVector_eq x j
  have k (j : Fin 8) := buildBits_get 8 flags j

  rw [show (packedGateVector (buildBits 11 x)).getLsbD 0 = cellGate (expand x) 0 from h 0,
      show (buildBits 8 flags).getLsbD 0 = flags 0 from k 0]
  rw [show (packedGateVector (buildBits 11 x)).getLsbD 1 = cellGate (expand x) 1 from h 1,
      show (buildBits 8 flags).getLsbD 1 = flags 1 from k 1]
  rw [show (packedGateVector (buildBits 11 x)).getLsbD 2 = cellGate (expand x) 2 from h 2,
      show (buildBits 8 flags).getLsbD 2 = flags 2 from k 2]
  rw [show (packedGateVector (buildBits 11 x)).getLsbD 3 = cellGate (expand x) 3 from h 3,
      show (buildBits 8 flags).getLsbD 3 = flags 3 from k 3]
  rw [show (packedGateVector (buildBits 11 x)).getLsbD 4 = cellGate (expand x) 4 from h 4,
      show (buildBits 8 flags).getLsbD 4 = flags 4 from k 4]
  rw [show (packedGateVector (buildBits 11 x)).getLsbD 5 = cellGate (expand x) 5 from h 5,
      show (buildBits 8 flags).getLsbD 5 = flags 5 from k 5]
  rw [show (packedGateVector (buildBits 11 x)).getLsbD 6 = cellGate (expand x) 6 from h 6,
      show (buildBits 8 flags).getLsbD 6 = flags 6 from k 6]
  rw [show (packedGateVector (buildBits 11 x)).getLsbD 7 = cellGate (expand x) 7 from h 7,
      show (buildBits 8 flags).getLsbD 7 = flags 7 from k 7]
  have n1 : ((0 : Fin 7).succ : Fin 8) = 1 := by decide
  have n2 : ((0 : Fin 6).succ.succ : Fin 8) = 2 := by decide
  have n3 : ((0 : Fin 5).succ.succ.succ : Fin 8) = 3 := by decide
  have n4 : ((0 : Fin 4).succ.succ.succ.succ : Fin 8) = 4 := by decide
  have n5 : ((0 : Fin 3).succ.succ.succ.succ.succ : Fin 8) = 5 := by decide
  have n6 : ((0 : Fin 2).succ.succ.succ.succ.succ.succ : Fin 8) = 6 := by decide
  have n7 : ((0 : Fin 1).succ.succ.succ.succ.succ.succ.succ : Fin 8) = 7 := by decide
  simp only [n1,n2,n3,n4,n5,n6,n7]
  ac_rfl

def flagsOf (w : BitVec 8) : Fin 8 → Bool := fun j => w.getLsbD j.val

def spectrumOK (w : BitVec 8) : Bool :=
  (fastWalshPacked 11 (forestTruthPacked w)).all fun v =>
    (v == 0) || (v.natAbs == 2^(11 - forestCost (flagsOf w)))

/-- Exhaust all 256 edge selections and all 2048 input masks of the
eleven read variables. The fast transform is proved correct, so the
finite check covers all projected coefficients, not sampled values. -/
theorem forest_spectrum_certificate : bytes.all spectrumOK = true := by
  native_decide

theorem projected_spectrum (m : ReadBits) (flags : Fin 8 → Bool) :
    projectedWalsh m flags = 0 ∨
      (projectedWalsh m flags).natAbs = 2^(11 - forestCost flags) := by
  have h := List.all_eq_true.mp forest_spectrum_certificate (buildBits 8 flags)
    (bytes_complete _)
  unfold spectrumOK at h
  have eq : flagsOf (buildBits 8 flags) = flags := by
    funext j
    exact buildBits_get _ _ _
  rw [eq, fastWalshPacked_eq] at h
  have ef : (fun x : ReadBits => forestTruthPacked (buildBits 8 flags) (buildBits 11 x)) =
      forestTruth flags := by
    funext x
    exact forestTruthPacked_eq flags x
  rw [ef, fastWalsh_correct] at h
  have hp := List.all_eq_true.mp h _ (List.mem_map.mpr
    ⟨m, assignments_complete bools bools_complete 11 m, rfl⟩)
  rw [projectedWalsh_eq]
  simpa only [Bool.or_eq_true, beq_iff_eq] using hp

theorem free_bound (m : FreeBits) : (freeWalsh m).natAbs ≤ 32 := by
  unfold freeWalsh
  have h := sum_interval (assignments bools 5) (fun x => boolSign (dotFn 5 x m)) (-1) 1
    (by intro x _; cases dotFn 5 x m <;> decide)
  rw [assignments_length] at h
  change (32 : Int) * (-1) ≤ _ ∧ _ ≤ 32 * 1 at h
  omega

theorem free_exact (m : FreeBits) : freeWalsh m = 0 ∨ freeWalsh m = 32 := by
  -- The full character spectrum of an unused five-bit block.
  have h : (assignments bools 5).all (fun p => (freeWalsh p == 0) || (freeWalsh p == 32)) = true := by
    native_decide
  have e := List.all_eq_true.mp h m (assignments_complete bools bools_complete 5 m)
  simpa only [Bool.or_eq_true, beq_iff_eq] using e

theorem forestCost_le (flags : Fin 8 → Bool) : forestCost flags ≤ 5 := by
  have h : (assignments bools 8).all (fun g => forestCost g ≤ 5) = true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp h flags (assignments_complete bools bools_complete 8 flags))

/-- Each complete aligned cell coefficient is zero or has magnitude
2^(16 - forestCost), including sharing of selected adjacent gates. -/
theorem huntCell_spectrum (m : Chemical) (flags : Fin 8 → Bool) :
    huntCellWalsh m flags = 0 ∨ (huntCellWalsh m flags).natAbs = 2^(16 - forestCost flags) := by
  rw [huntCellWalsh_projected]
  rcases projected_spectrum (compact m) flags with hp | hp
  · left; simp [hp]
  · rcases free_exact (freePart m) with hf | hf
    · left; simp [hf]
    · right
      rw [Int.natAbs_mul, hp, hf]
      have e : (32 : Int).natAbs = (2:Nat)^5 := by decide
      rw [e, ← Nat.pow_add]
      congr 1
      have h := forestCost_le flags
      omega

def huntForestCost (a b : S) : Nat :=
  (List.ofFn fun i : Fin 64 =>
    forestCost (fun j => alignedFlag a b j (indexCell i))).sum

/-- The full Hunt endpoint coefficient is either zero, or has the
exact integer magnitude corresponding to the sum of the per-cell
forest matching costs. -/
theorem hunt_spectrum (a b : S) :
    huntWalsh a b = 0 ∨ (huntWalsh a b).natAbs = 2^(1024 - huntForestCost a b) := by
  let c : Fin 64 → Int := fun i =>
    huntCellWalsh (cellView (aligned (sxor a b)) i)
      (fun j => alignedFlag a b j (indexCell i))
  let cost : Fin 64 → Nat := fun i =>
    forestCost (fun j => alignedFlag a b j (indexCell i))
  have e : huntWalsh a b = (List.ofFn c).prod := hunt_exact a b
  by_cases h : ∃ i : Fin 64, c i = 0
  · left
    rw [e]
    obtain ⟨i,hi⟩ := h
    apply PheroHash.Security.LinearLocal.int_prod_zero_of_mem
    exact List.mem_ofFn.mpr ⟨i,hi⟩
  · right
    rw [e, abs_prod_ofFn]
    have ep : (List.ofFn fun i => (c i).natAbs) =
        (List.ofFn cost).map (fun n => 2^(16-n)) := by
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      exact (huntCell_spectrum _ _).resolve_left (fun e => h ⟨i,e⟩)
    rw [ep, pow_product _ 16 (by
      intro n hn
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hn
      rw [← hi]
      exact Nat.le_trans (forestCost_le _) (by decide)), List.length_ofFn]
    rfl

end PheroHash.Security.PH256HuntLinear
