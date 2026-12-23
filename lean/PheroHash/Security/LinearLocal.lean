import PheroHash.Security.LinearComposition
import PheroHash.ReactCost
import PheroHash.Tables
import PheroHash.Security.LocalCounts

/-!
# Local signed linear correlations of PH-32

Exact finite sums for independently varying React cells, and for the
entire ordered Hunt layer using a bijective, aligned view of its gate
inputs. The corresponding absolute Walsh bounds are integer inequalities
over the actual state space. In Hunt, the shared bit of the final two
gates is counted once and compatible private masks are required.

These results concern uniform input to one layer, not input conditioned
on another layer's approximation. No multi-round hull bound or
cryptographic security claim follows. The small exhaustive truth-table
checks use native_decide, which trusts the Lean compiler.
-/

namespace PheroHash.Security.LinearLocal

open PheroHash PheroHash.ReactCost
open PheroHash.Security.LinearComposition PheroHash.Security.Differential

/-- XOR of a cell's eight masked bits. -/
def dot8 (x a : BitVec 8) : Bool :=
  (x.getLsbD 0 && a.getLsbD 0) ^^ (x.getLsbD 1 && a.getLsbD 1) ^^
  (x.getLsbD 2 && a.getLsbD 2) ^^ (x.getLsbD 3 && a.getLsbD 3) ^^
  (x.getLsbD 4 && a.getLsbD 4) ^^ (x.getLsbD 5 && a.getLsbD 5) ^^
  (x.getLsbD 6 && a.getLsbD 6) ^^ (x.getLsbD 7 && a.getLsbD 7)

def xorList (l : List Bool) := l.foldr (· ^^ ·) false

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

set_option maxHeartbeats 4000000 in
theorem dotS_cells_sum (s a : State) :
    dotS s a = xorList (List.ofFn fun c : Fin 16 => dot8 (cellOf s c.val) (cellOf a c.val)) := by
  simp only [dotS, xorList, List.ofFn_succ, List.ofFn_zero, Fin.val_succ, Fin.val_zero, Nat.reduceAdd,
    List.foldr_nil, List.foldr_cons, dot8]
  simp only [show ∀ s c, (cellOf s c).getLsbD 0 = (s.get 0).getLsbD c from fun s c => cellOf_getLsbD s c 0,
    show ∀ s c, (cellOf s c).getLsbD 1 = (s.get 1).getLsbD c from fun s c => cellOf_getLsbD s c 1,
    show ∀ s c, (cellOf s c).getLsbD 2 = (s.get 2).getLsbD c from fun s c => cellOf_getLsbD s c 2,
    show ∀ s c, (cellOf s c).getLsbD 3 = (s.get 3).getLsbD c from fun s c => cellOf_getLsbD s c 3,
    show ∀ s c, (cellOf s c).getLsbD 4 = (s.get 4).getLsbD c from fun s c => cellOf_getLsbD s c 4,
    show ∀ s c, (cellOf s c).getLsbD 5 = (s.get 5).getLsbD c from fun s c => cellOf_getLsbD s c 5,
    show ∀ s c, (cellOf s c).getLsbD 6 = (s.get 6).getLsbD c from fun s c => cellOf_getLsbD s c 6,
    show ∀ s c, (cellOf s c).getLsbD 7 = (s.get 7).getLsbD c from fun s c => cellOf_getLsbD s c 7]
  have row_get (t : State) (i : Nat) : row t i = t.get (Fin.ofNat 8 i) := by
    simp [row, Vector.getD, Vector.get, Fin.ofNat, Nat.mod_lt]
  simp only [row_get]
  simp only [Fin.ofNat]
  unfold dot par
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
    Nat.reduceAdd, Bool.xor_false]
  ac_rfl

open PheroHash.Security.LocalCounts

theorem sign_xor (a b : Bool) : boolSign (a ^^ b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> decide

theorem sign_xorList (l : List Bool) : boolSign (xorList l) = (l.map boolSign).prod := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [xorList, List.foldr_cons, sign_xor, List.map_cons, List.prod_cons]
                   exact congrArg (boolSign b * ·) ih

theorem prod_ofFn_mul (n : Nat) (f g : Fin n → Int) :
    (List.ofFn f).prod * (List.ofFn g).prod = (List.ofFn fun i => f i * g i).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, ← ih]
    ac_rfl

theorem map_prod_ofFn (n : Nat) (f : Fin n → Bool) :
    ((List.ofFn f).map boolSign).prod = (List.ofFn fun i => boolSign (f i)).prod := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, Function.comp_def]

def product (p : Fin n → α → Int) (f : Fin n → α) : Int :=
  (List.ofFn fun i => p i (f i)).prod

theorem product_prepend (p : Fin (n+1) → α → Int) (a : α) (f : Fin n → α) :
    product p (prepend a f) = p 0 a * product (fun i => p i.succ) f := by
  simp [product, List.ofFn_succ]

theorem sum_flatMap_prepend (xs : List α) (ys : List (Fin n → α))
    (p : Fin (n+1) → α → Int) :
    sumOver (xs.flatMap fun a => ys.map (prepend a)) (product p) =
      sumOver xs (p 0) * sumOver ys (product (fun i => p i.succ)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, sum_append, sum_map, ih, sum_cons, Int.add_mul]
    congr 1
    simp only [product_prepend, sum_mul_left]

/-- A sum of a product of per-coordinate factors over all assignments
is the product of their independent sums. -/
theorem assignment_sum (xs : List α) (n : Nat) (p : Fin n → α → Int) :
    sumOver (assignments xs n) (product p) =
      (List.ofFn fun i => sumOver xs (p i)).prod := by
  induction n with
  | zero => simp [assignments, product]
  | succ n ih =>
    rw [assignments, sum_flatMap_prepend, ih, List.ofFn_succ]
    rfl

def cellCorrelation (a b : BitVec 8) : Int :=
  sumOver bytes (fun x => boolSign (dot8 x a ^^ dot8 (kappa x) b))

theorem react_packed (f : Fin 16 → BitVec 8) (i : Fin 16) :
    cellOf (react (packCells f)) i.val = kappa (f i) := by
  rw [react_cell _ _ i.isLt]
  exact congrArg kappa (congrFun (cells_packCells f) i)

/-- The exact integer Walsh numerator of actual PH-32 React factorizes
into sixteen independent κ-cell numerators. -/
theorem react_exact (a b : State) :
    walsh stateEnumeration stateCharacter react a b =
      (List.ofFn fun i : Fin 16 => cellCorrelation (cells a i) (cells b i)).prod := by
  rw [walsh_eq_approximation, ← sum_perm cell_enumeration, sum_map]
  simp only [cellCorrelation]
  rw [← assignment_sum bytes 16]
  apply sum_congr
  intro f _
  rw [sign_xor, dotS_cells_sum, dotS_cells_sum, sign_xorList, sign_xorList,
    map_prod_ofFn, map_prod_ofFn, prod_ofFn_mul]
  unfold product
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [react_packed, ← sign_xor]
  change boolSign (dot8 (cells (packCells f) i) (cells a i) ^^ dot8 (kappa (f i)) (cells b i)) = _
  rw [cells_packCells]

def parity8 (w : BitVec 8) : Bool := dot8 w (~~~ (0 : BitVec 8))

theorem dot8_parity (x a : BitVec 8) : dot8 x a = parity8 (x &&& a) := by
  unfold parity8 dot8
  bv_decide

theorem parity8_xor (x y : BitVec 8) : parity8 (x ^^^ y) = (parity8 x ^^ parity8 y) := by
  unfold parity8 dot8
  bv_decide (config := {acNf := true})

theorem table_parity (w : BitVec 8) :
    Tables.par w.toNat = if parity8 w then 1 else 0 := by
  have h := all_bytes (fun v => decide (Tables.par v.toNat = if parity8 v then 1 else 0))
    (by native_decide) w
  exact of_decide_eq_true h

theorem finRange_map_val (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.range_succ_eq_map, List.map_cons, List.map_map, ← ih, List.map_map]
    rfl

theorem cellCorrelation_table (a b : BitVec 8) :
    cellCorrelation a b = Tables.cor a.toNat b.toNat := by
  unfold cellCorrelation bytes Tables.cor
  rw [sum_map, ← finRange_map_val, List.map_map]
  unfold sumOver
  congr 1
  apply List.map_congr_left
  intro i hi
  have hx : (BitVec.ofNat 8 i.val).toNat = i.val := by
    simp
  let x := BitVec.ofNat 8 i.val
  change boolSign (dot8 x a ^^ dot8 (kappa x) b) =
    (1 : Int) - 2 * (Tables.par ((a.toNat &&& i.val) ^^^ (b.toNat &&& Tables.kap i.val)) : Nat)
  have e : (((x &&& a) ^^^ (kappa x &&& b)).toNat) =
      ((a.toNat &&& i.val) ^^^ (b.toNat &&& Tables.kap i.val)) := by
    simp only [BitVec.toNat_xor, BitVec.toNat_and, Tables.kap]
    rw [show x.toNat = i.val from hx, Nat.and_comm a.toNat i.val,
      Nat.and_comm b.toNat (kappa x).toNat]
  rw [← e, table_parity, parity8_xor, ← dot8_parity, ← dot8_parity]
  cases dot8 x a <;> cases dot8 (kappa x) b <;> decide

theorem byte_nonzero_mem (a : BitVec 8) (ha : a ≠ 0) : a.toNat ∈ Tables.nz := by
  have hp : a.toNat ≠ 0 := by
    intro h
    apply ha
    exact BitVec.eq_of_toNat_eq h
  have hl := a.isLt
  unfold Tables.nz
  rw [show 256 = 255 + 1 by decide, List.range_succ_eq_map, List.tail_cons]
  exact List.mem_map.mpr ⟨a.toNat - 1, List.mem_range.mpr (by omega), by omega⟩

theorem cellCorrelation_active_bound (a b : BitVec 8) (ha : a ≠ 0) :
    (cellCorrelation a b).natAbs ≤ 128 := by
  rw [cellCorrelation_table]
  have hm := byte_nonzero_mem a ha
  by_cases hb : b = 0
  · subst hb
    have h := List.all_eq_true.mp Tables.lin_active_iff a.toNat hm
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1]
  · have hn := byte_nonzero_mem b hb
    have h := List.all_eq_true.mp (List.all_eq_true.mp Tables.max_correlation a.toNat hm) b.toNat hn
    exact of_decide_eq_true h

theorem cellCorrelation_zero_bound (b : BitVec 8) :
    (cellCorrelation 0 b).natAbs ≤ 256 := by
  by_cases hb : b = 0
  · subst hb
    rw [cellCorrelation_table]
    native_decide
  · rw [cellCorrelation_table]
    have h := List.all_eq_true.mp Tables.lin_active_iff b.toNat (byte_nonzero_mem b hb)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [h.2]

theorem scaled_prod (n : Nat) (c : Fin n → Int) (p : Fin n → Bool)
    (h : ∀ i, (c i).natAbs * 2 ^ (if p i then 1 else 0) ≤ 256) :
    ((List.ofFn c).prod).natAbs * 2 ^ ((List.ofFn p).countP id) ≤ 256 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, Int.natAbs_mul, List.countP_cons, id_eq,
      Nat.pow_add, Nat.pow_succ]
    calc
      _ = (c 0).natAbs * 2 ^ (if p 0 then 1 else 0) *
          (((List.ofFn fun i => c i.succ).prod).natAbs * 2 ^ ((List.ofFn fun i => p i.succ).countP id)) := by
        ac_rfl
      _ ≤ 256 * 256 ^ n := Nat.mul_le_mul (h 0) (ih _ _ (fun i => h i.succ))
      _ = 256 ^ n * 256 := Nat.mul_comm _ _

theorem active_count (a : State) :
    ((List.ofFn fun i : Fin 16 => cells a i != 0).countP id) =
      PheroHash.Trail.pop (PheroHash.Trail.activeCells a) := by
  unfold PheroHash.Trail.pop
  rw [← List.countP_eq_length_filter, ← finRange_map_val 16, List.countP_map]
  have eq : (List.ofFn fun i : Fin 16 => cells a i != 0) =
      (List.finRange 16).map (fun i => cells a i != 0) := by
    rw [List.finRange, List.map_ofFn]
    rfl
  rw [eq, List.countP_map]
  apply List.countP_congr
  intro i _
  simp only [Function.comp_apply, id_eq, bne_iff_ne, cells]
  exact (active_iff a i.val).symm

/-- A uniform PH-32 React approximation has absolute correlation at
most 2^(-number of active input cells). The displayed integer inequality
clears the denominator 2^128 and matches the React trail weight divided
by two. It is unconditional for the single step only. -/
theorem react_abs_bound (a b : State) :
    (walsh stateEnumeration stateCharacter react a b).natAbs *
      2 ^ PheroHash.Trail.pop (PheroHash.Trail.activeCells a) ≤ 2 ^ 128 := by
  rw [react_exact, ← active_count]
  have h : ∀ i : Fin 16,
      (cellCorrelation (cells a i) (cells b i)).natAbs *
        2 ^ (if cells a i != 0 then 1 else 0) ≤ 256 := by
    intro i
    by_cases e : cells a i = 0
    · simpa [e] using cellCorrelation_zero_bound (cells b i)
    · have q : (cells a i != 0) = true := by simpa using e
      rw [q]
      change (cellCorrelation (cells a i) (cells b i)).natAbs * 2 ≤ 256
      have hh := cellCorrelation_active_bound (cells a i) (cells b i) e
      omega
  have bound := scaled_prod 16 _ _ h
  exact Nat.le_trans bound (by decide)

/-! ## Local tied-gate truth table

Two selected gates share a bit z, one with z and one with its
complement. Their private bits are u and v. This is the gate shape of
the third and fourth hunts in the coordinates that expose the inputs
actually read by each hunt. The theorem here establishes the local
signed coefficient only; lifting all simultaneously active gates to
the full state requires a separate coordinate factorization.
-/

/-- Signed numerator on the three independent bits of the pair. -/
def tiedLocal (az au av : Bool) : Int :=
  sumOver bools fun z => sumOver bools fun u => sumOver bools fun v =>
    boolSign ((az && z) ^^ (au && u) ^^ (av && v) ^^
      (z && !u) ^^ (v && !z))

/-- If the two private-bit masks agree, the signed coefficient is zero.
Otherwise its magnitude is 4/8, rather than (1/2)^2. -/
theorem tiedLocal_exact (az au av : Bool) :
    (tiedLocal az au av).natAbs = if au = av then 0 else 4 := by
  cases az <;> cases au <;> cases av <;> decide

theorem tiedLocal_cancel (az au av : Bool) (h : au = av) :
    tiedLocal az au av = 0 := by
  have e := tiedLocal_exact az au av
  rw [ite_eq_left h] at e
  omega

/-! ## Actual ordered Hunt phase in the coordinates of its gate inputs -/

open PheroHash.HuntCost

def g0 (y : State) : Word := row y 0 &&& ~~~ move (row y 1) (-2, -1)
def g1 (y : State) : Word := move (row y 2) (0, -1) &&& ~~~ move (row y 3) (-1, -1)
def g2 (y : State) : Word := move (row y 6) (0, -1) &&& ~~~ move (row y 7) (-1, 0)
def g3 (y : State) : Word := move (row y 5) (1, 1) &&& ~~~ move (row y 6) (0, -2)

def seenPhase (a b y : State) : Bool :=
  dotS y (xorState a b) ^^ dot (g0 y) (row a 7) ^^ dot (g1 y) (row b 1) ^^
    dot (g2 y) (row a 5) ^^ dot (g3 y) (row b 4)

theorem hunt_seen_phase (a b x : State) :
    (dotS x a ^^ dotS (hunt x) b) = seenPhase a b (seen x) := by
  unfold seenPhase
  rw [dotS_comm (seen x), dotS_xorState, dotS_comm a, dotS_comm b]
  simp only [dotS, g0, g1, g2, g3, seen, hunt, LinTrail.huntStep, LinTrail.huntAt, hunts,
    List.foldl, List.getD_cons_zero, List.getD_cons_succ, row_setRow, Nat.reduceMod,
    ↓reduceIte, dot_xor_left]
  simp
  have m0 (w : Word) : move w (0,0) = w := by simp [move]; bv_decide
  simp only [m0, dot_xor_left]
  bv_decide (config := {acNf := true})

/-- Align input pairs to a common cell index, and the shared row 6 of
the last two hunts to the fourth hunt's cell index. -/
def align (s : State) : State :=
  mk (row s 0) (move (row s 1) (-2,-1)) (move (row s 2) (0,-1))
    (move (row s 3) (-1,-1)) (row s 4) (move (row s 5) (1,1))
    (move (row s 6) (0,-2)) (move (row s 7) (-1,-1))

def alignInv (s : State) : State :=
  mk (row s 0) (move (row s 1) (2,1)) (move (row s 2) (0,1))
    (move (row s 3) (1,1)) (row s 4) (move (row s 5) (-1,-1))
    (move (row s 6) (0,2)) (move (row s 7) (1,1))

theorem inv_align (s : State) : alignInv (align s) = s := by
  rw [state_eq_rows]
  simp only [alignInv, align, row_mk, move]
  simp
  bv_decide

theorem align_inv (s : State) : align (alignInv s) = s := by
  rw [state_eq_rows]
  simp only [alignInv, align, row_mk, move]
  simp
  bv_decide

theorem dot_move_same (x y : Word) (m : Move) :
    dot (move x m) (move y m) = dot x y := by
  rw [dot_move]
  congr 1
  unfold move neg
  have ha : (m.1 % 4).toNat < 4 := by omega
  have hb : (m.2 % 4).toNat < 4 := by omega
  have ea : ((-m.1) % 4).toNat = (4-(m.1 % 4).toNat)%4 := by omega
  have eb : ((-m.2) % 4).toNat = (4-(m.2 % 4).toNat)%4 := by omega
  rw [ea, eb]
  generalize (m.1 % 4).toNat = a at *
  generalize (m.2 % 4).toNat = b at *
  have h1 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have h2 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases h1 with rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl <;> simp <;> bv_decide

theorem align_dot (s d : State) : dotS (align s) (align d) = dotS s d := by
  simp only [dotS, align, row_mk, dot_move_same]

def alignedPhase (a b z : State) : Bool :=
  dotS z (align (xorState a b)) ^^ dot (row z 0 &&& ~~~row z 1) (row a 7) ^^
    dot (row z 2 &&& ~~~row z 3) (row b 1) ^^
    dot (row z 6 &&& ~~~row z 7) (move (row a 5) (0,-1)) ^^
    dot (row z 5 &&& ~~~row z 6) (row b 4)

theorem g2_align (y : State) : move (g2 y) (0,-1) = row (align y) 6 &&& ~~~row (align y) 7 := by
  simp only [g2, align, row_mk, move]
  simp
  bv_decide

theorem seen_aligned (a b y : State) : seenPhase a b y = alignedPhase a b (align y) := by
  unfold seenPhase alignedPhase
  rw [align_dot, ← g2_align, dot_move_same]
  simp only [g0, g1, g3, align, row_mk]

theorem hunt_aligned_phase (a b x : State) :
    (dotS x a ^^ dotS (hunt x) b) = alignedPhase a b (align (seen x)) := by
  rw [hunt_seen_phase, seen_aligned]

theorem dot_word_cells (x a : Word) :
    dot x a = xorList (List.ofFn fun i : Fin 16 => x.getLsbD i.val && a.getLsbD i.val) := by
  simp only [dot, par, xorList, List.ofFn_succ, List.ofFn_zero, Fin.val_succ, Fin.val_zero,
    Nat.reduceAdd, List.foldr_cons, List.foldr_nil, BitVec.getLsbD_xor,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, Bool.xor_false]
  ac_rfl

theorem xor_ofFn_pair (n : Nat) (f g : Fin n → Bool) :
    (xorList (List.ofFn f) ^^ xorList (List.ofFn g)) =
      xorList (List.ofFn fun i => f i ^^ g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, xorList, List.foldr_cons]
    unfold xorList at ih
    rw [← ih]
    ac_rfl

def gateMask0 (a : State) (i : Fin 16) := (row a 7).getLsbD i.val
def gateMask1 (b : State) (i : Fin 16) := (row b 1).getLsbD i.val
def gateMask2 (a : State) (i : Fin 16) := (move (row a 5) (0,-1)).getLsbD i.val
def gateMask3 (b : State) (i : Fin 16) := (row b 4).getLsbD i.val

def huntCellPhase (m x : BitVec 8) (g0 g1 g2 g3 : Bool) : Bool :=
  dot8 x m ^^ ((x.getLsbD 0 && !x.getLsbD 1) && g0) ^^
    ((x.getLsbD 2 && !x.getLsbD 3) && g1) ^^
    ((x.getLsbD 6 && !x.getLsbD 7) && g2) ^^
    ((x.getLsbD 5 && !x.getLsbD 6) && g3)

theorem aligned_cell_phase (a b z : State) :
    alignedPhase a b z = xorList (List.ofFn fun i : Fin 16 =>
      huntCellPhase (cells (align (xorState a b)) i) (cells z i)
        (gateMask0 a i) (gateMask1 b i) (gateMask2 a i) (gateMask3 b i)) := by
  unfold alignedPhase
  rw [dotS_cells_sum]
  simp only [dot_word_cells, xor_ofFn_pair]
  apply congrArg xorList
  apply congrArg List.ofFn
  funext i
  unfold huntCellPhase cells gateMask0 gateMask1 gateMask2 gateMask3
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
  have h (j : Fin 8) : (cellOf z i.val).getLsbD j.val = (row z j.val).getLsbD i.val := by
    rw [cellOf_getLsbD]
    simp [row, Vector.getD, Vector.get, Nat.mod_eq_of_lt j.isLt]
  simp only [show (cellOf z i.val).getLsbD 0 = (row z 0).getLsbD i.val from h 0,
    show (cellOf z i.val).getLsbD 1 = (row z 1).getLsbD i.val from h 1,
    show (cellOf z i.val).getLsbD 2 = (row z 2).getLsbD i.val from h 2,
    show (cellOf z i.val).getLsbD 3 = (row z 3).getLsbD i.val from h 3,
    show (cellOf z i.val).getLsbD 5 = (row z 5).getLsbD i.val from h 5,
    show (cellOf z i.val).getLsbD 6 = (row z 6).getLsbD i.val from h 6,
    show (cellOf z i.val).getLsbD 7 = (row z 7).getLsbD i.val from h 7]

theorem align_seen_enumeration :
    (stateEnumeration.map (fun x => align (seen x))).Perm stateEnumeration := by
  have hn : (stateEnumeration.map (fun x => align (seen x))).Nodup := by
    apply List.Pairwise.map _ _ stateEnumeration_nodup
    intro a b h e
    apply h
    have e1 := congrArg alignInv e
    rw [inv_align, inv_align] at e1
    have e2 := congrArg seenInv e1
    rwa [seenInv_seen, seenInv_seen] at e2
  apply (List.perm_ext_iff_of_nodup hn stateEnumeration_nodup).2
  intro x
  refine ⟨fun _ => stateEnumeration_complete _, fun _ => List.mem_map.mpr ⟨seenInv (alignInv x),
    stateEnumeration_complete _, ?_⟩⟩
  rw [seen_seenInv, align_inv]

def huntCellCorrelation (m : BitVec 8) (g0 g1 g2 g3 : Bool) : Int :=
  sumOver bytes (fun x => boolSign (huntCellPhase m x g0 g1 g2 g3))

/-- Exact signed coefficient of the *whole ordered Hunt layer* as a
product of sixteen aligned byte-coordinate sums. The alignment is
bijective even though successive hunts share some original state bits. -/
theorem hunt_exact (a b : State) :
    walsh stateEnumeration stateCharacter hunt a b =
      (List.ofFn fun i : Fin 16 =>
        huntCellCorrelation (cells (align (xorState a b)) i)
          (gateMask0 a i) (gateMask1 b i) (gateMask2 a i) (gateMask3 b i)).prod := by
  rw [walsh_eq_approximation]
  have e : sumOver stateEnumeration (fun x => boolSign (dotS x a ^^ dotS (hunt x) b)) =
      sumOver (stateEnumeration.map (fun x => align (seen x))) (fun z => boolSign (alignedPhase a b z)) := by
    rw [sum_map]
    apply sum_congr
    intro x _
    rw [hunt_aligned_phase]
  rw [e, sum_perm align_seen_enumeration, ← sum_perm cell_enumeration, sum_map]
  simp only [huntCellCorrelation]
  rw [← assignment_sum bytes 16]
  apply sum_congr
  intro f _
  rw [aligned_cell_phase, sign_xorList, map_prod_ofFn]
  unfold product
  rw [cells_packCells]

/-- Two selected gates on the shared bit cost one bit together, not
two. The other two gates have disjoint inputs. -/
def gateCost (g0 g1 g2 g3 : Bool) : Nat :=
  (if g0 then 1 else 0) + (if g1 then 1 else 0) + (if g2 || g3 then 1 else 0)

/-- Exact finite check of every combination of gate flags and every
8-bit mask. No state enumeration larger than a byte is executed. -/
theorem huntCell_bound (m : BitVec 8) (g0 g1 g2 g3 : Bool) :
    (huntCellCorrelation m g0 g1 g2 g3).natAbs * 2 ^ gateCost g0 g1 g2 g3 ≤ 256 := by
  cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;>
    apply of_decide_eq_true <;>
    apply all_bytes _ _ m <;>
    native_decide

/-- The two private mask bits of a selected tied pair must differ for
the local coefficient to be nonzero, regardless of the shared mask bit
or the states of the other two gates. -/
theorem huntCell_tie_cancel (m : BitVec 8) (g0 g1 : Bool)
    (h : m.getLsbD 5 = m.getLsbD 7) : huntCellCorrelation m g0 g1 true true = 0 := by
  have hh : (m.getLsbD 5 != m.getLsbD 7) = false := by rw [h]; simp
  have checked : ((m.getLsbD 5 != m.getLsbD 7) ||
      decide (huntCellCorrelation m g0 g1 true true = 0)) = true := by
    cases g0 <;> cases g1 <;>
      apply all_bytes _ _ m <;>
      native_decide
  rw [hh] at checked
  simpa using checked

def huntEndpointCost (a b : State) : Nat :=
  (List.ofFn fun i : Fin 16 =>
    gateCost (gateMask0 a i) (gateMask1 b i) (gateMask2 a i) (gateMask3 b i)).sum

theorem scaled_prod_nat (n : Nat) (c : Fin n → Int) (p : Fin n → Nat)
    (h : ∀ i, (c i).natAbs * 2 ^ p i ≤ 256) :
    ((List.ofFn c).prod).natAbs * 2 ^ ((List.ofFn p).sum) ≤ 256 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, Int.natAbs_mul, List.sum_cons,
      Nat.pow_add, Nat.pow_succ]
    calc
      _ = (c 0).natAbs * 2 ^ p 0 *
          (((List.ofFn fun i => c i.succ).prod).natAbs * 2 ^ ((List.ofFn fun i => p i.succ).sum)) := by
        ac_rfl
      _ ≤ 256 * 256 ^ n := Nat.mul_le_mul (h 0) (ih _ _ (fun i => h i.succ))
      _ = 256 ^ n * 256 := Nat.mul_comm _ _

/-- Single-layer absolute Hunt correlation bound, on endpoint masks,
including tied gate sharing through the aligned coordinates. -/
theorem hunt_abs_bound (a b : State) :
    (walsh stateEnumeration stateCharacter hunt a b).natAbs *
      2 ^ huntEndpointCost a b ≤ 2 ^ 128 := by
  rw [hunt_exact, huntEndpointCost]
  apply Nat.le_trans (scaled_prod_nat 16 _ _ (fun i => huntCell_bound _ _ _ _ _))
  decide

theorem int_prod_zero_of_mem (xs : List Int) (h : 0 ∈ xs) : xs.prod = 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | ht
    · subst x; simp
    · simp [ih ht]

/-- The actual whole-Hunt coefficient vanishes when a selected tied
pair has equal private masks in aligned endpoint coordinates. -/
theorem hunt_tie_cancel (a b : State) (i : Fin 16)
    (h2 : gateMask2 a i = true) (h3 : gateMask3 b i = true)
    (hprivate : (cells (align (xorState a b)) i).getLsbD 5 =
      (cells (align (xorState a b)) i).getLsbD 7) :
    walsh stateEnumeration stateCharacter hunt a b = 0 := by
  rw [hunt_exact]
  apply int_prod_zero_of_mem
  apply List.mem_ofFn.mpr
  refine ⟨i, ?_⟩
  rw [h2, h3]
  exact huntCell_tie_cancel _ _ _ hprivate

/-! ## Connection to the trail model's masks and tied rule -/

open PheroHash.LinTrail

theorem active_zero_row (v : State) (h : PheroHash.Trail.activeCells v = 0)
    (i : Nat) (hi : i < 8) : row v i = 0 := by
  simp only [PheroHash.Trail.activeCells] at h
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    bv_decide

theorem huntOK_keeps (h : Hunt) (mi mo : State) (ok : HuntOK h mi mo)
    (i : Nat) (hi : i < 8) (p : i ≠ h.pred % 8) (o : i ≠ h.other % 8) :
    row mi i = row mo i := by
  have z := active_zero_row (viol h mi mo) ok i hi
  rw [row_viol _ _ _ _ hi, ite_eq_right p, ite_eq_right o] at z
  bv_decide

theorem basic_endpoint_rows (t : LStep) (h : LBasic t) :
    row t.m0 7 = row t.m1 7 ∧ row t.m2 1 = row t.m4 1 ∧
    row t.m0 5 = row t.m3 5 ∧ row t.m1 7 = row t.m2 7 ∧
    row t.m3 7 = row t.m4 7 := by
  refine ⟨huntOK_keeps _ _ _ h.hunt0 7 (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · exact (huntOK_keeps _ _ _ h.hunt2 1 (by decide) (by decide) (by decide)).trans
      (huntOK_keeps _ _ _ h.hunt3 1 (by decide) (by decide) (by decide))
  · exact (huntOK_keeps _ _ _ h.hunt0 5 (by decide) (by decide) (by decide)).trans
      ((huntOK_keeps _ _ _ h.hunt1 5 (by decide) (by decide) (by decide)).trans
        (huntOK_keeps _ _ _ h.hunt2 5 (by decide) (by decide) (by decide)))
  · exact huntOK_keeps _ _ _ h.hunt1 7 (by decide) (by decide) (by decide)
  · exact huntOK_keeps _ _ _ h.hunt3 7 (by decide) (by decide) (by decide)

theorem pop_sum_bits (w : Word) :
    (List.ofFn fun i : Fin 16 => if w.getLsbD i.val then 1 else 0).sum =
      PheroHash.Trail.pop w := by
  have h : ∀ l : List Bool, (l.map fun b => if b then (1 : Nat) else 0).sum = l.countP id := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [ih, Nat.add_comm]
  change (List.ofFn fun i : Fin 16 => if w.getLsbD i.val then 1 else 0).sum = _
  rw [show (List.ofFn fun i : Fin 16 => if w.getLsbD i.val then (1 : Nat) else 0) =
      ((List.ofFn fun i : Fin 16 => w.getLsbD i.val).map fun b => if b then 1 else 0) from by
      rw [List.map_ofFn]; rfl, h, ofFn_bits, List.countP_map]
  exact popBits_word w

theorem sum_ofFn_add (n : Nat) (f g : Fin n → Nat) :
    (List.ofFn fun i => f i + g i).sum = (List.ofFn f).sum + (List.ofFn g).sum := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ, List.sum_cons, ih]; omega

theorem pop_move_up (w : Word) : PheroHash.Trail.pop (move w (0,-1)) = PheroHash.Trail.pop w := by
  have k := (pop_move (move w (0,-1))).2.2.1
  have inv : move (move w (0,-1)) (0,1) = w := by simp [move]; bv_decide
  rwa [inv, eq_comm] at k

theorem huntEndpointCost_eq (a b : State) :
    huntEndpointCost a b =
      PheroHash.Trail.pop (row a 7) + PheroHash.Trail.pop (row b 1) +
      PheroHash.Trail.pop (move (row a 5) (0,-1) ||| row b 4) := by
  unfold huntEndpointCost gateCost
  rw [sum_ofFn_add, sum_ofFn_add]
  have h0 := pop_sum_bits (row a 7)
  change (List.ofFn fun i : Fin 16 => if gateMask0 a i then 1 else 0).sum = _ at h0
  have h1 := pop_sum_bits (row b 1)
  change (List.ofFn fun i : Fin 16 => if gateMask1 b i then 1 else 0).sum = _ at h1
  have h23 := pop_sum_bits (move (row a 5) (0,-1) ||| row b 4)
  simp only [BitVec.getLsbD_or] at h23
  change (List.ofFn fun i : Fin 16 => if gateMask2 a i || gateMask3 b i then 1 else 0).sum = _ at h23
  rw [h0,h1,h23]

/-- For any basic-admissible internal trail with these endpoints, the
whole-Hunt correlation bound counts exactly half its Hunt weight. -/
theorem huntEndpointCost_matches (t : LStep) (h : LBasic t) :
    2 * huntEndpointCost t.m0 t.m4 = LinTrail.huntWeight t := by
  obtain ⟨e7, e1, e5, _, _⟩ := basic_endpoint_rows t h
  rw [huntEndpointCost_eq, e7, ← e1, e5]
  unfold LinTrail.huntWeight LinTrail.tied
  have k := pop_or (move (row t.m3 5) (0,-1)) (row t.m4 4)
  rw [pop_move_up, BitVec.and_comm] at k
  omega

/-- The actual whole Hunt coefficient satisfies the model's Hunt cost
for any basic-admissible trail. This is a layer coefficient, not the
product of the four individual Hunt-step coefficients. -/
theorem hunt_model_bound (t : LStep) (h : LBasic t) :
    (walsh stateEnumeration stateCharacter hunt t.m0 t.m4).natAbs *
      2 ^ (LinTrail.huntWeight t / 2) ≤ 2 ^ 128 := by
  have e := huntEndpointCost_matches t h
  have e' : LinTrail.huntWeight t / 2 = huntEndpointCost t.m0 t.m4 := by omega
  rw [e']
  exact hunt_abs_bound _ _

theorem basic_gate_tied (t : LStep) (h : LBasic t) (i : Fin 16) :
    (gateMask2 t.m0 i && gateMask3 t.m4 i) = (LinTrail.tied t).getLsbD i.val := by
  obtain ⟨_, _, e5, _, _⟩ := basic_endpoint_rows t h
  simp only [gateMask2, gateMask3, e5, LinTrail.tied, BitVec.getLsbD_and, Bool.and_comm]

theorem basic_private_masks (t : LStep) (h : LBasic t) (i : Fin 16) :
    ((cells (align (xorState t.m0 t.m4)) i).getLsbD 5 =
      (LinTrail.far3 t).getLsbD i.val) ∧
    ((cells (align (xorState t.m0 t.m4)) i).getLsbD 7 =
      (move (LinTrail.far2 t) (0,-1)).getLsbD i.val) := by
  obtain ⟨e7, _, e5, e7', e7''⟩ := basic_endpoint_rows t h
  have hrow (s : State) (j : Fin 8) : row s j.val = s.get j := by
    simp [row, Vector.getD, Vector.get, Nat.mod_eq_of_lt j.isLt]
  have c5 : (cellOf (align (xorState t.m0 t.m4)) i.val).getLsbD 5 =
      (row (align (xorState t.m0 t.m4)) 5).getLsbD i.val := by
    rw [show (cellOf (align (xorState t.m0 t.m4)) i.val).getLsbD 5 =
       ((align (xorState t.m0 t.m4)).get 5).getLsbD i.val from cellOf_getLsbD _ _ 5,
       ← hrow _ 5]
    rfl
  have c7 : (cellOf (align (xorState t.m0 t.m4)) i.val).getLsbD 7 =
      (row (align (xorState t.m0 t.m4)) 7).getLsbD i.val := by
    rw [show (cellOf (align (xorState t.m0 t.m4)) i.val).getLsbD 7 =
       ((align (xorState t.m0 t.m4)).get 7).getLsbD i.val from cellOf_getLsbD _ _ 7,
       ← hrow _ 7]
    rfl
  unfold cells
  rw [c5,c7]
  simp only [align, row_mk, row_xorState, e5, e7, e7', ← e7'',
    LinTrail.far3, LinTrail.far2]
  constructor
  · trivial
  · have eq (w : Word) : move w (-1,-1) = move (move w (-1,0)) (0,-1) := by
      simp [move]
      bv_decide
    rw [eq]

theorem word_nonzero_bit (w : Word) (hw : w ≠ 0) :
    ∃ i : Fin 16, w.getLsbD i.val = true := by
  apply Classical.byContradiction
  intro h
  apply hw
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : w.getLsbD i ≠ true := fun he => h ⟨⟨i,hi⟩,he⟩
  cases q : w.getLsbD i <;> simp_all

/-- For a basic-admissible trail failing the model's tied-mask clause,
the whole-Hunt endpoint coefficient is exactly zero. It is not the
assertion that each of the individual internal-mask contributions is zero. -/
theorem hunt_model_tied_cancel (t : LStep) (h : LBasic t)
    (hbad : LinTrail.tied t &&& ~~~ (LinTrail.far3 t ^^^ move (LinTrail.far2 t) (0,-1)) ≠ 0) :
    walsh stateEnumeration stateCharacter hunt t.m0 t.m4 = 0 := by
  obtain ⟨i, hi⟩ := word_nonzero_bit _ hbad
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, i.isLt, decide_true,
    Bool.true_and, Bool.and_eq_true] at hi
  obtain ⟨ht, hp⟩ := hi
  have hg := basic_gate_tied t h i
  rw [ht, Bool.and_eq_true] at hg
  obtain ⟨h5,h7⟩ := basic_private_masks t h i
  apply hunt_tie_cancel _ _ i hg.1 hg.2
  rw [h5,h7]
  generalize (LinTrail.far3 t).getLsbD i.val = x at *
  generalize (move (LinTrail.far2 t) (0,-1)).getLsbD i.val = y at *
  cases x <;> cases y <;> simp_all


/-- The numerator of one grouped React/Hunt path contribution. The
    denominator is (2^128)^2, not the denominator of a whole hull. -/
noncomputable def groupedNumerator (t : LStep) : Int :=
  walsh stateEnumeration stateCharacter react t.a t.m0 *
  walsh stateEnumeration stateCharacter hunt t.m0 t.m4

theorem grouped_weight_even (t : LStep) (h : LBasic t) :
    LinTrail.weight t = 2 * (PheroHash.Trail.pop (PheroHash.Trail.activeCells t.a) +
      huntEndpointCost t.m0 t.m4) := by
  unfold LinTrail.weight LinTrail.reactWeight
  rw [← huntEndpointCost_matches t h]
  omega

/-- The magnitude of a grouped React/Hunt contribution exactly obeys
    the model's correlation-weight bound. It does not bound the sum
    over different intermediate masks. -/
theorem grouped_step_bound (t : LStep) (h : LBasic t) :
    (groupedNumerator t).natAbs * 2^(LinTrail.weight t / 2) ≤ 2^256 := by
  have e : LinTrail.weight t / 2 =
      PheroHash.Trail.pop (PheroHash.Trail.activeCells t.a) + huntEndpointCost t.m0 t.m4 := by
    rw [grouped_weight_even t h]
    omega
  rw [groupedNumerator, Int.natAbs_mul, e, Nat.pow_add]
  calc
    _ = ((walsh stateEnumeration stateCharacter react t.a t.m0).natAbs *
        2^PheroHash.Trail.pop (PheroHash.Trail.activeCells t.a)) *
        ((walsh stateEnumeration stateCharacter hunt t.m0 t.m4).natAbs *
        2^huntEndpointCost t.m0 t.m4) := Nat.mul_mul_mul_comm _ _ _ _
    _ ≤ 2^128 * 2^128 := Nat.mul_le_mul (react_abs_bound t.a t.m0) (hunt_abs_bound t.m0 t.m4)
    _ = 2^256 := by decide

theorem grouped_tied_zero (t : LStep) (h : LBasic t) (bad : ¬ LValid t) :
    groupedNumerator t = 0 := by
  have hf : LinTrail.tied t &&& ~~~ (LinTrail.far3 t ^^^ move (LinTrail.far2 t) (0,-1)) ≠ 0 := by
    intro e
    exact bad ⟨h, e⟩
  rw [groupedNumerator, hunt_model_tied_cancel t h hf, Int.mul_zero]

end PheroHash.Security.LinearLocal
