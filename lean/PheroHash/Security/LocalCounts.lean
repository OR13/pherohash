import PheroHash.Security.Differential
import PheroHash.ReactCost
import PheroHash.HuntCost

/-! Exact uniform-state counts, not conditional multi-round probabilities. -/
namespace PheroHash.Security.LocalCounts
open PheroHash PheroHash.Trail
open PheroHash.Security.Differential

def prepend (a : α) (f : Fin n → α) : Fin (n+1) → α := Fin.cases a f

@[simp] theorem prepend_zero (a : α) (f : Fin n → α) : prepend a f 0 = a := rfl
@[simp] theorem prepend_succ (a : α) (f : Fin n → α) (i : Fin n) :
    prepend a f i.succ = f i := by simp [prepend]

theorem prepend_inj {a b : α} {f g : Fin n → α}
    (h : prepend a f = prepend b g) : a = b ∧ f = g := by
  constructor
  · simpa using congrFun h 0
  · funext i
    simpa using congrFun h i.succ

def assignments (xs : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => i.elim0]
  | n+1 => xs.flatMap fun a => (assignments xs n).map (prepend a)

theorem assignments_complete (xs : List α) (full : ∀ a : α, a ∈ xs)
    (n : Nat) (f : Fin n → α) : f ∈ assignments xs n := by
  induction n with
  | zero =>
    simp only [assignments, List.mem_singleton]
    funext i
    exact i.elim0
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0, full _, List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem prepend_flatMap_nodup (xs : List α) (ys : List (Fin n → α))
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap fun a => ys.map (prepend a)).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun f g h e => h (prepend_inj e).2) hy,
      ih hxs, ?_⟩
    intro x hx y hy' eq
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, hy'⟩ := List.mem_flatMap.mp hy'
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hy'
    exact ha ((prepend_inj eq).1 ▸ hb)

theorem assignments_nodup (xs : List α) (hx : xs.Nodup) (n : Nat) :
    (assignments xs n).Nodup := by
  induction n with
  | zero => simp [assignments]
  | succ n ih => exact prepend_flatMap_nodup xs _ hx ih

def accepts (p : Fin n → α → Bool) (f : Fin n → α) : Bool :=
  (List.ofFn fun i => p i (f i)).all id

@[simp] theorem accepts_prepend (p : Fin (n+1) → α → Bool) (a : α) (f : Fin n → α) :
    accepts p (prepend a f) = (p 0 a && accepts (fun i => p i.succ) f) := by
  simp [accepts, List.ofFn_succ]

theorem count_flatMap_prepend (xs : List α) (ys : List (Fin n → α))
    (p : Fin (n+1) → α → Bool) :
    (xs.flatMap fun a => ys.map (prepend a)).countP (accepts p) =
      xs.countP (p 0) * ys.countP (accepts (fun i => p i.succ)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_map, ih, List.countP_cons]
    cases h : p 0 a <;> simp [Function.comp_def, h, Nat.add_mul, Nat.add_comm]

theorem assignment_count (xs : List α) (n : Nat) (p : Fin n → α → Bool) :
    (assignments xs n).countP (accepts p) =
    (List.ofFn fun i => xs.countP (p i)).prod := by
  induction n with
  | zero => simp [assignments, accepts]
  | succ n ih =>
    rw [assignments, count_flatMap_prepend, ih, List.ofFn_succ]
    rfl

theorem accepts_iff (p : Fin n → α → Bool) (f : Fin n → α) :
    accepts p f = true ↔ ∀ i, p i (f i) = true := by
  simp [accepts, List.all_eq_true, List.mem_ofFn]

/-- Complete state encodings by independent coordinates. -/
theorem mapped_enumeration (xs : List α) (nd : xs.Nodup) (full : ∀ a : α, a ∈ xs)
    (encode : (Fin n → α) → State) (decode : State → Fin n → α)
    (left : ∀ f, decode (encode f) = f) (right : ∀ s, encode (decode s) = s) :
    ((assignments xs n).map encode).Perm stateEnumeration := by
  have hn : ((assignments xs n).map encode).Nodup := List.Pairwise.map encode (fun a b h e => h
    ((left a).symm.trans ((congrArg decode e).trans (left b)))) (assignments_nodup xs nd n)
  apply (List.perm_ext_iff_of_nodup hn stateEnumeration_nodup).2
  intro s
  refine ⟨fun _ => stateEnumeration_complete s, fun _ => List.mem_map.mpr
    ⟨decode s, assignments_complete xs full _ _, right s⟩⟩

/-- All bytes, in canonical order. -/
def bytes : List (BitVec 8) := (List.finRange 256).map fun i => BitVec.ofNat 8 i.val

theorem bytes_nodup : bytes.Nodup := by
  unfold bytes
  apply List.Pairwise.map _ _ (List.nodup_finRange 256)
  intro a b h e
  apply h
  apply Fin.ext
  have e' := congrArg BitVec.toNat e
  simpa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using e'

theorem bytes_complete (b : BitVec 8) : b ∈ bytes := by
  apply List.mem_map.mpr
  exact ⟨⟨b.toNat, b.isLt⟩, List.mem_finRange _, by simp⟩

def cells (s : State) : Fin 16 → BitVec 8 := fun i => cellOf s i.val

def packCells (f : Fin 16 → BitVec 8) : State := Vector.ofFn fun i =>
  BitVec.ofBool ((f 15).getLsbD i.val) ++ BitVec.ofBool ((f 14).getLsbD i.val) ++ BitVec.ofBool ((f 13).getLsbD i.val) ++ BitVec.ofBool ((f 12).getLsbD i.val) ++ BitVec.ofBool ((f 11).getLsbD i.val) ++ BitVec.ofBool ((f 10).getLsbD i.val) ++ BitVec.ofBool ((f 9).getLsbD i.val) ++ BitVec.ofBool ((f 8).getLsbD i.val) ++ BitVec.ofBool ((f 7).getLsbD i.val) ++ BitVec.ofBool ((f 6).getLsbD i.val) ++ BitVec.ofBool ((f 5).getLsbD i.val) ++ BitVec.ofBool ((f 4).getLsbD i.val) ++ BitVec.ofBool ((f 3).getLsbD i.val) ++ BitVec.ofBool ((f 2).getLsbD i.val) ++ BitVec.ofBool ((f 1).getLsbD i.val) ++ BitVec.ofBool ((f 0).getLsbD i.val)

theorem cells_packCells (f : Fin 16 → BitVec 8) : cells (packCells f) = f := by
  funext c
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [cells, ReactCost.cellOf_getLsbD _ _ ⟨i,hi⟩]
  simp only [packCells, get_ofFn]
  rcases c with ⟨c,hc⟩
  have h : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofBool]; simp)

theorem packCells_cells (s : State) : packCells (cells s) = s := by
  apply ReactCost.state_eq_cells
  intro c hc
  exact congrFun (cells_packCells (cells s)) ⟨c,hc⟩

theorem cell_enumeration :
    ((assignments bytes 16).map packCells).Perm stateEnumeration :=
  mapped_enumeration bytes bytes_nodup bytes_complete packCells cells cells_packCells packCells_cells


noncomputable def reactCount (a b : State) : Nat :=
  stateEnumeration.countP fun x => xorState (react (xorState x a)) (react x) == b

theorem react_exact (a b : State) : reactCount a b =
    (List.ofFn fun i : Fin 16 => bytes.countP
      (ReactCost.cellFollows (cells a i) (cells b i))).prod := by
  unfold reactCount
  rw [← cell_enumeration.countP_eq, List.countP_map]
  rw [← assignment_count bytes 16]
  apply List.countP_congr
  intro f _
  simp only [Function.comp_apply, accepts_iff, beq_iff_eq, ReactCost.react_follows_iff]
  constructor
  · intro h i
    have e := h i.val i.isLt
    change ReactCost.cellFollows (cells a i) (cells b i) (cells (packCells f) i) = true at e
    rwa [cells_packCells] at e
  · intro h c hc
    have e := h ⟨c,hc⟩
    rw [← cells_packCells f] at e
    exact e


theorem byte_count_eq (a b : BitVec 8) : bytes.countP (ReactCost.cellFollows a b) =
    ReactCost.cellCount a b := by
  have h : bytes = (List.range 256).map (BitVec.ofNat 8) := by native_decide
  rw [h, List.countP_map, List.countP_eq_length_filter]
  rfl

theorem react_cell_count_exact (a b : State) : reactCount a b =
    (List.ofFn fun i : Fin 16 => ReactCost.cellCount (cells a i) (cells b i)).prod := by
  simp only [react_exact, byte_count_eq]

theorem prod_le (n : Nat) (f g : Fin n → Nat)
    (h : ∀ i, f i ≤ g i) : (List.ofFn f).prod ≤ (List.ofFn g).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact Nat.mul_le_mul (h 0) (ih _ _ (fun i => h i.succ))

theorem react_exact_bound (a b : State) : reactCount a b ≤
    (List.ofFn fun i : Fin 16 => if cells a i = 0 then 256 else 56).prod := by
  rw [react_cell_count_exact]
  apply prod_le
  intro i
  by_cases h : cells a i = 0
  · rw [ite_eq_left h, ← byte_count_eq]
    exact Nat.le_trans List.countP_le_length (by simp [bytes] : bytes.length ≤ 256)
  · rw [ite_eq_right h]
    exact ReactCost.cell_count _ _ h

/-! Count Hunt using the bijective fixed-bit coordinates. -/

def bools : List Bool := [false,true]

theorem bools_nodup : bools.Nodup := by decide
theorem bools_complete (b : Bool) : b ∈ bools := by cases b <;> decide

def bits (s : State) : Fin 128 → Bool := fun i => (pack s).getLsbD i.val

-- A canonical state for any 128 binary coordinates. Use a recursively built
-- bit vector, rather than enumerating the astronomical state space.
def buildBits : (n : Nat) → (Fin n → Bool) → BitVec n
  | 0, _ => 0
  | n+1, f => buildBits n (fun i => f i.succ) ++ BitVec.ofBool (f 0)

theorem buildBits_get (n : Nat) (f : Fin n → Bool) (i : Fin n) :
    (buildBits n f).getLsbD i.val = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [buildBits, BitVec.getLsbD_append, BitVec.getLsbD_ofBool]; simp
    · simp only [buildBits, BitVec.getLsbD_append, Fin.val_succ]
      have h : ¬ j.val + 1 < 1 := by omega
      rw [ite_eq_right h]
      simpa using ih (fun i => f i.succ) j

def packBits (f : Fin 128 → Bool) : State := unpack (buildBits 128 f)

theorem bits_packBits (f : Fin 128 → Bool) : bits (packBits f) = f := by
  funext i
  simp only [bits, packBits, pack_unpack, buildBits_get]

theorem packBits_bits (s : State) : packBits (bits s) = s := by
  unfold packBits
  have e : buildBits 128 (bits s) = pack s := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact buildBits_get 128 (bits s) ⟨i,hi⟩
  rw [e, unpack_pack]

theorem bit_enumeration :
    ((assignments bools 128).map packBits).Perm stateEnumeration :=
  mapped_enumeration bools bools_nodup bools_complete packBits bits bits_packBits packBits_bits

theorem pack_and (a b : State) :
    pack a &&& pack b = pack (Vector.ofFn fun i => a.get i &&& b.get i) := by
  have h (i : Nat) : row (Vector.ofFn fun j => a.get j &&& b.get j) i =
      row a i &&& row b i := by
    simp [row, Vector.getD, Nat.mod_lt i (by decide : 0 < 8), Vector.get]
  simp only [pack, h]
  generalize row a 0 = a0
  generalize row a 1 = a1
  generalize row a 2 = a2
  generalize row a 3 = a3
  generalize row a 4 = a4
  generalize row a 5 = a5
  generalize row a 6 = a6
  generalize row a 7 = a7
  generalize row b 0 = b0
  generalize row b 1 = b1
  generalize row b 2 = b2
  generalize row b 3 = b3
  generalize row b 4 = b4
  generalize row b 5 = b5
  generalize row b 6 = b6
  generalize row b 7 = b7
  bv_decide

theorem fixed_pack (t : Step) (s : State) :
    HuntCost.Fixed t s ↔ pack s &&& pack (HuntCost.fixedBits t) = pack (HuntCost.fixedVals t) := by
  rw [pack_and]
  constructor
  · intro h
    apply congrArg pack
    rw [HuntCost.state_eq_rows]
    simpa [HuntCost.Fixed, row, Vector.getD, Vector.get] using h
  · intro h
    have h' := congrArg unpack h
    rw [unpack_pack, unpack_pack, HuntCost.state_eq_rows] at h'
    simpa [HuntCost.Fixed, row, Vector.getD, Vector.get] using h'

theorem fixed_coordinate_iff (t : Step) (s : State) :
    HuntCost.Fixed t s ↔ ∀ i : Fin 128,
      (bits s i && bits (HuntCost.fixedBits t) i) = bits (HuntCost.fixedVals t) i := by
  rw [fixed_pack]
  constructor
  · intro h i
    simpa [bits, BitVec.getLsbD_and] using congrArg (fun w : BitVec 128 => w.getLsbD i.val) h
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa [bits, BitVec.getLsbD_and] using h ⟨i,hi⟩

def fixedPredicate (t : Step) (i : Fin 128) (x : Bool) : Bool :=
  (x && bits (HuntCost.fixedBits t) i) == bits (HuntCost.fixedVals t) i

noncomputable def huntCount (t : Step) : Nat :=
  stateEnumeration.countP (fun x => xorState (hunt (xorState x t.b)) (hunt x) == t.c)

theorem coords_enumeration (t : Step) :
    (stateEnumeration.map (HuntCost.coords t)).Perm stateEnumeration := by
  have hn : (stateEnumeration.map (HuntCost.coords t)).Nodup := List.Pairwise.map _
    (fun a b h e => h (by simpa [HuntCost.coords_inv] using congrArg (HuntCost.coordsInv t) e))
    stateEnumeration_nodup
  apply (List.perm_ext_iff_of_nodup hn stateEnumeration_nodup).2
  intro x
  exact ⟨fun _ => stateEnumeration_complete x, fun _ => List.mem_map.mpr
    ⟨HuntCost.coordsInv t x, stateEnumeration_complete _, HuntCost.inv_coords t x⟩⟩

theorem hunt_exact_product (t : Step) (hv : Valid t) : huntCount t =
    (List.ofFn fun i : Fin 128 => bools.countP (fixedPredicate t i)).prod := by
  classical
  unfold huntCount
  have h : stateEnumeration.countP (fun x => xorState (hunt (xorState x t.b)) (hunt x) == t.c) =
      (stateEnumeration.map (HuntCost.coords t)).countP (fun s => decide (HuntCost.Fixed t s)) := by
    rw [List.countP_map]
    apply List.countP_congr
    intro x _
    simp only [Function.comp_apply, beq_iff_eq, decide_eq_true_eq]
    exact HuntCost.follows_iff t hv x
  rw [h, (coords_enumeration t).countP_eq, ← bit_enumeration.countP_eq, List.countP_map,
    ← assignment_count bools 128]
  apply List.countP_congr
  intro f _
  simp only [Function.comp_apply, decide_eq_true_eq, accepts_iff, fixedPredicate, beq_iff_eq]
  rw [fixed_coordinate_iff]
  simp only [bits_packBits]

theorem fixed_predicate_count (t : Step) (hv : Valid t) (i : Fin 128) :
    bools.countP (fixedPredicate t i) =
      if bits (HuntCost.fixedBits t) i then 1 else 2 := by
  have h := (fixed_coordinate_iff t (HuntCost.fixedVals t)).1 (HuntCost.fixed_consistent t hv) i
  unfold fixedPredicate
  generalize bits (HuntCost.fixedBits t) i = a at *
  generalize bits (HuntCost.fixedVals t) i = b at *
  cases a <;> cases b <;> simp_all [bools]

theorem hunt_exact (t : Step) (hv : Valid t) : huntCount t =
    (List.ofFn fun i : Fin 128 => if bits (HuntCost.fixedBits t) i then 1 else 2).prod := by
  simp only [hunt_exact_product t hv, fixed_predicate_count t hv]


/-- Count bits of a packed word without executing a state enumeration. -/
def popBits (w : BitVec n) : Nat := (List.range n).countP w.getLsbD

theorem popBits_append (a : BitVec n) (b : BitVec m) :
    popBits (a ++ b) = popBits a + popBits b := by
  unfold popBits
  have hr : List.range (n + m) = List.range m ++ (List.range n).map (fun x => m + x) := by
    rw [Nat.add_comm, List.range_add]
  rw [hr, List.countP_append, List.countP_map]
  have lo : (List.range m).countP (a ++ b).getLsbD = (List.range m).countP b.getLsbD := by
    apply List.countP_congr
    intro i hi
    simp only [BitVec.getLsbD_append, List.mem_range.mp hi, ↓reduceIte]
  have hi : (List.range n).countP ((a ++ b).getLsbD ∘ fun x => m + x) =
      (List.range n).countP a.getLsbD := by
    apply List.countP_congr
    intro i _
    simp only [Function.comp_apply, BitVec.getLsbD_append]
    have h : ¬ m + i < m := by omega
    simp [h]
  rw [lo, hi, Nat.add_comm]

theorem popBits_word (w : Word) : popBits w = pop w := by
  rw [popBits, List.countP_eq_length_filter, pop]

theorem popBits_pack (s : State) : popBits (pack s) =
    pop (row s 0) + pop (row s 1) + pop (row s 2) + pop (row s 3) +
    pop (row s 4) + pop (row s 5) + pop (row s 6) + pop (row s 7) := by
  simp only [pack, popBits_append, popBits_word]
  omega

theorem ofFn_bits (w : BitVec n) :
    (List.ofFn fun i : Fin n => w.getLsbD i.val) = (List.range n).map w.getLsbD := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]

theorem count_fixed_bits (t : Step) :
    (List.ofFn (bits (HuntCost.fixedBits t))).countP id = huntWeight t := by
  unfold bits
  rw [ofFn_bits, List.countP_map]
  change popBits (pack (HuntCost.fixedBits t)) = huntWeight t
  rw [popBits_pack, ← HuntCost.fixed_count]
  rfl

theorem fixed_product (l : List Bool) :
    (l.map fun b => if b then 1 else 2).prod = 2^(l.length - l.countP id) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have le : l.countP id ≤ l.length := List.countP_le_length
    cases b <;> simp only [List.map_cons, List.prod_cons, List.length_cons,
      List.countP_cons, id_eq, Bool.false_eq_true, ↓reduceIte,
      ih, Nat.one_mul, Nat.add_zero]
    · rw [show l.length + 1 - l.countP id = (l.length - l.countP id) + 1 by omega,
          Nat.pow_succ, Nat.mul_comm]
    · congr 1
      omega

theorem hunt_exact_power (t : Step) (hv : Valid t) : huntCount t =
    2^(128 - huntWeight t) := by
  rw [hunt_exact t hv]
  change (List.ofFn ((fun b : Bool => if b then 1 else 2) ∘ bits (HuntCost.fixedBits t))).prod = _
  rw [← List.map_ofFn, fixed_product]
  simp only [List.length_ofFn, count_fixed_bits]


theorem cell_active_count (a : State) :
    (List.ofFn fun i : Fin 16 => decide (cells a i ≠ 0)).countP id =
      pop (activeCells a) := by
  have h : (List.ofFn fun i : Fin 16 => decide (cells a i ≠ 0)) =
      (List.ofFn fun i : Fin 16 => (activeCells a).getLsbD i.val) := by
    apply congrArg List.ofFn
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (ReactCost.active_iff a i.val).symm
  rw [h, ofFn_bits, List.countP_map]
  change popBits (activeCells a) = _
  exact popBits_word _

theorem chosen_product (l : List Bool) (a b : Nat) :
    (l.map fun e => if e then a else b).prod =
      a^(l.countP id) * b^(l.length - l.countP id) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have le : l.countP id ≤ l.length := List.countP_le_length
    cases e <;> simp only [List.map_cons, List.prod_cons, List.length_cons,
      List.countP_cons, id_eq, Bool.false_eq_true, ↓reduceIte, ih]
    · rw [Nat.add_zero,
        show l.length + 1 - l.countP id = (l.length - l.countP id) + 1 by omega, Nat.pow_succ]
      ac_rfl
    · rw [show l.length + 1 - (l.countP id + 1) = l.length - l.countP id by omega, Nat.pow_succ]
      ac_rfl

theorem react_power_bound (a b : State) : reactCount a b ≤
    56^(pop (activeCells a)) * 256^(16 - pop (activeCells a)) := by
  apply Nat.le_trans (react_exact_bound a b)
  have eq : (List.ofFn fun i : Fin 16 => if cells a i = 0 then 256 else 56) =
      ((List.ofFn fun i : Fin 16 => decide (cells a i ≠ 0)).map fun e => if e then 56 else 256) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    by_cases h : cells a i = 0 <;> simp [h]
  rw [eq, chosen_product, cell_active_count, List.length_ofFn]
  exact Nat.le_refl _


/-- Inclusion of Boolean events implies the corresponding count bound. -/
theorem count_mono (xs : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) : xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases p_eq : p x <;> cases q_eq : q x <;> simp_all <;> omega

theorem bijection_enumeration (f g : State → State)
    (inj : ∀ x y, f x = f y → x = y) (right : ∀ x, f (g x) = x) :
    (stateEnumeration.map f).Perm stateEnumeration := by
  have hn : (stateEnumeration.map f).Nodup := List.Pairwise.map _
    (fun a b h e => h (inj a b e)) stateEnumeration_nodup
  apply (List.perm_ext_iff_of_nodup hn stateEnumeration_nodup).2
  intro x
  exact ⟨fun _ => stateEnumeration_complete x, fun _ => List.mem_map.mpr
    ⟨g x, stateEnumeration_complete _, right x⟩⟩

noncomputable def traceCount (r n : Nat) (a : State) (ts : List Step) : Nat :=
  stateEnumeration.countP fun s => key (realTrail r n s a) == key ts

theorem finRange_vals (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem_finRange]

theorem trace_count_eq (r n : Nat) (a : State) (w : BitVec 128) :
    traceCount r n a (realTrail r n (unpack w) a) = trailCount r n a w := by
  unfold traceCount trailCount stateEnumeration inputs trialKey
  rw [List.countP_map, ← finRange_vals (2^128), List.countP_map]
  rfl

set_option maxHeartbeats 400000 in
/-- Each complete trace population is contained in the population for
    every one of its React and Hunt steps. Bijections preserve the
    uniform population, so this bound needs no independence assumption.
    In particular it remains true for an arbitrarily long trace. -/
theorem trace_local_bounds (r n : Nat) (a : State) (ts : List Step)
    (t : Step) (ht : t ∈ ts) :
    traceCount r n a ts ≤ reactCount t.a t.b ∧ traceCount r n a ts ≤ huntCount t := by
  induction n generalizing r a ts with
  | zero =>
    have hz : traceCount r 0 a ts = 0 := by
      unfold traceCount
      apply List.countP_eq_zero.mpr
      intro s _ e
      have h := key_injective (beq_iff_eq.mp e)
      simp only [realTrail] at h
      rw [← h] at ht
      simp at ht
    simp [hz]
  | succ n ih =>
    cases ts with
    | nil => simp at ht
    | cons u us =>
      rcases List.mem_cons.mp ht with rfl | hmem
      · constructor
        · unfold traceCount reactCount
          refine count_mono stateEnumeration _ _ ?_
          intro x h
          have e := key_injective (beq_iff_eq.mp h)
          simp only [realTrail] at e
          have hu := (List.cons.inj e).1
          have ha : a = t.a := congrArg Step.a hu
          have hb : xorState (react (xorState x a)) (react x) = t.b := congrArg Step.b hu
          apply beq_iff_eq.mpr
          rw [← ha]
          exact hb
        · unfold traceCount huntCount
          rw [← (bijection_enumeration react reactInv react_injective react_reactInv).countP_eq
            (fun x => xorState (hunt (xorState x t.b)) (hunt x) == t.c),
            List.countP_map]
          refine count_mono stateEnumeration _ _ ?_
          intro x h
          have e := key_injective (beq_iff_eq.mp h)
          simp only [realTrail] at e
          have hu := (List.cons.inj e).1
          have hb : xorState (react (xorState x a)) (react x) = t.b := congrArg Step.b hu
          have hc : xorState (hunt (react (xorState x a))) (hunt (react x)) = t.c := congrArg Step.c hu
          apply beq_iff_eq.mpr
          change xorState (hunt (xorState (react x) t.b)) (hunt (react x)) = t.c
          rw [← hb, xorState_cancel]
          exact hc
      · have hle : traceCount r (n+1) a (u::us) ≤ traceCount (r+1) n (lin r u.c) us := by
          unfold traceCount
          rw [← (bijection_enumeration (round r) (roundInv r) (round_injective r) (round_roundInv r)).countP_eq
            (fun x => key (realTrail (r+1) n x (lin r u.c)) == key us),
            List.countP_map]
          refine count_mono stateEnumeration _ _ ?_
          intro x h
          have e := key_injective (beq_iff_eq.mp h)
          simp only [realTrail] at e
          have hu := (List.cons.inj e).1
          have htail := (List.cons.inj e).2
          apply beq_iff_eq.mpr
          rw [hu] at htail
          exact congrArg key htail
        have e := ih (r+1) (lin r u.c) us hmem
        exact ⟨Nat.le_trans hle e.1, Nat.le_trans hle e.2⟩


theorem realTrail_member_valid (r n : Nat) (s a : State) (t : Step)
    (ht : t ∈ realTrail r n s a) : Valid t := by
  induction n generalizing r s a with
  | zero => simp [realTrail] at ht
  | succ n ih =>
    rw [realTrail] at ht
    rcases List.mem_cons.mp ht with he | ht
    · subst t
      exact (real_step r s a).1
    · exact ih _ _ _ ht

/-- A literal upper bound for any realized PH-32 trail, valid at every
    one of its steps. This takes the smaller local bound, never their
    product. Both counts use the same 2^128 denominator. -/
theorem realized_trail_local_bounds (r n : Nat) (a : State) (w : BitVec 128)
    (t : Step) (ht : t ∈ realTrail r n (unpack w) a) :
    trailCount r n a w ≤
      56^(pop (activeCells t.a)) * 256^(16 - pop (activeCells t.a)) ∧
    trailCount r n a w ≤ 2^(128-huntWeight t) := by
  have h := trace_local_bounds r n a _ t ht
  rw [trace_count_eq] at h
  rw [hunt_exact_power t (realTrail_member_valid r n (unpack w) a t ht)] at h
  exact ⟨Nat.le_trans h.1 (react_power_bound t.a t.b), h.2⟩


/-! ## An actual differential hull bound for one round

The four unchanged Hunt rows constrain every intermediate trail reaching
the endpoint. Count only those four bits per React cell, allowing all
other differences. This is a (weak) genuine bound on the entire hull. -/

def projectedCellFollows (a b v : BitVec 8) : Bool :=
  ((kappa (v ^^^ a) ^^^ kappa v) &&& 0x4d) == (b &&& 0x4d)

def projectedCellCount (a b : BitVec 8) : Nat :=
  bytes.countP (projectedCellFollows a b)

theorem projected_cell_bound (a b : BitVec 8) (ha : a ≠ 0) :
    projectedCellCount a b ≤ 144 := by
  have h := ReactCost.all_bytes (fun a => (List.range 256).all fun n =>
    let b := BitVec.ofNat 8 n
    (b &&& 0x4d != b) || a == 0 || decide (projectedCellCount a b ≤ 144))
    (by native_decide) a
  have hb := ReactCost.all_bytes (fun b =>
    (b &&& 0x4d != b) || a == 0 || decide (projectedCellCount a b ≤ 144)) h (b &&& 0x4d)
  have idem : (b &&& 0x4d) &&& 0x4d = b &&& 0x4d := by bv_decide
  have he : projectedCellCount a (b &&& 0x4d) = projectedCellCount a b := by
    unfold projectedCellCount
    apply List.countP_congr
    intro x _
    simp only [projectedCellFollows, idem]
  rw [he, idem] at hb
  have h2 : a = 0 ∨ projectedCellCount a b ≤ 144 := by simpa using hb
  exact h2.resolve_left ha

theorem protected_cell (t : Step) (hv : Valid t) (i : Fin 16) :
    cells t.b i &&& 0x4d = cells t.c i &&& 0x4d := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, cells, ReactCost.cellOf_getLsbD _ _ ⟨j,hj⟩]
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have a0 := congrArg (fun (w : Word) => w.getLsbD i.val) hv.keep0
  have a2 := congrArg (fun (w : Word) => w.getLsbD i.val) hv.keep2
  have a3 := congrArg (fun (w : Word) => w.getLsbD i.val) hv.keep3
  have a6 := congrArg (fun (w : Word) => w.getLsbD i.val) hv.keep6
  simp [row, Vector.getD] at a0 a2 a3 a6
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Vector.get, a0, a2] <;> first | exact a3.symm | exact a6.symm

noncomputable def projectedCount (a c : State) : Nat :=
  stateEnumeration.countP fun s => accepts
    (fun i => projectedCellFollows (cells a i) (cells c i)) (cells s)

theorem projected_count_exact (a c : State) :
    projectedCount a c = (List.ofFn fun i : Fin 16 =>
      projectedCellCount (cells a i) (cells c i)).prod := by
  unfold projectedCount projectedCellCount
  rw [← cell_enumeration.countP_eq, List.countP_map, ← assignment_count bytes 16]
  apply List.countP_congr
  intro f _
  simp [Function.comp_apply, cells_packCells]

theorem projected_count_bound (a c : State) : projectedCount a c ≤
    144^(pop (activeCells a)) * 256^(16 - pop (activeCells a)) := by
  rw [projected_count_exact]
  have h := prod_le 16 (fun i => projectedCellCount (cells a i) (cells c i))
      (fun i => if cells a i = 0 then 256 else 144) (by
    intro i
    by_cases he : cells a i = 0
    · rw [ite_eq_left he]
      exact Nat.le_trans List.countP_le_length (by simp [bytes])
    · rw [ite_eq_right he]
      exact projected_cell_bound _ _ he)
  have eq : (List.ofFn fun i : Fin 16 => if cells a i = 0 then 256 else 144) =
      ((List.ofFn fun i : Fin 16 => decide (cells a i ≠ 0)).map fun e => if e then 144 else 256) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    by_cases he : cells a i = 0 <;> simp [he]
  rw [eq, chosen_product, cell_active_count, List.length_ofFn] at h
  exact h

theorem lin_injective (r : Nat) (a b : State) (h : lin r a = lin r b) : a = b :=
  leakStep_injective r _ _ (spreadStep_injective r _ _ h)

noncomputable def roundDifferentialCount (r : Nat) (a c : State) : Nat :=
  stateEnumeration.countP fun s => xorState (round r (xorState s a)) (round r s) == c

/-- Bound an actual endpoint differential of a full round, summed over
    every realized intermediate difference. No trail independence. -/
theorem one_round_hull_bound (r : Nat) (a c : State) :
    roundDifferentialCount r a (lin r c) ≤
    144^(pop (activeCells a)) * 256^(16 - pop (activeCells a)) := by
  apply Nat.le_trans _ (projected_count_bound a c)
  unfold roundDifferentialCount projectedCount
  refine count_mono stateEnumeration _ _ ?_
  intro s h
  have eq := beq_iff_eq.mp h
  have hr := (real_step r s a).2
  have de : (realStep s a).c = c := by
    apply lin_injective r
    rw [hr, xor_comm (round r s) (lin r (realStep s a).c),
      xor_comm (xorState (lin r (realStep s a).c) (round r s)) (round r s),
      xorState_cancel] at eq
    exact eq
  apply (accepts_iff _ _).2
  intro i
  have hp := protected_cell (realStep s a) (real_step r s a).1 i
  rw [de] at hp
  change (cellOf (xorState (react (xorState s a)) (react s)) i.val &&& 0x4d) =
      cells c i &&& 0x4d at hp
  rw [ReactCost.cellOf_xor, react_cell _ _ i.isLt, react_cell _ _ i.isLt, ReactCost.cellOf_xor] at hp
  exact beq_iff_eq.mpr hp


theorem one_round_any_hull_bound (r : Nat) (a b : State) :
    roundDifferentialCount r a b ≤
    144^(pop (activeCells a)) * 256^(16 - pop (activeCells a)) := by
  have e : lin r (leakInv r (spreadInv r b)) = b := by
    simp [lin, leakStep_leakInv, spreadStep_spreadInv]
  simpa only [e] using one_round_hull_bound r a (leakInv r (spreadInv r b))

end PheroHash.Security.LocalCounts
