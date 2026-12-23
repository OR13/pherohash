import PheroHash.Security.PH256React
import PheroHash.Security.LinearLocal

/-!
# Exact PH-256 local signed React correlations

The signed Walsh numerator over the actual 1024-bit state space is a
product of 64 independent sixteen-chemical cell numerators. The state
enumeration is symbolic; no (2^1024) iteration is executed. These are
single-layer results, not bounds on multi-round hulls or conditioned
input distributions.
-/
namespace PheroHash.Security.PH256Linear

open PheroHash.General
open PheroHash.Security.PH256React
open PheroHash.Security.LocalCounts
open PheroHash.Security.LinearComposition
open PheroHash.Security.LinearLocal (xorList sign_xor sign_xorList map_prod_ofFn
  prod_ofFn_mul xor_ofFn_pair assignment_sum product)

/-- Binary inner product of two sixteen-chemical cells. -/
def dotCell (x a : Chemical) : Bool :=
  xorList (List.ofFn fun i => x i && a i)

/-- Binary inner product in the actual 64 cells and sixteen rows. -/
def dotState (x a : S) : Bool :=
  xorList (List.ofFn fun i => dotCell (cellView x i) (cellView a i))

def stateSign (a x : S) : Int := boolSign (dotState x a)
def cellSign (a x : Chemical) : Int := boolSign (dotCell x a)

def cellWalsh (a b : Chemical) : Int :=
  walsh cellInputs cellSign PheroHash.General.kappa a b

noncomputable def reactWalsh (a b : S) : Int :=
  walsh stateInputs stateSign PheroHash.General.react a b

theorem cells_react (s : S) (i : Fin 64) :
    cellView (PheroHash.General.react s) i = PheroHash.General.kappa (cellView s i) := rfl

theorem cellWalsh_phase (a b : Chemical) :
    cellWalsh a b =
      sumOver cellInputs (fun x => boolSign (dotCell x a ^^ dotCell (PheroHash.General.kappa x) b)) := by
  unfold cellWalsh walsh
  apply sum_congr
  intro x _
  exact (sign_xor _ _).symm

/-- The actual PH-256 React Walsh numerator factorizes exactly, with
denominator 2^1024 for normalized correlation. -/
theorem react_exact (a b : S) :
    reactWalsh a b =
      (List.ofFn fun i : Fin 64 => cellWalsh (cellView a i) (cellView b i)).prod := by
  unfold reactWalsh walsh stateInputs
  rw [sum_map]
  simp only [cellWalsh_phase]
  rw [← assignment_sum cellInputs 64]
  apply sum_congr
  intro f _
  unfold stateSign dotState
  rw [sign_xorList, sign_xorList, map_prod_ofFn, map_prod_ofFn, prod_ofFn_mul]
  unfold product
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  rw [cells_react, cell_state, ← sign_xor]

/-! ## An analytical nontrivial cell bound, without a full 16-bit LAT

A nonzero output mask selects at least one cubic monomial of κ. Its
three indices have cyclic offsets (1,3,4), unique to that output.
The corresponding third derivative of the masked phase is 1. Summing
over an eight-point toggle cube therefore gives an odd number of minus
signs and absolute signed sum at most six. Every toggle permutes the
uniform cell enumeration. Averaging this exact bound yields |C| ≤ 3/4.
-/

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

def cubeParity (f : Chemical → Bool) : List (Fin 16) → Chemical → Bool
  | [], x => f x
  | j :: js, x => cubeParity f js x ^^ cubeParity f js (toggle j x)

def cubeSum (f : Chemical → Bool) : List (Fin 16) → Chemical → Int
  | [], x => boolSign (f x)
  | j :: js, x => cubeSum f js x + cubeSum f js (toggle j x)

theorem next_eq_next_iff (i : Fin 16) (a b : Nat) :
    next i a = next i b ↔ a % 16 = b % 16 := by
  constructor
  · intro h
    have k := congrArg Fin.val h
    simp [next, Fin.ofNat] at k
    omega
  · intro h
    apply Fin.ext
    simp [next, Fin.ofNat]
    omega

theorem next_period (i : Fin 16) (a : Nat) : next i a = next i (a % 16) :=
  (next_eq_next_iff _ _ _).mpr (by omega)

def cubeIndices (i : Fin 16) : List (Fin 16) := [next i 1, next i 3, next i 4]

/-- Third derivative of a single output bit of κ along the three
indices of output i's cubic term. All other outputs have even parity
over that cube. This is a check of 16 relative offsets, not a LAT search. -/
theorem kappa_cube (i r : Fin 16) (x : Chemical) :
    cubeParity (fun y => PheroHash.General.kappa y r) (cubeIndices i) x = (r == i) := by
  have er : r = next i (offset i r) := (next_offset i r).symm
  have hd : offset i r < 16 := by unfold offset; omega
  generalize offset i r = d at er hd
  subst r
  have ni : next i 0 = i := by apply Fin.ext; simp [next, Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
  have hbeq : (next i d == i) = (d % 16 == 0) := by
    calc
      _ = (next i d == next i 0) := congrArg (fun z => next i d == z) ni.symm
      _ = _ := by apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, next_eq_next_iff]
  rw [hbeq]
  have q : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [cubeParity, cubeIndices, PheroHash.General.kappa, ← next_eq, next_next,
      Nat.reduceAdd, toggle, next_eq_next_iff, Nat.reduceMod, ↓reduceIte]; simp; try bv_decide)

theorem cubeParity_xor (f g : Chemical → Bool) (js : List (Fin 16)) (x : Chemical) :
    cubeParity (fun y => f y ^^ g y) js x =
      (cubeParity f js x ^^ cubeParity g js x) := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih => simp only [cubeParity, ih]; ac_rfl

theorem cubeParity_and (f : Chemical → Bool) (js : List (Fin 16)) (x : Chemical) (b : Bool) :
    cubeParity (fun y => f y && b) js x = (cubeParity f js x && b) := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    simp only [cubeParity, ih]
    cases b <;> simp

theorem cubeParity_ofFn (n : Nat) (f : Fin n → Chemical → Bool)
    (js : List (Fin 16)) (x : Chemical) :
    cubeParity (fun y => xorList (List.ofFn fun r => f r y)) js x =
      xorList (List.ofFn fun r => cubeParity (f r) js x) := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    simp only [cubeParity, ih, xor_ofFn_pair]

theorem coord_cube (i r : Fin 16) (x : Chemical) :
    cubeParity (fun y => y r) (cubeIndices i) x = false := by
  by_cases h1 : r = next i 1 <;> by_cases h3 : r = next i 3 <;>
    by_cases h4 : r = next i 4 <;>
    simp [cubeParity, cubeIndices, toggle, h1, h3, h4, next_eq_next_iff] <;> bv_decide

theorem xorList_false (n : Nat) :
    xorList (List.ofFn fun (_ : Fin n) => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.ofFn_succ, xorList, List.foldr_cons, Bool.false_xor] using ih

theorem xorList_one (n : Nat) (i : Fin n) (b : Fin n → Bool) :
    xorList (List.ofFn fun r => (r == i) && b r) = b i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [List.ofFn_succ, beq_self_eq_true, Bool.true_and, xorList, List.foldr_cons]
      have e : (List.ofFn fun r : Fin n => (r.succ == (0 : Fin (n+1))) && b r.succ) =
          (List.ofFn fun (_ : Fin n) => false) := by
        apply congrArg List.ofFn
        funext r
        rw [beq_false_of_ne (Fin.succ_ne_zero r), Bool.false_and]
      rw [e]
      have k := xorList_false n
      unfold xorList at k
      rw [k, Bool.xor_false]
    · simp only [List.ofFn_succ, xorList, List.foldr_cons]
      have e : (List.ofFn fun r : Fin n => (r.succ == j.succ) && b r.succ) =
          (List.ofFn fun r : Fin n => (r == j) && b r.succ) := by
        apply congrArg List.ofFn
        funext r
        have e' : (r.succ == j.succ) = (r == j) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, Fin.succ_inj]
        rw [e']
      rw [e]
      have k := ih j (fun r => b r.succ)
      unfold xorList at k
      rw [k, beq_false_of_ne (Ne.symm (Fin.succ_ne_zero j)), Bool.false_and, Bool.false_xor]

def phase (a b : Chemical) (x : Chemical) : Bool :=
  dotCell x a ^^ dotCell (PheroHash.General.kappa x) b

theorem phase_cube (a b : Chemical) (i : Fin 16) (x : Chemical) :
    cubeParity (phase a b) (cubeIndices i) x = b i := by
  unfold phase dotCell
  rw [cubeParity_xor, cubeParity_ofFn, cubeParity_ofFn]
  simp only [cubeParity_and, coord_cube, Bool.false_and, kappa_cube]
  rw [xorList_false, Bool.false_xor, xorList_one]

theorem sign_odd_cube_bound (f : Chemical → Bool) (i : Fin 16) (x : Chemical)
    (h : cubeParity f (cubeIndices i) x = true) :
    -6 ≤ cubeSum f (cubeIndices i) x ∧ cubeSum f (cubeIndices i) x ≤ 6 := by
  simp only [cubeParity, cubeSum, cubeIndices] at *
  generalize f x = v0 at *
  generalize f (toggle (next i 4) x) = v1 at *
  generalize f (toggle (next i 3) x) = v2 at *
  generalize f (toggle (next i 4) (toggle (next i 3) x)) = v3 at *
  generalize f (toggle (next i 1) x) = v4 at *
  generalize f (toggle (next i 4) (toggle (next i 1) x)) = v5 at *
  generalize f (toggle (next i 3) (toggle (next i 1) x)) = v6 at *
  generalize f (toggle (next i 4) (toggle (next i 3) (toggle (next i 1) x))) = v7 at *
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;>
    cases v4 <;> cases v5 <;> cases v6 <;> cases v7 <;> simp_all [boolSign]

theorem cubeSum_average (f : Chemical → Bool) (js : List (Fin 16)) :
    sumOver cellInputs (cubeSum f js) =
      (2 : Int)^js.length * sumOver cellInputs (fun x => boolSign (f x)) := by
  induction js with
  | nil => simp [cubeSum]
  | cons j js ih =>
    simp only [cubeSum, sum_add, List.length_cons, Int.pow_succ]
    have e := sum_perm (toggle_enumeration j) (cubeSum f js)
    rw [sum_map] at e
    rw [e, ih, ← Int.add_mul]
    congr 1
    omega

theorem sum_interval (xs : List α) (f : α → Int) (lo hi : Int)
    (h : ∀ x ∈ xs, lo ≤ f x ∧ f x ≤ hi) :
    (xs.length : Int) * lo ≤ sumOver xs f ∧ sumOver xs f ≤ (xs.length : Int) * hi := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    simp only [sum_cons, List.length_cons, Int.natCast_succ, Int.add_mul]
    omega

/-- For any nonzero output mask, actual κ16 signed correlation has
absolute value at most 3/4. This conservative bound proves a nontrivial
fact without enumerating all 2^32 mask pairs. -/
theorem cell_three_quarter (a b : Chemical) (hb : ∃ i, b i = true) :
    (cellWalsh a b).natAbs ≤ 49152 := by
  obtain ⟨i,hi⟩ := hb
  have h := sum_interval cellInputs (cubeSum (phase a b) (cubeIndices i)) (-6) 6
    (fun x _ => sign_odd_cube_bound _ _ _ (by rw [phase_cube, hi]))
  rw [cubeSum_average, cellInputs_length] at h
  change (65536 : Int) * (-6) ≤ 8 * sumOver cellInputs (fun x => boolSign (phase a b x)) ∧
    8 * sumOver cellInputs (fun x => boolSign (phase a b x)) ≤ 65536 * 6 at h
  rw [cellWalsh_phase]
  change (sumOver cellInputs (fun x => boolSign (phase a b x))).natAbs ≤ 49152
  omega

theorem dotCell_toggle (x a : Chemical) (j : Fin 16) :
    dotCell (toggle j x) a = (dotCell x a ^^ a j) := by
  unfold dotCell
  rw [← xorList_one 16 j a, xor_ofFn_pair]
  apply congrArg xorList
  apply congrArg List.ofFn
  funext r
  by_cases h : r = j
  · subst r
    simp only [toggle, ↓reduceIte, beq_self_eq_true, Bool.true_and]
    bv_decide
  · have he : (r == j) = false := beq_false_of_ne h
    simp [toggle,h,he]

theorem dotCell_zero_mask (x a : Chemical) (h : ∀ i, a i = false) : dotCell x a = false := by
  unfold dotCell
  simp only [h, Bool.and_false]
  exact xorList_false 16

theorem cell_zero_out (a b : Chemical) (ha : ∃ i, a i = true) (hb : ∀ i, b i = false) :
    cellWalsh a b = 0 := by
  obtain ⟨i,hi⟩ := ha
  rw [cellWalsh_phase]
  simp only [dotCell_zero_mask _ _ hb, Bool.xor_false]
  have e := sum_perm (toggle_enumeration i) (fun x => boolSign (dotCell x a))
  rw [sum_map] at e
  have z : sumOver cellInputs (fun x => boolSign (dotCell (toggle i x) a)) =
      -sumOver cellInputs (fun x => boolSign (dotCell x a)) := by
    rw [← sum_neg]
    apply sum_congr
    intro x _
    rw [dotCell_toggle, hi]
    cases dotCell x a <;> decide
  rw [z] at e
  omega

theorem cell_any_bound (a b : Chemical) : (cellWalsh a b).natAbs ≤ 65536 := by
  rw [cellWalsh_phase]
  have h := sum_interval cellInputs (fun x => boolSign (phase a b x)) (-1) 1 (by
    intro x _
    cases phase a b x <;> decide)
  rw [cellInputs_length] at h
  change (sumOver cellInputs (fun x => boolSign (phase a b x))).natAbs ≤ 65536
  omega

theorem cell_active_bound (a b : Chemical) (ha : ∃ i, a i = true) :
    (cellWalsh a b).natAbs ≤ 49152 := by
  by_cases h : ∃ i, b i = true
  · exact cell_three_quarter _ _ h
  · have hz : ∀ i, b i = false := by
      intro i
      cases e : b i
      · rfl
      · exact False.elim (h ⟨i,e⟩)
    rw [cell_zero_out _ _ ha hz]
    decide

theorem abs_prod_ofFn (n : Nat) (f : Fin n → Int) :
    (List.ofFn f).prod.natAbs = (List.ofFn fun i => (f i).natAbs).prod := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ, List.prod_cons, Int.natAbs_mul, ih]

/-- Actual whole-state React correlation has absolute value at most
(3/4)^k, where k is the number of active input cells. The integer
numerator bound is displayed without division. -/
theorem react_three_quarter (a b : S) :
    (reactWalsh a b).natAbs ≤
      49152^((List.ofFn fun i : Fin 64 => active (cellView a i)).countP id) *
      65536^(64 - (List.ofFn fun i : Fin 64 => active (cellView a i)).countP id) := by
  rw [react_exact, abs_prod_ofFn]
  have h := prod_le 64 (fun i => (cellWalsh (cellView a i) (cellView b i)).natAbs)
    (fun i => if active (cellView a i) then 49152 else 65536) (by
    intro i
    cases e : active (cellView a i)
    · simpa [e] using cell_any_bound (cellView a i) (cellView b i)
    · simpa [e] using cell_active_bound _ _ ((active_iff _).mp e))
  have eq : (List.ofFn fun i : Fin 64 => if active (cellView a i) then 49152 else 65536) =
      ((List.ofFn fun i : Fin 64 => active (cellView a i)).map fun e => if e then 49152 else 65536) := by
    rw [List.map_ofFn]
    rfl
  rw [eq, chosen_product, List.length_ofFn] at h
  exact h

/-! A stronger bound for output masks with a transition two positions apart. -/

def pairIndices (i : Fin 16) : List (Fin 16) := [next i 1, next i 2]

theorem kappa_pair (i r : Fin 16) (x : Chemical) :
    cubeParity (fun y => PheroHash.General.kappa y r) (pairIndices i) x =
      ((r == i) ^^ ((r == next i 14) && !x (next i 15))) := by
  have er : r = next i (offset i r) := (next_offset i r).symm
  have hd : offset i r < 16 := by unfold offset; omega
  generalize offset i r = d at er hd
  subst r
  have ni : next i 0 = i := by apply Fin.ext; simp [next, Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
  have hbeq (k : Nat) : (next i d == next i k) = (d % 16 == k % 16) := by
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq, next_eq_next_iff]
  have h0 : (next i d == i) = (d % 16 == 0) := by
    calc
      _ = (next i d == next i 0) := congrArg (fun z => next i d == z) ni.symm
      _ = _ := hbeq 0
  rw [h0, hbeq]
  have q : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  have e17 : next i 17 = next i 1 := (next_eq_next_iff _ _ _).mpr (by decide)
  have e18 : next i 18 = next i 2 := (next_eq_next_iff _ _ _).mpr (by decide)
  have e19 : next i 19 = next i 3 := (next_eq_next_iff _ _ _).mpr (by decide)
  rcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [cubeParity, pairIndices, PheroHash.General.kappa, ← next_eq, next_next,
       Nat.reduceAdd, toggle, next_eq_next_iff, Nat.reduceMod, ↓reduceIte];
       simp [e17,e18,e19] <;> bv_decide)

theorem coord_pair (i r : Fin 16) (x : Chemical) :
    cubeParity (fun y => y r) (pairIndices i) x = false := by
  by_cases h1 : r = next i 1 <;> by_cases h2 : r = next i 2 <;>
    simp [cubeParity, pairIndices, toggle, h1, h2, next_eq_next_iff] <;> bv_decide

theorem phase_pair (a b : Chemical) (i : Fin 16) (x : Chemical)
    (hprev : b (next i 14) = false) :
    cubeParity (phase a b) (pairIndices i) x = b i := by
  unfold phase dotCell
  rw [cubeParity_xor, cubeParity_ofFn, cubeParity_ofFn]
  simp only [cubeParity_and, coord_pair, Bool.false_and, kappa_pair, xorList_false, Bool.false_xor]
  have e : (List.ofFn fun r : Fin 16 => ((r == i) ^^ ((r == next i 14) && !x (next i 15))) && b r) =
      (List.ofFn fun r : Fin 16 => (r == i) && b r) := by
    apply congrArg List.ofFn
    funext r
    by_cases h : r = next i 14
    · subst r
      rw [hprev]
      simp
    · rw [beq_false_of_ne h]
      simp
  rw [e, xorList_one]

theorem sign_odd_pair_bound (f : Chemical → Bool) (i : Fin 16) (x : Chemical)
    (h : cubeParity f (pairIndices i) x = true) :
    -2 ≤ cubeSum f (pairIndices i) x ∧ cubeSum f (pairIndices i) x ≤ 2 := by
  simp only [cubeParity, cubeSum, pairIndices] at *
  generalize f x = v0 at *
  generalize f (toggle (next i 2) x) = v1 at *
  generalize f (toggle (next i 1) x) = v2 at *
  generalize f (toggle (next i 2) (toggle (next i 1) x)) = v3 at *
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> simp_all [boolSign]

theorem cell_half_transition (a b : Chemical) (i : Fin 16)
    (hi : b i = true) (hp : b (next i 14) = false) :
    (cellWalsh a b).natAbs ≤ 32768 := by
  have h := sum_interval cellInputs (cubeSum (phase a b) (pairIndices i)) (-2) 2
    (fun x _ => sign_odd_pair_bound _ _ _ (by rw [phase_pair _ _ _ _ hp, hi]))
  rw [cubeSum_average, cellInputs_length] at h
  change (65536 : Int) * (-2) ≤ 4 * sumOver cellInputs (fun x => boolSign (phase a b x)) ∧
    4 * sumOver cellInputs (fun x => boolSign (phase a b x)) ≤ 65536 * 2 at h
  rw [cellWalsh_phase]
  change (sumOver cellInputs (fun x => boolSign (phase a b x))).natAbs ≤ 32768
  omega

/-! ## Efficient exact checks for the three exceptional output masks

If no active output bit has an inactive predecessor two positions back,
the output mask must be constant on each parity class. Rather than a full
2^32 LAT, compute three complete LAT rows with a proved Walsh-Hadamard
recurrence, O(n 2^n) arithmetic per row.
-/

def parityMask (even odd : Bool) : Chemical := fun i =>
  if i.val % 2 = 0 then even else odd

def dotFn (n : Nat) (x a : Fin n → Bool) : Bool :=
  xorList (List.ofFn fun i => x i && a i)

def walshFn (n : Nat) (f : (Fin n → Bool) → Int) (a : Fin n → Bool) : Int :=
  sumOver (assignments bools n) fun x => boolSign (dotFn n x a) * f x

theorem assignments_bool_succ (n : Nat) :
    assignments bools (n+1) =
      (assignments bools n).map (prepend false) ++
        (assignments bools n).map (prepend true) := by
  simp [assignments, bools]

theorem dotFn_prepend (n : Nat) (x a : Fin n → Bool) (u v : Bool) :
    dotFn (n+1) (prepend u x) (prepend v a) = ((u && v) ^^ dotFn n x a) := by
  simp [dotFn, xorList, List.ofFn_succ]

theorem walshFn_prepend (n : Nat) (f : (Fin (n+1) → Bool) → Int)
    (a : Fin n → Bool) (v : Bool) :
    walshFn (n+1) f (prepend v a) =
      walshFn n (fun x => f (prepend false x)) a +
        (if v then -1 else 1) * walshFn n (fun x => f (prepend true x)) a := by
  unfold walshFn
  rw [assignments_bool_succ, sum_append, sum_map, sum_map]
  simp only [dotFn_prepend, Bool.false_and, Bool.false_xor, Bool.true_and, sign_xor]
  rw [← sum_mul_left]
  congr 1
  apply sum_congr
  intro x _
  rw [Int.mul_assoc]
  rfl

/-- Compute the entire signed Walsh spectrum in lexicographic mask order.
Each recursive branch transforms the restriction of f to one value of
the first input bit; addition and subtraction produce the two choices
of the corresponding mask bit. -/
def fastWalsh : (n : Nat) → ((Fin n → Bool) → Int) → List Int
  | 0, f => [f (fun i => i.elim0)]
  | n+1, f =>
    let lo := fastWalsh n (fun x => f (prepend false x))
    let hi := fastWalsh n (fun x => f (prepend true x))
    List.zipWith (· + ·) lo hi ++ List.zipWith (· - ·) lo hi

theorem zip_map_same (xs : List α) (f : α → β) (g : α → γ) (op : β → γ → δ) :
    List.zipWith op (xs.map f) (xs.map g) = xs.map fun x => op (f x) (g x) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

/-- Exact correctness of the fast transform for every truth function. -/
theorem fastWalsh_correct (n : Nat) (f : (Fin n → Bool) → Int) :
    fastWalsh n f = (assignments bools n).map (walshFn n f) := by
  induction n with
  | zero => simp [fastWalsh, assignments, walshFn, dotFn, xorList, boolSign]
  | succ n ih =>
    simp only [fastWalsh, ih, zip_map_same, assignments_bool_succ, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro a _
      simp [walshFn_prepend]
    · apply List.map_congr_left
      intro a _
      simp [walshFn_prepend, Int.sub_eq_add_neg]

theorem cellWalsh_as_fn (a b : Chemical) :
    cellWalsh a b = walshFn 16 (fun x => boolSign (dotCell (PheroHash.General.kappa x) b)) a := rfl

theorem no_transition_periodic (b : Chemical)
    (h : ¬ ∃ i, b i = true ∧ b (next i 14) = false) :
    b = parityMask (b 0) (b 1) := by
  have hb (i : Fin 16) : b i = true → b (next i 14) = true := by
    intro e
    cases q : b (next i 14)
    · exact False.elim (h ⟨i,e,q⟩)
    · rfl

  have h0 : b 0 = true → b 14 = true := by
    have q : next (0 : Fin 16) 14 = 14 := by decide
    simpa only [q] using hb 0
  have h1 : b 1 = true → b 15 = true := by
    have q : next (1 : Fin 16) 14 = 15 := by decide
    simpa only [q] using hb 1
  have h2 : b 2 = true → b 0 = true := by
    have q : next (2 : Fin 16) 14 = 0 := by decide
    simpa only [q] using hb 2
  have h3 : b 3 = true → b 1 = true := by
    have q : next (3 : Fin 16) 14 = 1 := by decide
    simpa only [q] using hb 3
  have h4 : b 4 = true → b 2 = true := by
    have q : next (4 : Fin 16) 14 = 2 := by decide
    simpa only [q] using hb 4
  have h5 : b 5 = true → b 3 = true := by
    have q : next (5 : Fin 16) 14 = 3 := by decide
    simpa only [q] using hb 5
  have h6 : b 6 = true → b 4 = true := by
    have q : next (6 : Fin 16) 14 = 4 := by decide
    simpa only [q] using hb 6
  have h7 : b 7 = true → b 5 = true := by
    have q : next (7 : Fin 16) 14 = 5 := by decide
    simpa only [q] using hb 7
  have h8 : b 8 = true → b 6 = true := by
    have q : next (8 : Fin 16) 14 = 6 := by decide
    simpa only [q] using hb 8
  have h9 : b 9 = true → b 7 = true := by
    have q : next (9 : Fin 16) 14 = 7 := by decide
    simpa only [q] using hb 9
  have h10 : b 10 = true → b 8 = true := by
    have q : next (10 : Fin 16) 14 = 8 := by decide
    simpa only [q] using hb 10
  have h11 : b 11 = true → b 9 = true := by
    have q : next (11 : Fin 16) 14 = 9 := by decide
    simpa only [q] using hb 11
  have h12 : b 12 = true → b 10 = true := by
    have q : next (12 : Fin 16) 14 = 10 := by decide
    simpa only [q] using hb 12
  have h13 : b 13 = true → b 11 = true := by
    have q : next (13 : Fin 16) 14 = 11 := by decide
    simpa only [q] using hb 13
  have h14 : b 14 = true → b 12 = true := by
    have q : next (14 : Fin 16) 14 = 12 := by decide
    simpa only [q] using hb 14
  have h15 : b 15 = true → b 13 = true := by
    have q : next (15 : Fin 16) 14 = 13 := by decide
    simpa only [q] using hb 15
  have all : b 0 = b 0 ∧ b 1 = b 1 ∧ b 2 = b 0 ∧ b 3 = b 1 ∧ b 4 = b 0 ∧ b 5 = b 1 ∧ b 6 = b 0 ∧ b 7 = b 1 ∧ b 8 = b 0 ∧ b 9 = b 1 ∧ b 10 = b 0 ∧ b 11 = b 1 ∧ b 12 = b 0 ∧ b 13 = b 1 ∧ b 14 = b 0 ∧ b 15 = b 1 := by
    generalize b 0 = a0 at *; generalize b 1 = a1 at *; generalize b 2 = a2 at *; generalize b 3 = a3 at *; generalize b 4 = a4 at *; generalize b 5 = a5 at *; generalize b 6 = a6 at *; generalize b 7 = a7 at *; generalize b 8 = a8 at *; generalize b 9 = a9 at *; generalize b 10 = a10 at *; generalize b 11 = a11 at *; generalize b 12 = a12 at *; generalize b 13 = a13 at *; generalize b 14 = a14 at *; generalize b 15 = a15 at *
    bv_decide
  funext i
  rcases i with ⟨i, hi⟩
  have q : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have q : (⟨0,hi⟩ : Fin 16) = 0 := Fin.ext (show 0 = (0 : Fin 16).val from by decide)
    exact (congrArg b q).trans all.1
  · have q : (⟨1,hi⟩ : Fin 16) = 1 := Fin.ext (show 1 = (1 : Fin 16).val from by decide)
    exact (congrArg b q).trans all.2.1
  · have q : (⟨2,hi⟩ : Fin 16) = 2 := Fin.ext (show 2 = (2 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.1)
  · have q : (⟨3,hi⟩ : Fin 16) = 3 := Fin.ext (show 3 = (3 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.2.1)
  · have q : (⟨4,hi⟩ : Fin 16) = 4 := Fin.ext (show 4 = (4 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.2.2.1)
  · have q : (⟨5,hi⟩ : Fin 16) = 5 := Fin.ext (show 5 = (5 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.2.2.2.1)
  · have q : (⟨6,hi⟩ : Fin 16) = 6 := Fin.ext (show 6 = (6 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.2.2.2.2.1)
  · have q : (⟨7,hi⟩ : Fin 16) = 7 := Fin.ext (show 7 = (7 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.2.2.2.2.2.1)
  · have q : (⟨8,hi⟩ : Fin 16) = 8 := Fin.ext (show 8 = (8 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.2.2.2.2.2.2.1)
  · have q : (⟨9,hi⟩ : Fin 16) = 9 := Fin.ext (show 9 = (9 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.2.2.2.2.2.2.2.1)
  · have q : (⟨10,hi⟩ : Fin 16) = 10 := Fin.ext (show 10 = (10 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.2.2.2.2.2.2.2.2.1)
  · have q : (⟨11,hi⟩ : Fin 16) = 11 := Fin.ext (show 11 = (11 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.2.2.2.2.2.2.2.2.2.1)
  · have q : (⟨12,hi⟩ : Fin 16) = 12 := Fin.ext (show 12 = (12 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · have q : (⟨13,hi⟩ : Fin 16) = 13 := Fin.ext (show 13 = (13 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · have q : (⟨14,hi⟩ : Fin 16) = 14 := Fin.ext (show 14 = (14 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · have q : (⟨15,hi⟩ : Fin 16) = 15 := Fin.ext (show 15 = (15 : Fin 16).val from by decide)
    simpa [parityMask] using (congrArg b q).trans (all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

/-- Packed evaluation of the same transform avoids sixteen nested
coordinate lookups for every input bit at each leaf. -/
def fastWalshPacked : (n : Nat) → (BitVec n → Int) → List Int
  | 0, f => [f 0]
  | n+1, f =>
    let lo := fastWalshPacked n (fun x => f (x ++ 0#1))
    let hi := fastWalshPacked n (fun x => f (x ++ 1#1))
    List.zipWith (· + ·) lo hi ++ List.zipWith (· - ·) lo hi

theorem buildBits_prepend (n : Nat) (x : Fin n → Bool) (b : Bool) :
    buildBits (n+1) (prepend b x) = buildBits n x ++ BitVec.ofBool b := by
  simp [buildBits]

theorem fastWalshPacked_eq (n : Nat) (f : BitVec n → Int) :
    fastWalshPacked n f = fastWalsh n (fun x => f (buildBits n x)) := by
  induction n with
  | zero => simp [fastWalshPacked, fastWalsh, buildBits]
  | succ n ih =>
    simp only [fastWalshPacked, fastWalsh, ih, buildBits_prepend]
    rfl

theorem dotCell_packed (x a : Chemical) :
    dotCell x a = PheroHash.dot (buildBits 16 x) (buildBits 16 a) := by
  rw [PheroHash.Security.LinearLocal.dot_word_cells]
  unfold dotCell
  simp only [buildBits_get]

theorem packed_rotate_get (x : Chemical) (j : Fin 16) (r : Nat) (hr : r < 16) :
    ((buildBits 16 x).rotateRight r).getLsbD j.val = x (next j r) := by
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hr]
  by_cases h : j.val < 16-r
  · rw [ite_eq_left h]
    have e : r+j.val < 16 := by omega
    rw [buildBits_get 16 x ⟨r+j.val,e⟩]
    congr 1
    apply Fin.ext
    simp [next, Fin.ofNat, Nat.mod_eq_of_lt (by omega : j.val+r<16)]
    omega
  · rw [ite_eq_right h, decide_eq_true j.isLt, Bool.true_and]
    have e : j.val - (16-r) < 16 := by omega
    rw [buildBits_get 16 x ⟨j.val - (16-r),e⟩]
    congr 1
    apply Fin.ext
    simp [next, Fin.ofNat]
    omega

theorem kappa_packed (x : Chemical) :
    buildBits 16 (PheroHash.General.kappa x) = PheroHash.kappa (buildBits 16 x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 16 := ⟨j,hj⟩
  change (buildBits 16 (PheroHash.General.kappa x)).getLsbD i.val =
     (PheroHash.kappa (buildBits 16 x)).getLsbD i.val
  simp only [PheroHash.kappa, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    i.isLt, decide_true, Bool.true_and, packed_rotate_get x i 1 (by decide), packed_rotate_get x i 2 (by decide),
    packed_rotate_get x i 3 (by decide), packed_rotate_get x i 4 (by decide), buildBits_get,
    PheroHash.General.kappa, ← next_eq]
  have ni : next i 0 = i := by apply Fin.ext; simp [next,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]
  rw [ni]

theorem periodic_packed_eq (even odd : Bool) :
    fastWalshPacked 16 (fun w => boolSign (PheroHash.dot (PheroHash.kappa w)
      (buildBits 16 (parityMask even odd)))) =
    fastWalsh 16 (fun x => boolSign (dotCell (PheroHash.General.kappa x) (parityMask even odd))) := by
  rw [fastWalshPacked_eq]
  congr 1
  funext x
  rw [dotCell_packed, kappa_packed]

/-- Check all input masks for each of the three nonzero periodic output
masks. The transform is proved correct above; only this finite
evaluation trusts the Lean compiler. -/
theorem periodic_spectrum (even odd : Bool) (h : (even || odd) = true) :
    (fastWalsh 16 (fun x => boolSign (dotCell (PheroHash.General.kappa x)
      (parityMask even odd)))).all (fun v => v.natAbs ≤ 32768) = true := by
  rw [← periodic_packed_eq]
  cases even <;> cases odd
  · contradiction
  all_goals native_decide

theorem cell_half_periodic (a : Chemical) (even odd : Bool) (h : (even || odd) = true) :
    (cellWalsh a (parityMask even odd)).natAbs ≤ 32768 := by
  rw [cellWalsh_as_fn]
  have k := periodic_spectrum even odd h
  rw [fastWalsh_correct] at k
  have e := List.all_eq_true.mp k _
    (List.mem_map.mpr ⟨a, cellInputs_complete a, rfl⟩)
  exact of_decide_eq_true e

/-- Every nonzero actual sixteen-bit output mask has absolute signed
correlation at most one half. Analytic transition case plus three
complete periodic Walsh spectra suffice, not the full LAT. -/
theorem cell_half (a b : Chemical) (hb : ∃ i, b i = true) :
    (cellWalsh a b).natAbs ≤ 32768 := by
  by_cases h : ∃ i, b i = true ∧ b (next i 14) = false
  · obtain ⟨i,hi,hp⟩ := h
    exact cell_half_transition a b i hi hp
  · have e := no_transition_periodic b h
    have he : (b 0 || b 1) = true := by
      obtain ⟨i,hi⟩ := hb
      have k : parityMask (b 0) (b 1) i = true := (congrFun e i).symm.trans hi
      by_cases hmod : i.val % 2 = 0
      · have h0 : b 0 = true := by simpa [parityMask,hmod] using k
        simp [h0]
      · have h1 : b 1 = true := by simpa [parityMask,hmod] using k
        simp [h1]
    have eq := congrArg (cellWalsh a) e
    rw [eq]
    exact cell_half_periodic a (b 0) (b 1) he

theorem cell_half_active (a b : Chemical) (ha : ∃ i, a i = true) :
    (cellWalsh a b).natAbs ≤ 32768 := by
  by_cases h : ∃ i, b i = true
  · exact cell_half _ _ h
  · have hz : ∀ i, b i = false := by
      intro i
      cases e : b i
      · rfl
      · exact False.elim (h ⟨i,e⟩)
    rw [cell_zero_out _ _ ha hz]
    decide

/-- Actual whole-state React signed correlation has magnitude at most
2^-k, where k is the number of active input cells. The displayed
integer inequality clears the 2^1024 denominator. -/
theorem react_half_normalized (a b : S) :
    (reactWalsh a b).natAbs *
      2^((List.ofFn fun i : Fin 64 => active (cellView a i)).countP id) ≤ 2^1024 := by
  rw [react_exact, abs_prod_ofFn]
  let k := (List.ofFn fun i : Fin 64 => active (cellView a i)).countP id
  have hk : k ≤ 64 := Nat.le_trans List.countP_le_length (by simp)
  have h := prod_le 64 (fun i => (cellWalsh (cellView a i) (cellView b i)).natAbs)
    (fun i => if active (cellView a i) then 32768 else 65536) (by
    intro i
    cases e : active (cellView a i)
    · simpa [e] using cell_any_bound (cellView a i) (cellView b i)
    · simpa [e] using cell_half_active _ _ ((active_iff _).mp e))
  have eq : (List.ofFn fun i : Fin 64 => if active (cellView a i) then 32768 else 65536) =
      ((List.ofFn fun i : Fin 64 => active (cellView a i)).map fun e => if e then 32768 else 65536) := by
    rw [List.map_ofFn]; rfl
  rw [eq, chosen_product, List.length_ofFn] at h
  change _ * 2^k ≤ _
  apply Nat.le_trans (Nat.mul_le_mul_right (2^k) h)
  change (2^15)^k * (2^16)^(64-k) * 2^k ≤ 2^1024
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  apply Nat.le_of_eq
  congr 1
  omega

end PheroHash.Security.PH256Linear
