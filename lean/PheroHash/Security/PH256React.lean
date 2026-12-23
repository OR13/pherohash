import PheroHash.General.PH256
import PheroHash.Security.LocalCounts

/-!
# Exact PH-256 React differential counts

The 1024-bit enumeration is mathematical only. Independent coordinate
counting reduces it to 64 separate 16-bit cell counts. A nonzero cell
difference has at least one balanced output difference bit, established
by a pairing of cell inputs rather than enumerating all difference pairs.
The result is a first uniform-layer bound, not a multi-round security proof.
-/
namespace PheroHash.Security.PH256React
open PheroHash.General
open PheroHash.Security.LocalCounts
abbrev S := PheroHash.General.PH256.State
abbrev Chemical := Fin 16 → Bool

def cellIndex (p : Cell 8) : Fin 64 := ⟨p.1.val + 8*p.2.val, by omega⟩
def indexCell (i : Fin 64) : Cell 8 :=
  (⟨i.val % 8, by omega⟩, ⟨i.val / 8, by omega⟩)

theorem index_cell (p : Cell 8) : indexCell (cellIndex p) = p := by
  apply Prod.ext <;> apply Fin.ext <;> simp [cellIndex, indexCell] <;> omega

theorem cell_index (i : Fin 64) : cellIndex (indexCell i) = i := by
  apply Fin.ext
  simp [cellIndex, indexCell]
  omega

def cellView (s : S) : Fin 64 → Chemical := fun i => PheroHash.General.cellOf s (indexCell i)
def stateView (f : Fin 64 → Chemical) : S := fun j p => f (cellIndex p) j

theorem cell_state (f : Fin 64 → Chemical) : cellView (stateView f) = f := by
  funext i j
  simp [cellView, stateView, PheroHash.General.cellOf, cell_index]

theorem state_cell (s : S) : stateView (cellView s) = s := by
  funext j p
  simp [cellView, stateView, PheroHash.General.cellOf, index_cell]

def cellInputs : List Chemical := assignments bools 16
noncomputable def stateInputs : List S := (assignments cellInputs 64).map stateView

theorem flatMap_length (xs : List α) (f : α → List β) (m : Nat)
    (h : ∀ a, (f a).length = m) : (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, ih, h, Nat.add_mul, Nat.add_comm]

theorem assignments_length (xs : List α) (n : Nat) :
    (assignments xs n).length = xs.length^n := by
  induction n with
  | zero => simp [assignments]
  | succ n ih =>
    rw [assignments, flatMap_length _ _ (assignments xs n).length (by intro a; simp)]
    rw [ih, Nat.pow_succ, Nat.mul_comm]

theorem cellInputs_length : cellInputs.length = 65536 := by
  rw [cellInputs, assignments_length]
  decide

theorem cellInputs_complete (a : Chemical) : a ∈ cellInputs :=
  assignments_complete bools bools_complete _ a

theorem cellInputs_nodup : cellInputs.Nodup :=
  assignments_nodup bools bools_nodup _

set_option exponentiation.threshold 1024 in
theorem stateInputs_length : stateInputs.length = 2^1024 := by
  rw [stateInputs, List.length_map, assignments_length, cellInputs_length]

theorem stateInputs_complete (s : S) : s ∈ stateInputs :=
  List.mem_map.mpr ⟨cellView s, assignments_complete cellInputs cellInputs_complete _ _, state_cell s⟩

theorem stateInputs_nodup : stateInputs.Nodup := by
  unfold stateInputs
  apply List.Pairwise.map _ _ (assignments_nodup cellInputs cellInputs_nodup _)
  intro a b h e
  exact h ((cell_state a).symm.trans ((congrArg cellView e).trans (cell_state b)))

def cxor (a b : Chemical) : Chemical := fun i => a i ^^ b i
def sxor (a b : S) : S := fun i p => a i p ^^ b i p
def derivative (d x : Chemical) : Chemical := cxor (PheroHash.General.kappa (cxor x d)) (PheroHash.General.kappa x)

def cellFollows (a b x : Chemical) : Bool :=
  accepts (fun i v => v == b i) (derivative a x)

def cellCount (a b : Chemical) : Nat := cellInputs.countP (cellFollows a b)

noncomputable def reactCount (a b : S) : Nat := by
  classical
  exact stateInputs.countP fun s => decide (sxor (PheroHash.General.react (sxor s a)) (PheroHash.General.react s) = b)

theorem cellFollows_iff (a b x : Chemical) :
    cellFollows a b x = true ↔ derivative a x = b := by
  rw [cellFollows, accepts_iff]
  simp only [beq_iff_eq]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem react_exact (a b : S) : reactCount a b =
    (List.ofFn fun i : Fin 64 => cellCount (cellView a i) (cellView b i)).prod := by
  unfold reactCount cellCount stateInputs
  rw [List.countP_map, ← assignment_count cellInputs 64]
  apply List.countP_congr
  intro f _
  simp only [Function.comp_apply, decide_eq_true_eq, accepts_iff, cellFollows_iff]
  constructor
  · intro h i
    funext j
    have e := congrFun (congrFun h j) (indexCell i)
    simpa [derivative, cxor, PheroHash.General.kappa, cellView, PheroHash.General.cellOf, PheroHash.General.react, sxor, stateView, cell_index] using e
  · intro h
    funext j p
    have e := congrFun (h (cellIndex p)) j
    simpa [derivative, cxor, PheroHash.General.kappa, cellView, PheroHash.General.cellOf, PheroHash.General.react, sxor, stateView, index_cell] using e


def next (i : Fin 16) (k : Nat) : Fin 16 := Fin.ofNat 16 (i.val + k)
theorem next_eq (i : Fin 16) (k : Nat) : next i k = Fin.ofNat 16 (i.val + k) := rfl
def toggle (j : Fin 16) (x : Chemical) : Chemical := fun i => if i = j then !x i else x i

theorem toggle_twice (j : Fin 16) (x : Chemical) : toggle j (toggle j x) = x := by
  funext i
  by_cases h : i = j <;> simp [toggle, h]

theorem next_ne (i : Fin 16) (a b : Nat) (ha : a < 16) (hb : b < 16)
    (h : a ≠ b) : next i a ≠ next i b := by
  intro e
  have e' := congrArg Fin.val e
  simp [next, Fin.ofNat] at e'
  omega

theorem derivative_toggle (d x : Chemical) (i : Fin 16)
    (h : d (next i 1) = true) :
    derivative d (toggle (next i 2) x) i = !(derivative d x i) := by
  have h0 := next_ne i 0 2 (by decide) (by decide) (by decide)
  have h1 := next_ne i 1 2 (by decide) (by decide) (by decide)
  have h3 := next_ne i 3 2 (by decide) (by decide) (by decide)
  have h4 := next_ne i 4 2 (by decide) (by decide) (by decide)
  simp only [derivative, cxor, PheroHash.General.kappa, ← next_eq, toggle,
    h0, h1, h3, h4, ↓reduceIte, h]
  generalize x (next i 0) = a0; generalize x (next i 1) = a1
  generalize x (next i 2) = a2; generalize x (next i 3) = a3
  generalize x (next i 4) = a4
  generalize d (next i 0) = b0; generalize d (next i 2) = b2
  generalize d (next i 3) = b3; generalize d (next i 4) = b4
  bv_decide

theorem toggle_enumeration (j : Fin 16) : (cellInputs.map (toggle j)).Perm cellInputs := by
  have hn : (cellInputs.map (toggle j)).Nodup := List.Pairwise.map _
    (fun a b h e => h (by simpa [toggle_twice] using congrArg (toggle j) e)) cellInputs_nodup
  apply (List.perm_ext_iff_of_nodup hn cellInputs_nodup).2
  intro x
  exact ⟨fun _ => cellInputs_complete x, fun _ => List.mem_map.mpr
    ⟨toggle j x, cellInputs_complete _, toggle_twice j x⟩⟩

theorem count_complement (xs : List α) (p : α → Bool) :
    xs.countP p + xs.countP (fun x => !p x) = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp_all <;> omega

/-- Fix a bit of the output derivative whose control input has a
    nonzero difference. Pairing by toggling the next input bit makes
    this derivative bit exactly balanced in the uniform cell. -/
theorem derivative_bit_balanced (d : Chemical) (i : Fin 16)
    (h : d (next i 1) = true) (v : Bool) :
    cellInputs.countP (fun x => derivative d x i == v) = 32768 := by
  let p := fun x : Chemical => derivative d x i == v
  have e := (toggle_enumeration (next i 2)).countP_eq p
  rw [List.countP_map] at e
  have en : cellInputs.countP (p ∘ toggle (next i 2)) =
      cellInputs.countP (fun x => !p x) := by
    apply List.countP_congr
    intro x _
    simp only [Function.comp_apply, p, derivative_toggle d x i h]
    cases derivative d x i <;> cases v <;> decide
  rw [en] at e
  have hc := count_complement cellInputs p
  rw [cellInputs_length, e] at hc
  change cellInputs.countP p = 32768
  omega

/-- Nonzero PH-256 cell difference has a differential probability at
    most one half, for every output difference. This conservative bound
    uses a single balanced derivative bit and requires no DDT search. -/
theorem cell_bound (a b : Chemical) (ha : ∃ j, a j = true) :
    cellCount a b ≤ 32768 := by
  obtain ⟨j,hj⟩ := ha
  let i : Fin 16 := ⟨(j.val+15)%16, by omega⟩
  have e : next i 1 = j := by
    apply Fin.ext
    simp [next, i, Fin.ofNat]
    omega
  have hb : a (next i 1) = true := by rwa [e]
  rw [← derivative_bit_balanced a i hb (b i)]
  unfold cellCount
  apply count_mono
  intro x h
  exact beq_iff_eq.mpr (congrFun ((cellFollows_iff a b x).mp h) i)

def active (a : Chemical) : Bool := (List.ofFn a).any id

theorem active_iff (a : Chemical) : active a = true ↔ ∃ i, a i = true := by
  simp only [active, List.any_eq_true, List.mem_ofFn, id_eq]
  constructor
  · intro ⟨x,⟨i,hi⟩,hx⟩; exact ⟨i,hi.trans hx⟩
  · intro ⟨i,h⟩; exact ⟨a i,⟨i,rfl⟩,h⟩

theorem react_active_bound (a b : S) :
    reactCount a b ≤
      32768^((List.ofFn fun i : Fin 64 => active (cellView a i)).countP id) *
      65536^(64 - (List.ofFn fun i : Fin 64 => active (cellView a i)).countP id) := by
  rw [react_exact]
  have h := prod_le 64 (fun i => cellCount (cellView a i) (cellView b i))
      (fun i => if active (cellView a i) then 32768 else 65536) (by
    intro i
    cases he : active (cellView a i)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans List.countP_le_length (by rw [cellInputs_length]; exact Nat.le_refl _)
    · simp only [↓reduceIte]
      exact cell_bound _ _ ((active_iff _).mp he))
  have eq : (List.ofFn fun i : Fin 64 => if active (cellView a i) then 32768 else 65536) =
      ((List.ofFn fun i : Fin 64 => active (cellView a i)).map fun e => if e then 32768 else 65536) := by
    rw [List.map_ofFn]; rfl
  rw [eq, chosen_product, List.length_ofFn] at h
  exact h


/-! ## Stronger certified local bound using four adjacent output bits

Any active difference can be placed at offset two in a window of
eight input bits. The first four outputs of κ depend only on these
eight bits. A small exhaustive projected DDT suffices; the remaining
eight input bits are genuinely free, not just assumed independent. -/
def half (i : Fin 16) (x : Chemical) (b : Fin 2) : BitVec 8 :=
  buildBits 8 fun j => x (next i (j.val + 8*b.val))

def offset (i j : Fin 16) : Nat := (j.val + 16 - i.val) % 16

def fill (i : Fin 16) (f : Fin 2 → BitVec 8) : Chemical := fun j =>
  (f ⟨offset i j / 8, by unfold offset; omega⟩).getLsbD (offset i j % 8)

theorem offset_next (i : Fin 16) (k : Nat) (hk : k < 16) :
    offset i (next i k) = k := by
  simp [offset, next, Fin.ofNat]
  omega

theorem next_offset (i j : Fin 16) : next i (offset i j) = j := by
  apply Fin.ext
  simp [offset, next, Fin.ofNat]
  omega

theorem half_fill (i : Fin 16) (f : Fin 2 → BitVec 8) : half i (fill i f) = f := by
  funext b
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [half, buildBits_get 8 _ ⟨j,hj⟩]
  unfold fill
  have eo : offset i (next i (j+8*b.val)) = j+8*b.val := offset_next _ _ (by omega)
  have q : (⟨offset i (next i (j+8*b.val))/8, by unfold offset; omega⟩ : Fin 2) = b := by
    apply Fin.ext
    simp only [eo]
    omega
  have r : offset i (next i (j+8*b.val)) % 8 = j := by rw [eo]; omega
  rw [q,r]

theorem fill_half (i : Fin 16) (x : Chemical) : fill i (half i x) = x := by
  funext j
  unfold fill half
  have h : offset i j % 8 < 8 := by omega
  rw [buildBits_get 8 _ ⟨offset i j % 8,h⟩]
  have q : offset i j % 8 + 8 * (offset i j / 8) = offset i j := by omega
  simp only [q, next_offset]

theorem half_enum (i : Fin 16) :
    ((assignments bytes 2).map (fill i)).Perm cellInputs := by
  have hn : ((assignments bytes 2).map (fill i)).Nodup := List.Pairwise.map _
    (fun a b h e => h (by simpa [half_fill] using congrArg (half i) e))
    (assignments_nodup bytes bytes_nodup 2)
  apply (List.perm_ext_iff_of_nodup hn cellInputs_nodup).2
  intro x
  exact ⟨fun _ => cellInputs_complete x, fun _ => List.mem_map.mpr
    ⟨half i x, assignments_complete bytes bytes_complete _ _, fill_half i x⟩⟩

theorem half_count (i : Fin 16) (p : BitVec 8 → Bool) :
    cellInputs.countP (fun x => p (half i x 0)) = bytes.countP p * 256 := by
  rw [← (half_enum i).countP_eq, List.countP_map]
  have h : (assignments bytes 2).countP ((fun x => p (half i x 0)) ∘ fill i) =
      (assignments bytes 2).countP (accepts (fun j b => if j = 0 then p b else true)) := by
    apply List.countP_congr
    intro f _
    simp only [Function.comp_apply, half_fill, accepts, List.ofFn_succ]
    simp
  rw [h, assignment_count]
  simp [List.ofFn_succ, bytes]

theorem half_get (i : Fin 16) (x : Chemical) (k : Nat) (hk : k < 8) :
    (half i x 0).getLsbD k = x (next i k) := by
  rw [half, buildBits_get 8 _ ⟨k,hk⟩]
  rfl

theorem half_xor (i : Fin 16) (x y : Chemical) :
    half i (cxor x y) 0 = half i x 0 ^^^ half i y 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_xor, half_get _ _ _ hj, half_get _ _ _ hj, half_get _ _ _ hj]
  rfl

theorem next_next (i : Fin 16) (j k : Nat) :
    next (next i j) k = next i (j+k) := by
  apply Fin.ext
  simp [next, Fin.ofNat]
  omega

theorem kappa_half_bit (i : Fin 16) (x : Chemical) (j : Nat) (hj : j < 4) :
    (PheroHash.kappa (half i x 0)).getLsbD j = PheroHash.General.kappa x (next i j) := by
  simp only [PheroHash.kappa, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_rotateRight]
  have h8 : j < 8 := by omega
  have h7 : j < 7 := by omega
  have h6 : j < 6 := by omega
  have h5 : j < 5 := by omega
  simp only [Nat.reduceMod, Nat.reduceSub, h8, h7, h6, h5, hj, ↓reduceIte, decide_true,
    Bool.true_and]
  rw [half_get _ _ _ h8, half_get _ _ _ (by omega), half_get _ _ _ (by omega),
      half_get _ _ _ (by omega), half_get _ _ _ (by omega)]
  simp only [PheroHash.General.kappa, ← next_eq, next_next]
  rw [show j+0=j by omega, show 1+j=j+1 by omega, show 2+j=j+2 by omega,
    show 3+j=j+3 by omega, show 4+j=j+4 by omega]

def projectedFollows (a b x : BitVec 8) : Bool :=
  ((PheroHash.kappa (x ^^^ a) ^^^ PheroHash.kappa x) &&& 0x0f) == (b &&& 0x0f)

def projectedCount (a b : BitVec 8) : Nat := bytes.countP (projectedFollows a b)

theorem projected_bound (a b : BitVec 8) (ha : a.getLsbD 2 = true) :
    projectedCount a b ≤ 64 := by
  have h := PheroHash.ReactCost.all_bytes (fun a => (List.range 256).all fun n =>
    let b := BitVec.ofNat 8 n
    (b &&& 0x0f != b) || !(a.getLsbD 2) || decide (projectedCount a b ≤ 64))
    (by native_decide) a
  have hb := PheroHash.ReactCost.all_bytes (fun b =>
    (b &&& 0x0f != b) || !(a.getLsbD 2) || decide (projectedCount a b ≤ 64)) h (b &&& 0x0f)
  have idem : (b &&& 0x0f) &&& 0x0f = b &&& 0x0f := by bv_decide
  have he : projectedCount a (b &&& 0x0f) = projectedCount a b := by
    unfold projectedCount
    apply List.countP_congr
    intro x _
    simp only [projectedFollows, idem]
  rw [he, idem, ha] at hb
  simpa using hb

theorem projected_of_follows (a b x : Chemical) (i : Fin 16)
    (h : cellFollows a b x = true) :
    projectedFollows (half i a 0) (half i b 0) (half i x 0) = true := by
  have eq := (cellFollows_iff a b x).mp h
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  change (((PheroHash.kappa (half i x 0 ^^^ half i a 0)).getLsbD j ^^
      (PheroHash.kappa (half i x 0)).getLsbD j) && (0x0f#8).getLsbD j) =
      ((half i b 0).getLsbD j && (0x0f#8).getLsbD j)
  by_cases hlt : j < 4
  · have hmask : (0x0f#8).getLsbD j = true := by
      have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hh with rfl|rfl|rfl|rfl <;> decide
    rw [hmask, Bool.and_true, Bool.and_true, ← half_xor, kappa_half_bit _ _ _ hlt,
        kappa_half_bit _ _ _ hlt, half_get _ _ _ hj]
    exact congrFun eq (next i j)
  · have hmask : (0x0f#8).getLsbD j = false := by
      have hh : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hh with rfl|rfl|rfl|rfl <;> decide
    simp [hmask]

/-- A nonzero sixteen-bit cell difference has probability at most
    one quarter for any fully specified output difference. Only the
    projected 8-bit truth table is exhaustively checked. -/
theorem cell_quarter_bound (a b : Chemical) (ha : ∃ j, a j = true) :
    cellCount a b ≤ 16384 := by
  obtain ⟨j,hj⟩ := ha
  let i : Fin 16 := ⟨(j.val+14)%16, by omega⟩
  have e : next i 2 = j := by
    apply Fin.ext
    simp [next, i, Fin.ofNat]
    omega
  have hd : (half i a 0).getLsbD 2 = true := by
    rw [half_get _ _ _ (by decide), e, hj]
  have hl : cellCount a b ≤ cellInputs.countP
      (fun x => projectedFollows (half i a 0) (half i b 0) (half i x 0)) := by
    unfold cellCount
    exact count_mono cellInputs _ _ (fun x h => projected_of_follows a b x i h)
  rw [half_count] at hl
  exact Nat.le_trans hl (Nat.mul_le_mul_right 256 (projected_bound _ _ hd))

theorem react_quarter_bound (a b : S) :
    reactCount a b ≤
      16384^((List.ofFn fun i : Fin 64 => active (cellView a i)).countP id) *
      65536^(64 - (List.ofFn fun i : Fin 64 => active (cellView a i)).countP id) := by
  rw [react_exact]
  have h := prod_le 64 (fun i => cellCount (cellView a i) (cellView b i))
      (fun i => if active (cellView a i) then 16384 else 65536) (by
    intro i
    cases he : active (cellView a i)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans List.countP_le_length (by rw [cellInputs_length]; exact Nat.le_refl _)
    · simp only [↓reduceIte]
      exact cell_quarter_bound _ _ ((active_iff _).mp he))
  have eq : (List.ofFn fun i : Fin 64 => if active (cellView a i) then 16384 else 65536) =
      ((List.ofFn fun i : Fin 64 => active (cellView a i)).map fun e => if e then 16384 else 65536) := by
    rw [List.map_ofFn]; rfl
  rw [eq, chosen_product, List.length_ofFn] at h
  exact h



/-- Actual whole-state React probability is at most 2^(-2k).
    This supports the model's *local* React cost, not a multi-round
    probability bound. The denominator is the actual 2^1024 states. -/
theorem react_quarter_normalized (a b : S) :
    reactCount a b *
      2^(2*((List.ofFn fun i : Fin 64 => active (cellView a i)).countP id)) ≤ 2^1024 := by
  let k := (List.ofFn fun i : Fin 64 => active (cellView a i)).countP id
  have hk : k ≤ 64 := by
    exact Nat.le_trans List.countP_le_length (by simp)
  change reactCount a b * 2^(2*k) ≤ 2^1024
  have h := react_quarter_bound a b
  change reactCount a b ≤ 16384^k * 65536^(64-k) at h
  apply Nat.le_trans (Nat.mul_le_mul_right (2^(2*k)) h)
  have e : 16384^k * 65536^(64-k) * 2^(2*k) = 2^1024 := by
    change (2^14)^k * (2^16)^(64-k) * 2^(2*k) = 2^1024
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  rw [e]
  exact Nat.le_refl _

end PheroHash.Security.PH256React
