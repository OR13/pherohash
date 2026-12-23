import PheroHash.Security.PH256Projection

/-!
# Derivative-pair representatives in projected endpoint fibers

For any fixed nonzero input difference, x and x XOR d give the same
endpoint difference. A pivot with d[pivot] = true selects exactly
one base state of each pair. Project that representative, not the raw
base state. Excluding three representatives in every 766-bit
projected endpoint fiber suffices for the same 2^-256 endpoint
probability target as the five-base criterion. No full-round
exclusion, SAT search, or sponge security claim is made here.
-/
namespace PheroHash.Security.PH256Representatives
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256Model
open PheroHash.Security.PH256Fibers
open PheroHash.Security.PH256Projection
open PheroHash.Security.PH256Cut
open PheroHash.General

abbrev Coord := Fin 16 × Cell 8

def bitAt (x : S) (p : Coord) : Bool := x p.1 p.2

theorem xor_pair_involution (x d : S) : sxor (sxor x d) d = x := by
  funext i p
  change ((x i p ^^ d i p) ^^ d i p) = x i p
  cases x i p <;> cases d i p <;> rfl

theorem xor_pair_comm (x y : S) : sxor x y = sxor y x := by
  funext i p
  change (x i p ^^ y i p) = (y i p ^^ x i p)
  cases x i p <;> cases y i p <;> rfl

theorem derivative_pair_symmetry (r n : Nat) (d x : S) :
    diffAt r n d (sxor x d) = diffAt r n d x := by
  unfold diffAt
  rw [xor_pair_involution, xor_pair_comm (runPrefix r n x)]

theorem pivot_exists (d : S) (hd : d ≠ fun _ _ => false) :
    ∃ p : Coord, bitAt d p = true := by
  classical
  apply Classical.byContradiction
  intro h
  apply hd
  funext i p
  cases he : d i p
  · rfl
  · exact False.elim (h ⟨(i,p),he⟩)

def representative (d : S) (p : Coord) (x : S) : S :=
  if bitAt x p then sxor x d else x

theorem opposite_pivot (d x : S) (p : Coord) (hp : bitAt d p = true) :
    bitAt (sxor x d) p = !bitAt x p := by
  change (bitAt x p ^^ bitAt d p) = !bitAt x p
  rw [hp]
  cases bitAt x p <;> rfl

theorem representative_zero (d x : S) (p : Coord) (hp : bitAt d p = true) :
    bitAt (representative d p x) p = false := by
  unfold representative
  cases he : bitAt x p
  · simp [he]
  · simp [he,opposite_pivot d x p hp]

theorem representative_fixed (d x : S) (p : Coord) (hx : bitAt x p = false) :
    representative d p x = x := by simp [representative,hx]

theorem representative_pair (d x : S) (p : Coord) (hp : bitAt d p = true) :
    representative d p (sxor x d) = representative d p x := by
  unfold representative
  rw [opposite_pivot d x p hp]
  cases bitAt x p <;> simp [xor_pair_involution]

theorem representative_derivative (r n : Nat) (d x : S) (p : Coord) :
    diffAt r n d (representative d p x) = diffAt r n d x := by
  unfold representative
  cases bitAt x p <;> simp [derivative_pair_symmetry]

theorem representative_recover (d x : S) (p : Coord) :
    x = representative d p x ∨ x = sxor (representative d p x) d := by
  unfold representative
  cases bitAt x p
  · exact Or.inl (by simp)
  · exact Or.inr (by simp [xor_pair_involution])

/-- The pivot distinguishes the two members of every pair. -/
theorem pair_distinct (d x : S) (p : Coord) (hp : bitAt d p = true) :
    sxor x d ≠ x := by
  intro he
  have h := opposite_pivot d x p hp
  rw [he] at h
  cases hb : bitAt x p <;> simp [hb] at h

/-- Equality of representatives identifies exactly the two states in
the same XOR-pair, not any other states. -/
theorem representative_eq_iff (d x y : S) (p : Coord) (hp : bitAt d p = true) :
    representative d p x = representative d p y ↔ x = y ∨ x = sxor y d := by
  constructor
  · intro h
    rcases representative_recover d x p with hx|hx <;>
      rcases representative_recover d y p with hy|hy
    · exact Or.inl (hx.trans (h.trans hy.symm))
    · apply Or.inr
      have he := congrArg (fun s => sxor s d) hy
      rw [xor_pair_involution] at he
      exact hx.trans (h.trans he.symm)
    · exact Or.inr (hx.trans (congrArg (fun s => sxor s d) (h.trans hy.symm)))
    · exact Or.inl (hx.trans ((congrArg (fun s => sxor s d) h).trans hy.symm))
  · intro h
    rcases h with h|h
    · rw [h]
    · rw [h,representative_pair d y p hp]

/-- Compare projected keys only after choosing the representative.
The no-three premise applies to distinct canonical base states whose
derivative is b and whose projected key is z. It is not a proved
fact about any PH-256 round count. -/
theorem representative_fiber_upper (r n k : Nat) (d b : S)
    (pivot : Coord) (hp : bitAt d pivot = true)
    (key : S → Fin k → Bool) (z : Fin k → Bool)
    (h : ¬ ∃ ys : List S, ys.length = 3 ∧ ys.Nodup ∧
      ∀ y ∈ ys, bitAt y pivot = false ∧ diffAt r n d y = b ∧ key y = z) :
    (endpointInputs r n d b).countP (fun x =>
      @decide _ (Classical.propDecidable (key (representative d pivot x) = z))) ≤ 4 := by
  classical
  let xs := (endpointInputs r n d b).filter
    (fun x => decide (key (representative d pivot x) = z))
  let reps := xs.filter (fun y => !bitAt y pivot)
  have hxnd : xs.Nodup := List.Nodup.sublist List.filter_sublist
    (List.Nodup.sublist List.filter_sublist stateInputs_nodup)
  have hrnd : reps.Nodup := hxnd.sublist List.filter_sublist
  have hxprops (x : S) (hx : x ∈ xs) :
      diffAt r n d x = b ∧ key (representative d pivot x) = z := by
    have hh := List.mem_filter.mp hx
    exact ⟨of_decide_eq_true (List.mem_filter.mp hh.1).2,of_decide_eq_true hh.2⟩
  have hrprops (y : S) (hy : y ∈ reps) :
      bitAt y pivot = false ∧ diffAt r n d y = b ∧ key y = z := by
    have hh := List.mem_filter.mp hy
    have hz : bitAt y pivot = false := by simpa using hh.2
    have he := hxprops y hh.1
    rw [representative_fixed _ _ _ hz] at he
    exact ⟨hz,he⟩
  have hrlen : reps.length ≤ 2 := by
    apply Classical.byContradiction
    intro hn
    have hlen : 3 ≤ reps.length := by omega
    apply h
    refine ⟨reps.take 3,by rw [List.length_take,Nat.min_eq_left hlen],
      hrnd.sublist (List.take_sublist _ _),?_⟩
    intro y hy
    exact hrprops y (List.mem_of_mem_take hy)
  have hrepr (x : S) (hx : x ∈ xs) : representative d pivot x ∈ reps := by
    have he := hxprops x hx
    let y := representative d pivot x
    have hz : bitAt y pivot = false := representative_zero _ _ _ hp
    have hdiff : diffAt r n d y = b := (representative_derivative _ _ _ _ _).trans he.1
    have hkey : key (representative d pivot y) = z := by
      rw [representative_fixed _ _ _ hz]
      exact he.2
    have hys : y ∈ xs := by
      apply List.mem_filter.mpr
      refine ⟨?_,by exact decide_eq_true_eq.mpr hkey⟩
      exact List.mem_filter.mpr ⟨stateInputs_complete y,decide_eq_true_eq.mpr hdiff⟩
    exact List.mem_filter.mpr ⟨hys,by change !bitAt y pivot = true; rw [hz]; rfl⟩
  have hsub : xs ⊆ reps.flatMap (fun y => [y,sxor y d]) := by
    intro x hx
    apply List.mem_flatMap.mpr
    refine ⟨representative d pivot x,hrepr x hx,?_⟩
    rcases representative_recover d x pivot with e|e
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl e)))
  have hlen := hxnd.length_le_of_subset hsub
  rw [PheroHash.Security.PH256React.flatMap_length _ _ 2 (by intro y; rfl)] at hlen
  have hfinal : xs.length ≤ 4 := by omega
  simpa only [xs, List.countP_eq_length_filter] using hfinal

set_option exponentiation.threshold 1024 in
/-- Conditional endpoint bound for any round count (including 44).
This theorem does not establish the no-three premise. -/
theorem endpoint_target256_if_no_three_representatives (r n : Nat) (d b : S)
    (pivot : Coord) (hp : bitAt d pivot = true)
    (key : S → Fin 766 → Bool)
    (h : ∀ z : Fin 766 → Bool, ¬ ∃ ys : List S, ys.length = 3 ∧ ys.Nodup ∧
      ∀ y ∈ ys, bitAt y pivot = false ∧ diffAt r n d y = b ∧ key y = z) :
    endpointCount r n d b ≤ 2^768 := by
  have hb := endpoint_projection_upper r n 766 4 d b (fun x => key (representative d pivot x))
    (fun z => representative_fiber_upper r n 766 d b pivot hp key z (h z))
  rw [show (2:Nat)^766 * 4 = 2^768 from by
    rw [show (4:Nat) = 2^2 from rfl,← Nat.pow_add]] at hb
  exact hb

/-- Fixed-size no-three condition: three representative states and six
prefix evaluations. The condition excludes equality of their endpoints
and projections for this difference. It is a semantic statement, not
an encoded query or an UNSAT certificate. -/
theorem endpoint_target256_if_no_three (r n : Nat) (d b : S)
    (pivot : Coord) (hp : bitAt d pivot = true)
    (coords : Fin 766 → Coord)
    (h : ¬ ∃ xs : Fin 3 → S,
      (∀ i j, xs i = xs j → i = j) ∧
      (∀ i, bitAt (xs i) pivot = false) ∧
      (∀ i, diffAt r n d (xs i) = diffAt r n d (xs 0)) ∧
      (∀ i, project coords (xs i) = project coords (xs 0))) :
    endpointCount r n d b ≤ 2^768 := by
  apply endpoint_target256_if_no_three_representatives r n d b pivot hp (project coords)
  intro z hz
  obtain ⟨ys,hy,hnd,hfiber⟩ := hz
  let xs : Fin 3 → S := fun i => ys[i.val]'(by rw [hy]; exact i.isLt)
  have hf (i : Fin 3) : bitAt (xs i) pivot = false ∧ diffAt r n d (xs i) = b ∧ project coords (xs i) = z :=
    hfiber _ (List.getElem_mem (by rw [hy]; exact i.isLt))
  apply h
  refine ⟨xs,?_,fun i => (hf i).1,fun i => (hf i).2.1.trans (hf 0).2.1.symm,
    fun i => (hf i).2.2.trans (hf 0).2.2.symm⟩
  intro i j he
  apply Fin.eq_of_val_eq
  exact hnd.getElem_inj.mp he

end PheroHash.Security.PH256Representatives
