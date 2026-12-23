import PheroHash.Security.PH256FoldedDiff

/-! Packing disjoint radius-one neighborhoods in the row-6 Boolean cube.
No independence or probabilistic assumptions enter the fiber count. -/
namespace PheroHash.Security.PH256CapacityPacking
open PheroHash.General
open PheroHash.Security.LocalCounts
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256FoldedDiff
open PheroHash.Security.PH256CapacitySupport

/-- A family of injective maps with disjoint images gives a packing bound. -/
theorem packing_nodup {α β : Type} (xs : List α) (ys : List β) (shift : β → α → α)
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hinj : ∀ t a b, shift t a = shift t b → a = b)
    (hsep : ∀ t ∈ ys, ∀ u ∈ ys, t ≠ u → ∀ a ∈ xs, ∀ b ∈ xs, shift t a ≠ shift u b) :
    (ys.flatMap fun t => xs.map (shift t)).Nodup := by
  induction ys with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨ht,hts⟩ := List.nodup_cons.mp hy
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun a b h e => h (hinj t a b e)) hx,
      ih hts (fun t ht u hu => hsep t (by simp [ht]) u (by simp [hu])),?_⟩
    intro a ha b hb e
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,hu,hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hb'
    exact hsep t (by simp) u (by simp [hu]) (fun z => ht (z ▸ hu)) x hx' y hy' e

abbrev Cube := Fin 64 → Bool
def rowOf (f : Cube) : Row 8 := fun p => f (cellIndex p)
def cap (n : Nat) (f : Cube) := PH256.capacity (runPrefix 0 n (row6 (rowOf f)))

def shift (t : Option (Fin 64)) (f : Cube) : Cube :=
  fun i => f i ^^ (t == some i)

def tags : List (Option (Fin 64)) := none :: (List.finRange 64).map some

theorem tags_nd : tags.Nodup := by
  simp only [tags,List.nodup_cons]
  refine ⟨by simp, List.Pairwise.map _ (fun a b h e => h (Option.some.inj e)) (List.nodup_finRange 64)⟩

theorem shift_involution (t : Option (Fin 64)) (f : Cube) : shift t (shift t f) = f := by
  funext i
  unfold shift
  cases h : (t == some i) <;> cases f i <;> rfl

theorem shift_inj (t : Option (Fin 64)) (a b : Cube) (h : shift t a = shift t b) : a = b := by
  have e := congrArg (shift t) h
  simpa only [shift_involution] using e

def mask (t : Option (Fin 64)) : List Nat :=
  match t with
  | none => []
  | some i => [384+i.val]

theorem row_shift (t : Option (Fin 64)) (f : Cube) :
    row6 (rowOf (shift t f)) = Mask.flipState (mask t) (row6 (rowOf f)) := by
  funext j p
  cases t with
  | none => simp [row6,rowOf,shift,mask,Mask.flipState]
  | some i =>
    by_cases h : j = 6
    · subst j
      simp [row6,rowOf,shift,mask,Mask.flipState]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro e; subst i; rfl
      · intro e; apply Fin.ext; omega
    · have hn : j.val ≠ 6 := by intro e; apply h; exact Fin.ext e
      have hp : j.val * 64 + (cellIndex p).val ≠ 384+i.val := by omega
      simp [row6,mask,Mask.flipState,h,hp]

theorem row_double_shift (t u : Option (Fin 64)) (ht : t ≠ u) (f : Cube) :
    row6 (rowOf (shift t (shift u f))) =
      Mask.flipState (mask t ++ mask u) (row6 (rowOf f)) := by
  rw [row_shift t, row_shift u]
  funext j p
  let b := j.val*64+(cellIndex p).val
  have hd : ¬ (b ∈ mask t ∧ b ∈ mask u) := by
    cases t <;> cases u <;> simp_all [mask,Fin.ext_iff]
  change ((row6 (rowOf f) j p ^^ (mask u).contains b) ^^ (mask t).contains b) =
    (row6 (rowOf f) j p ^^ (mask t ++ mask u).contains b)
  rw [List.contains_append]
  have ht' : ¬ ((mask t).contains b = true ∧ (mask u).contains b = true) := by simpa using hd
  cases e : (mask t).contains b <;> cases e' : (mask u).contains b <;>
    cases h : row6 (rowOf f) j p <;> simp_all

noncomputable def cubeInputs : List Cube := assignments bools 64

theorem cubeInputs_length : cubeInputs.length = 2^64 := by
  rw [cubeInputs, assignments_length]
  rfl

theorem cubeInputs_nd : cubeInputs.Nodup := assignments_nodup bools bools_nodup _

noncomputable def fiber (n : Nat) (c : Cube) : List Cube := by
  classical
  exact cubeInputs.filter (fun a => decide (cap n a = cap n c))

/-- Any certified set of pairwise separated neighborhood directions yields
a uniform fiber cardinality upper bound. The certificate premise ranges
over all bases, even when a capacity value is chosen adversarially. -/
theorem fiber_packing (n : Nat) (c : Cube) (ts : List (Option (Fin 64)))
    (nd : ts.Nodup)
    (sep : ∀ t ∈ ts, ∀ u ∈ ts, t ≠ u → ∀ f, cap n f ≠ cap n (shift t (shift u f))) :
    ts.length * (fiber n c).length ≤ 2^64 := by
  classical
  let xs := fiber n c
  have hx : xs.Nodup := List.Pairwise.filter _ cubeInputs_nd
  have hcap : ∀ a ∈ xs, cap n a = cap n c := by
    intro a ha
    simpa [xs,fiber] using (List.mem_filter.mp ha).2
  have hn := packing_nodup xs ts shift hx nd shift_inj (by
    intro t ht u hu htu a ha b hb e
    have he := congrArg (shift t) e
    rw [shift_involution] at he
    apply (sep t ht u hu htu b)
    rw [← he,hcap a ha,hcap b hb])
  have hsub : (ts.flatMap fun t => xs.map (shift t)) ⊆ cubeInputs := by
    intro a _
    exact assignments_complete bools bools_complete 64 a
  have hl := hn.length_le_of_subset hsub
  rw [flatMap_length _ _ xs.length (by intro t; simp),cubeInputs_length] at hl
  simpa [xs] using hl

/-- All one- and two-bit directions give 65 disjoint points per fiber
member, improving the maximum uniform fiber fraction to 1/65. -/
theorem row6_radius_one_bound (c : Cube)
    (certs : Option (Fin 64) → Option (Fin 64) → String)
    (hc : ∀ t u : Option (Fin 64), t ≠ u →
      Std.Tactic.BVDecide.Reflect.verifyCert
        (Mask.formula 384 448 (mask t ++ mask u) 2) (certs t u) = true) :
    65 * (fiber 2 c).length ≤ 2^64 := by
  have h := fiber_packing 2 c tags tags_nd (by
    intro t ht u hu hne f
    unfold cap
    rw [row_double_shift t u hne f]
    exact Mask.diff_certificate 384 448 (mask t ++ mask u) 2 (by decide)
      (certs t u) (hc t u hne) _ (PheroHash.Security.PH256CapacityEncoder.row6_slice _))
  simpa [tags] using h

/-- Only 64 singleton and 2016 unordered two-bit certificates are
needed; reversal of a mask produces exactly the same CNF. -/
theorem row6_unordered_bound (c : Cube)
    (one : Fin 64 → String) (two : Fin 64 → Fin 64 → String)
    (h1 : ∀ i : Fin 64, Std.Tactic.BVDecide.Reflect.verifyCert
       (Mask.formula 384 448 [384+i.val] 2) (one i) = true)
    (h2 : ∀ i j : Fin 64, i < j → Std.Tactic.BVDecide.Reflect.verifyCert
       (Mask.formula 384 448 [384+i.val,384+j.val] 2) (two i j) = true) :
    65 * (fiber 2 c).length ≤ 2^64 := by
  let certs := fun (t u : Option (Fin 64)) => match t,u with
    | none, none => ""
    | none, some i | some i, none => one i
    | some i, some j => if i < j then two i j else two j i
  apply row6_radius_one_bound c certs
  intro t u hn
  cases t with
  | none =>
    cases u with
    | none => exact False.elim (hn rfl)
    | some i => exact h1 i
  | some i =>
    cases u with
    | none => exact h1 i
    | some j =>
      have hij : i ≠ j := fun e => hn (congrArg some e)
      by_cases h : i < j
      · simpa [certs,mask,h] using h2 i j h
      · have hji : j < i := by
          have he : i.val ≠ j.val := fun e => hij (Fin.ext e)
          change ¬ i.val < j.val at h
          exact Nat.lt_of_le_of_ne (by omega) (Ne.symm he)
        have hp := Mask.formula_perm 384 448 2 [384+i.val,384+j.val]
          [384+j.val,384+i.val] (List.Perm.swap _ _ [])
        simpa [certs,mask,h,hp] using h2 j i hji

/-- Exact count of ordered capacity-equal pairs, including the diagonal. -/
noncomputable def collisionPairs (n : Nat) : Nat :=
  (cubeInputs.map fun c => (fiber n c).length).sum

theorem sum_scaled_bound {α : Type} (xs : List α) (f : α → Nat) (k m : Nat)
    (h : ∀ x ∈ xs, k * f x ≤ m) :
    k * (xs.map f).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul]
    omega

/-- Uniform independent inputs on this restricted cube collide with
probability at most 1/65, including identical inputs. This says nothing
about the work of finding a chosen collision, or the full 44 rounds. -/
theorem row6_uniform_pair_bound
    (one : Fin 64 → String) (two : Fin 64 → Fin 64 → String)
    (h1 : ∀ i : Fin 64, Std.Tactic.BVDecide.Reflect.verifyCert
       (Mask.formula 384 448 [384+i.val] 2) (one i) = true)
    (h2 : ∀ i j : Fin 64, i < j → Std.Tactic.BVDecide.Reflect.verifyCert
       (Mask.formula 384 448 [384+i.val,384+j.val] 2) (two i j) = true) :
    65 * (cubeInputs.map fun c => (fiber 2 c).length).sum ≤ 2^128 := by
  exact (calc
    65 * (cubeInputs.map fun c => (fiber 2 c).length).sum ≤
        cubeInputs.length * 2^64 :=
      sum_scaled_bound cubeInputs (fun c => (fiber 2 c).length) 65 (2^64)
        (fun c _ => row6_unordered_bound c one two h1 h2)
    _ = 2^128 := by rw [cubeInputs_length, ← Nat.pow_add])

end PheroHash.Security.PH256CapacityPacking
