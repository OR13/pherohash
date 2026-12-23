import PheroHash.Security.PH256Fibers
import PheroHash.Security.PH256WindowBounds

/-!
# Actual differential hulls via a cut

Partition by the intermediate difference rather than the entire gate
trace. A cut fiber is an intersection of two subsets of the same middle
state space: one arriving from the prefix, one satisfying the suffix.
Its cardinality is bounded by the smaller marginal, not the product.
-/
namespace PheroHash.Security.PH256Cut
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256Model
open PheroHash.Security.PH256Fibers
open PheroHash.Security.PH256WindowBounds

theorem diffAt_shift (r m n : Nat) (d x : S) :
    diffAt r (m+n) d x =
      diffAt (r+m) n (diffAt r m d x) (runPrefix r m x) :=
  congrArg RoundObservation.a (observation_shift r m n d x)

noncomputable def cutCount (r m n : Nat) (d b c : S) : Nat := by
  classical
  exact (endpointInputs r (m+n) d b).countP
    (fun x => decide (diffAt r m d x = c))

theorem endpoint_countP (r n : Nat) (d b : S) :
    endpointCount r n d b =
      stateInputs.countP (fun x => @decide _ (Classical.propDecidable (diffAt r n d x = b))) := by
  classical
  simp [endpointCount,endpointInputs,List.countP_eq_length_filter]

theorem cut_countP (r m n : Nat) (d b c : S) :
    cutCount r m n d b c = stateInputs.countP
      (fun x => @decide _ (Classical.propDecidable (diffAt r (m+n) d x = b ∧ diffAt r m d x = c))) := by
  classical
  unfold cutCount endpointInputs
  rw [List.countP_filter]
  apply List.countP_congr
  intro x hx
  simp [and_comm]

/-- The cut is a genuine joint constraint on a common base state. -/
theorem joint_count_exact (r m n : Nat) (d b c : S) :
    cutCount r m n d b c = stateInputs.countP
      (fun x => @decide _ (Classical.propDecidable
        (diffAt r m d x = c ∧ diffAt (r+m) n c (runPrefix r m x) = b))) := by
  rw [cut_countP]
  apply List.countP_congr
  intro x hx
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hb,hc⟩
    refine ⟨hc,?_⟩
    rw [diffAt_shift, hc] at hb
    exact hb
  · rintro ⟨hc,hb⟩
    refine ⟨?_,hc⟩
    rw [diffAt_shift,hc]
    exact hb

theorem countP_mono {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have he := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem cut_prefix_bound (r m n : Nat) (d b c : S) :
    cutCount r m n d b c ≤ endpointCount r m d c := by
  rw [joint_count_exact,endpoint_countP]
  apply countP_mono
  intro x hx hp
  simp only [decide_eq_true_eq] at hp ⊢
  exact hp.1

/-- Prefix bijectivity is enough to transport the suffix marginal back
to the original uniform base state. No Markov assumption is required. -/
theorem cut_suffix_bound (r m n : Nat) (d b c : S) :
    cutCount r m n d b c ≤ endpointCount (r+m) n c b := by
  classical
  rw [joint_count_exact,endpoint_countP]
  let p : S → Bool := fun x => decide (diffAt (r+m) n c x = b)
  change _ ≤ stateInputs.countP p
  rw [← (prefix_enum r m).countP_eq p,List.countP_map]
  apply countP_mono
  intro x hx hp
  simp only [decide_eq_true_eq] at hp
  change p (runPrefix r m x) = true
  simpa [p] using hp.2

theorem cut_min_bound (r m n : Nat) (d b c : S) :
    cutCount r m n d b c ≤ min (endpointCount r m d c) (endpointCount (r+m) n c b) :=
  Nat.le_min.mpr ⟨cut_prefix_bound _ _ _ _ _ _,cut_suffix_bound _ _ _ _ _ _⟩

/-- Every endpoint input contributes to exactly one intermediate
difference. A duplicate-free superset of realized cut labels suffices
for the exact sum, so labels known impossible can be dropped. -/
theorem cut_partition (r m n : Nat) (d b : S) (cs : List S)
    (nd : cs.Nodup)
    (cover : ∀ x ∈ endpointInputs r (m+n) d b, diffAt r m d x ∈ cs) :
    (cs.map (cutCount r m n d b)).sum = endpointCount r (m+n) d b := by
  classical
  letI : DecidableEq S := fun a b => Classical.propDecidable (a = b)
  letI : BEq S := instBEqOfDecidableEq
  letI : LawfulBEq S := inferInstance
  exact PheroHash.Security.Differential.partition_count (diffAt r m d)
    (endpointInputs r (m+n) d b) cs nd cover

theorem sum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- The complete endpoint hull is bounded by a sum over middle
differences of the minimum of two independently justified marginal
population bounds. This does not assume independent prefix/suffix
differences and avoids enumerating entire gate traces. -/
theorem endpoint_cut_upper (r m n : Nat) (d b : S) (cs : List S)
    (nd : cs.Nodup)
    (cover : ∀ x ∈ endpointInputs r (m+n) d b, diffAt r m d x ∈ cs)
    (pre post : S → Nat)
    (hp : ∀ c ∈ cs, endpointCount r m d c ≤ pre c)
    (hq : ∀ c ∈ cs, endpointCount (r+m) n c b ≤ post c) :
    endpointCount r (m+n) d b ≤ (cs.map (fun c => min (pre c) (post c))).sum := by
  rw [← cut_partition r m n d b cs nd cover]
  apply sum_map_le
  intro c hc
  exact Nat.le_min.mpr
    ⟨Nat.le_trans (cut_prefix_bound _ _ _ _ _ _) (hp c hc),
     Nat.le_trans (cut_suffix_bound _ _ _ _ _ _) (hq c hc)⟩

theorem endpoint_cut_all (r m n : Nat) (d b : S) :
    endpointCount r (m+n) d b ≤
      (stateInputs.map (fun c => min (endpointCount r m d c)
        (endpointCount (r+m) n c b))).sum :=
  endpoint_cut_upper r m n d b stateInputs stateInputs_nodup
    (fun x _ => stateInputs_complete (diffAt r m d x))
    (fun c => endpointCount r m d c) (fun c => endpointCount (r+m) n c b)
    (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)

/-- Inclusion-exclusion upper bound, with no independence premise. -/
theorem countP_intersection {α : Type} (xs : List α) (p q : α → Bool) :
    xs.countP p + xs.countP q ≤ xs.length + xs.countP (fun x => p x && q x) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.countP_cons,List.length_cons]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

/-- A finite selected set of middle differences partitions precisely
the inputs whose middle difference is selected, even if other
possible differences are not known. -/
theorem selected_partition {α β : Type} [DecidableEq β] (xs : List α) (cs : List β)
    (label : α → β) (nd : cs.Nodup) :
    (cs.map (fun c => xs.countP (fun x => decide (label x = c)))).sum =
      xs.countP (fun x => decide (label x ∈ cs)) := by
  letI : BEq β := instBEqOfDecidableEq
  letI : LawfulBEq β := inferInstance
  let ys := xs.filter (fun x => decide (label x ∈ cs))
  have hp := PheroHash.Security.Differential.partition_count label ys cs nd
    (fun x hx => by
      have h := (List.mem_filter.mp hx).2
      exact of_decide_eq_true h)
  have he : (cs.map (fun c => ys.countP (fun x => label x == c))) =
      (cs.map (fun c => xs.countP (fun x => decide (label x = c)))) := by
    apply List.map_congr_left
    intro c hc
    dsimp only [ys]
    rw [List.countP_filter]
    apply List.countP_congr
    intro x hx
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨fun h => h.1,fun h => ⟨h,h.symm ▸ hc⟩⟩
  rw [← he,hp]
  exact List.countP_eq_length_filter.symm

theorem prefix_selected (r m : Nat) (d : S) (cs : List S) (nd : cs.Nodup) :
    (cs.map (endpointCount r m d)).sum =
      stateInputs.countP (fun x => @decide _ (Classical.propDecidable (diffAt r m d x ∈ cs))) := by
  classical
  rw [show (cs.map (endpointCount r m d)) =
      cs.map (fun c => stateInputs.countP (fun x => decide (diffAt r m d x = c))) from by
        apply List.map_congr_left
        intro c _
        exact endpoint_countP _ _ _ _]
  rw [selected_partition stateInputs cs (diffAt r m d) nd]
  apply List.countP_congr
  intro x hx
  simp only [decide_eq_true_eq]

theorem cut_selected (r m n : Nat) (d b : S) (cs : List S) (nd : cs.Nodup) :
    (cs.map (cutCount r m n d b)).sum =
      stateInputs.countP (fun x => @decide _ (Classical.propDecidable (diffAt r (m+n) d x = b))
        && @decide _ (Classical.propDecidable (diffAt r m d x ∈ cs))) := by
  classical
  have h := selected_partition (endpointInputs r (m+n) d b) cs (diffAt r m d) nd
  change (cs.map (cutCount r m n d b)).sum = _ at h
  rw [h]
  unfold endpointInputs
  rw [List.countP_filter]
  apply List.countP_congr
  intro x hx
  simp [and_comm]

/-- Incrementally improve a bound on the complete endpoint without
enumerating every possible middle difference. For each selected cut,
independently certified prefix lower counts and suffix upper counts
give a deficit in the full endpoint population. Unknown cuts are
conservatively counted as unrestricted. -/
theorem endpoint_partial_deficit (r m n : Nat) (d b : S) (cs : List S)
    (nd : cs.Nodup) (lo hi : S → Nat)
    (hl : ∀ c ∈ cs, lo c ≤ endpointCount r m d c)
    (hh : ∀ c ∈ cs, endpointCount (r+m) n c b ≤ hi c) :
    endpointCount r (m+n) d b + (cs.map lo).sum ≤
      2^1024 + (cs.map hi).sum := by
  classical
  have h := countP_intersection stateInputs
    (fun x => @decide _ (Classical.propDecidable (diffAt r (m+n) d x = b)))
    (fun x => @decide _ (Classical.propDecidable (diffAt r m d x ∈ cs)))
  rw [← endpoint_countP,← prefix_selected r m d cs nd,← cut_selected r m n d b cs nd,
    stateInputs_length] at h
  have hpre := sum_map_le cs lo (endpointCount r m d) hl
  have hpost := sum_map_le cs (cutCount r m n d b) hi
    (fun c hc => Nat.le_trans (cut_suffix_bound _ _ _ _ _ _) (hh c hc))
  omega

end PheroHash.Security.PH256Cut
