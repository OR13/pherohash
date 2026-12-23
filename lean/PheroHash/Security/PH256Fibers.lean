import PheroHash.Security.PH256Model
import PheroHash.Security.Differential

/-!
# PH-256 exact multi-round differential hull partition

An endpoint differential is the sum of the actual full-trace
fibers, all with denominator 2^1024. This identity gives a route
to aggregate upper bounds, without a Markov or independent-round
assumption. It is not a feasible enumeration or strong bound.
-/
namespace PheroHash.Security.PH256Fibers
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256Model

theorem trace_determines_endpoint (r n : Nat) (d x y : S)
    (h : trace r n d x = trace r n d y) :
    diffAt r n d x = diffAt r n d y := by
  cases n with
  | zero => rw [diffAt_zero, diffAt_zero]
  | succ n =>
    have hlast := congrFun h (⟨n, by omega⟩ : Fin (n+1))
    change observation r n d x = observation r n d y at hlast
    rw [(observation_admitted r n d x).2.2,
      (observation_admitted r n d y).2.2, hlast]

noncomputable def endpointInputs (r n : Nat) (d b : S) : List S := by
  classical
  exact stateInputs.filter (fun x => decide (diffAt r n d x = b))

noncomputable def endpointCount (r n : Nat) (d b : S) : Nat :=
  (endpointInputs r n d b).length

/-- Each realized trace label occurs in exactly one endpoint. Count its
fiber over all base states rather than conditioning on the endpoint. -/
theorem fiber_count (r n : Nat) (d b w : S) (hw : diffAt r n d w = b) :
    (endpointInputs r n d b).countP (fun x => @decide _ (Classical.propDecidable
      (trace r n d x = trace r n d w))) = traceCount r n d w := by
  classical
  unfold endpointInputs traceCount
  rw [List.countP_filter]
  apply List.countP_congr
  intro x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun e => e.1
  · intro e
    exact ⟨e, (trace_determines_endpoint r n d x w e).trans hw⟩

/-- A duplicate-free covering list of trace labels exactly partitions
the endpoint hull, without multiplying local uniform probabilities. -/
theorem endpoint_partition (r n : Nat) (d b : S)
    (ks : List (Fin n → RoundObservation))
    (nd : ks.Nodup)
    (cover : ∀ x ∈ endpointInputs r n d b, trace r n d x ∈ ks) :
    (ks.map (fun k => (endpointInputs r n d b).countP
      (fun x => @decide _ (Classical.propDecidable (trace r n d x = k))))).sum =
      endpointCount r n d b := by
  classical
  letI : DecidableEq (Fin n → RoundObservation) := fun a b => Classical.propDecidable (a = b)
  letI : BEq (Fin n → RoundObservation) := instBEqOfDecidableEq
  letI : LawfulBEq (Fin n → RoundObservation) := inferInstance
  have h := PheroHash.Security.Differential.partition_count (trace r n d)
    (endpointInputs r n d b) ks nd cover
  exact h

noncomputable def labelCount (r n : Nat) (d : S) (k : Fin n → RoundObservation) : Nat := by
  classical
  exact stateInputs.countP (fun x => decide (trace r n d x = k))

/-- The complete endpoint probability is the sum of full-space fiber
populations divided by 2^1024. Every listed label must be realized at
the endpoint, and every realized label must be listed once. -/
theorem endpoint_count_exact (r n : Nat) (d b : S)
    (ks : List (Fin n → RoundObservation))
    (nd : ks.Nodup)
    (cover : ∀ x ∈ endpointInputs r n d b, trace r n d x ∈ ks)
    (realized : ∀ k ∈ ks, ∃ w, diffAt r n d w = b ∧ trace r n d w = k) :
    (ks.map (labelCount r n d)).sum = endpointCount r n d b := by
  classical
  rw [← endpoint_partition r n d b ks nd cover]
  apply congrArg (List.sum : List Nat → Nat)
  apply List.map_congr_left
  intro k hk
  obtain ⟨w,hw,he⟩ := realized k hk
  rw [← he]
  exact (fiber_count r n d b w hw).symm

/-- An aggregate bound can sum any separately justified upper bounds
on whole fibers. A local model weight is not such a bound by itself. -/
theorem endpoint_bound_by_fibers (r n : Nat) (d b : S)
    (ks : List (Fin n → RoundObservation))
    (nd : ks.Nodup)
    (cover : ∀ x ∈ endpointInputs r n d b, trace r n d x ∈ ks)
    (realized : ∀ k ∈ ks, ∃ w, diffAt r n d w = b ∧ trace r n d w = k)
    (bound : (Fin n → RoundObservation) → Nat)
    (hb : ∀ k ∈ ks, labelCount r n d k ≤ bound k) :
    endpointCount r n d b ≤ (ks.map bound).sum := by
  rw [← endpoint_count_exact r n d b ks nd cover realized]
  clear nd cover realized
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hk := hb k (by simp)
    have hks : ∀ a ∈ ks, labelCount r n d a ≤ bound a := fun a ha => hb a (by simp [ha])
    have ht := ih hks
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The minimum of each actual round's React and Hunt populations,
and the full state-space size. No independence premise. -/
noncomputable def localUpper (n : Nat) (k : Fin n → RoundObservation) : Nat :=
  (List.ofFn (fun i => min
    (PH256React.reactCount (k i).a (k i).b)
    (PheroHash.Security.PH256Hunt.huntTraceCount (k i).b (k i).z))).foldl min (2^1024)

theorem foldMin_lower (v acc : Nat) (l : List Nat)
    (ha : v ≤ acc) (hl : ∀ x ∈ l, v ≤ x) : v ≤ l.foldl min acc := by
  induction l generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (min acc x) (Nat.le_min.mpr ⟨ha,hl x (by simp)⟩)
      (fun y hy => hl y (by simp [hy]))

theorem label_localUpper (r n : Nat) (d w : S) :
    labelCount r n d (trace r n d w) ≤ localUpper n (trace r n d w) := by
  classical
  change traceCount r n d w ≤ _
  unfold localUpper
  apply foldMin_lower
  · unfold traceCount
    exact Nat.le_trans List.countP_le_length (by rw [stateInputs_length]; exact Nat.le_refl _)
  · intro a ha
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
    rw [← hi]
    exact Nat.le_min.mpr (trace_local_counts r n d w i)

/-- One valid aggregate upper bound on the actual endpoint count,
using the strongest single-layer population in each realized fiber.
It is generally weak and needs a usable bound on the label set. -/
theorem endpoint_localUpper (r n : Nat) (d b : S)
    (ks : List (Fin n → RoundObservation))
    (nd : ks.Nodup)
    (cover : ∀ x ∈ endpointInputs r n d b, trace r n d x ∈ ks)
    (realized : ∀ k ∈ ks, ∃ w, diffAt r n d w = b ∧ trace r n d w = k) :
    endpointCount r n d b ≤ (ks.map (localUpper n)).sum := by
  apply endpoint_bound_by_fibers r n d b ks nd cover realized
  intro k hk
  obtain ⟨w,_,he⟩ := realized k hk
  rw [← he]
  exact label_localUpper _ _ _ _


noncomputable def uniqueLabels {α : Type} : List α → List α
  | [] => []
  | x::xs => by
    classical
    exact if x ∈ uniqueLabels xs then uniqueLabels xs else x :: uniqueLabels xs

theorem unique_mem {α : Type} (xs : List α) (a : α) :
    a ∈ uniqueLabels xs ↔ a ∈ xs := by
  classical
  induction xs with
  | nil => simp [uniqueLabels]
  | cons x xs ih =>
    rw [uniqueLabels]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · intro he
        rcases he with rfl | ha
        · exact (ih.mp h)
        · exact ha
    · rw [List.mem_cons, List.mem_cons, ih]


theorem unique_nodup {α : Type} (xs : List α) : (uniqueLabels xs).Nodup := by
  classical
  induction xs with
  | nil => simp [uniqueLabels]
  | cons x xs ih =>
    rw [uniqueLabels]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨h,ih⟩

noncomputable def endpointLabels (r n : Nat) (d b : S) : List (Fin n → RoundObservation) :=
  uniqueLabels ((endpointInputs r n d b).map (trace r n d))

theorem labels_cover (r n : Nat) (d b : S) (x : S)
    (hx : x ∈ endpointInputs r n d b) : trace r n d x ∈ endpointLabels r n d b :=
  (unique_mem _ _).mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem labels_realized (r n : Nat) (d b : S) (k : Fin n → RoundObservation)
    (hk : k ∈ endpointLabels r n d b) :
    ∃ w, diffAt r n d w = b ∧ trace r n d w = k := by
  classical
  obtain ⟨w,hw,he⟩ := List.mem_map.mp ((unique_mem _ _).mp hk)
  exact ⟨w, decide_eq_true_eq.mp (List.mem_filter.mp hw).2, he⟩

theorem exact_hull_count (r n : Nat) (d b : S) :
    endpointCount r n d b = ((endpointLabels r n d b).map (labelCount r n d)).sum :=
  (endpoint_count_exact _ _ _ _ _ (unique_nodup _) (labels_cover _ _ _ _)
    (labels_realized _ _ _ _)).symm

theorem actual_hull_upper (r n : Nat) (d b : S) :
    endpointCount r n d b ≤ ((endpointLabels r n d b).map (localUpper n)).sum :=
  endpoint_localUpper _ _ _ _ _ (unique_nodup _) (labels_cover _ _ _ _)
    (labels_realized _ _ _ _)


end PheroHash.Security.PH256Fibers
