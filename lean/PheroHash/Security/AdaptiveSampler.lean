import PheroHash.Security.UniformSampler

/-! Uniform sampling from adaptive pools of prescribed cardinality.
The next set of available states can depend on all previous responses,
not just deletion of those responses. This captures the cardinality
argument needed for a lazy two-sided permutation experiment. -/
namespace PheroHash.Security.AdaptiveSampler
open UniformSampler
open PH256Cut

variable {α : Type}

def paths (pool : List α → List α) (hist : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => (pool hist).flatMap fun x => (paths pool (x::hist) n).map (List.cons x)

theorem paths_length (pool : List α → List α) (N n : Nat) (hist : List α)
    (hsize : ∀ h, h.length < N → (pool h).length = N-h.length)
    (hn : hist.length+n ≤ N) :
    (paths pool hist n).length = falling (N-hist.length) n := by
  induction n generalizing hist with
  | zero => rfl
  | succ n ih =>
    rw [paths,List.length_flatMap,falling]
    have hs := hsize hist (by omega)
    have e : ((pool hist).map fun x => ((paths pool (x::hist) n).map (List.cons x)).length) =
        (pool hist).map (fun _ => falling (N-hist.length-1) n) := by
      apply List.map_congr_left
      intro x hx
      rw [List.length_map,ih (x::hist) (by simp; omega)]
      simp only [List.length_cons]
      congr 1
    rw [e]
    change ((pool hist).map (Function.const α _)).sum = _
    rw [List.map_const,List.sum_replicate_nat,hs]

theorem paths_nodup (pool : List α → List α) (n : Nat) (hist : List α)
    (hpool : ∀ h, (pool h).Nodup) : (paths pool hist n).Nodup := by
  induction n generalizing hist with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths]
    apply UniformSampler.cons_flatMap_nodup _ _ (hpool hist)
    intro x _
    exact ih _

theorem paths_count_step (pool : List α → List α) (hit : List α → α → Bool)
    (hist : List α) (n : Nat) :
    (paths pool hist (n+1)).countP (pathHit hit hist) =
      ((pool hist).map (fun x => if hit hist x then (paths pool (x::hist) n).length
        else (paths pool (x::hist) n).countP (pathHit hit (x::hist)))).sum := by
  rw [paths,List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply,List.countP_map]
  cases h : hit hist x
  · simp [h,Function.comp_def,pathHit]
  · simp [h,Function.comp_def,pathHit,List.countP_true]

/-- Union bound for an adaptive experiment with equally numerous
continuations per response. Every pool must have N minus the
number of previous responses elements, and lie in allStates.
The monitor may depend on the entire previous response history. -/
theorem union_bound (pool : List α → List α) (allStates : List α)
    (hit : List α → α → Bool) (N n D : Nat) (hist : List α)
    (limit : Nat → Nat)
    (hsize : ∀ h, h.length < N → (pool h).length = N-h.length)
    (hsub : ∀ h, (pool h).Sublist allStates)
    (hn : hist.length+n ≤ N) (hD : D+hist.length+n ≤ N+1)
    (hHit : ∀ h, allStates.countP (hit h) ≤ limit h.length) :
    (paths pool hist n).countP (pathHit hit hist)*D ≤
      (paths pool hist n).length * budget limit hist.length n := by
  induction n generalizing hist with
  | zero => simp [paths,pathHit,budget]
  | succ n ih =>
    let M := N-hist.length
    let T := falling (M-1) n
    let B := budget limit (hist.length+1) n
    let branch := fun x => if hit hist x then (paths pool (x::hist) n).length
      else (paths pool (x::hist) n).countP (pathHit hit (x::hist))
    have hs : (pool hist).length = M := hsize hist (by omega)
    have hlen : (paths pool hist (n+1)).length = M*T := by
      rw [paths_length pool N _ _ hsize hn,falling]
    have htail (x : α) : (paths pool (x::hist) n).length = T := by
      rw [paths_length pool N _ _ hsize (by simp; omega)]
      simp only [List.length_cons]
      unfold T M
      congr 1
    rw [paths_count_step,hlen]
    change ((pool hist).map branch).sum*D ≤ M*T*budget limit hist.length (n+1)
    have hbranch : ∀ x ∈ pool hist, branch x*D ≤ (if hit hist x then T*D else T*B) := by
      intro x hx
      by_cases hh : hit hist x = true
      · simp [branch,hh,htail]
      · simp only [branch,ite_eq_right hh]
        have hnext := ih (x::hist) (by simp; omega) (by simp; omega)
        rw [htail] at hnext
        exact hnext
    have hbound := UniformSampler.branch_sum_bound (pool hist) (hit hist) branch T D (T*B) hbranch
    rw [hs] at hbound
    have hcount : (pool hist).countP (hit hist) ≤ limit hist.length :=
      Nat.le_trans (hsub hist).countP_le (hHit hist)
    have hdm : D ≤ M := by dsimp [M]; omega
    have hfirst : (pool hist).countP (hit hist)*(T*D) ≤ M*T*(limit hist.length) := by
      calc
        _ ≤ (limit hist.length)*(T*D) := Nat.mul_le_mul_right _ hcount
        _ ≤ (limit hist.length)*(T*M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdm)
        _ = M*T*(limit hist.length) := by ac_rfl
    calc
      _ ≤ (pool hist).countP (hit hist)*(T*D) + M*(T*B) := hbound
      _ ≤ M*T*(limit hist.length) + M*(T*B) := Nat.add_le_add_right hfirst _
      _ = M*T*budget limit hist.length (n+1) := by
        rw [budget,Nat.mul_add,Nat.mul_assoc M T B]

end PheroHash.Security.AdaptiveSampler
