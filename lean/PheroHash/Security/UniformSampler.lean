import PheroHash.Security.PH256Cut

/-! Finite ordered sampling without replacement, with a rigorous union
bound for a history-dependent bad-event monitor. This is a concrete
counting model for uniform fresh outputs, not a proof that any fixed
permutation behaves like it. -/
namespace PheroHash.Security.UniformSampler
open PheroHash.Security.PH256Cut
open PheroHash.Security.PH256React

variable {α : Type} [BEq α] [LawfulBEq α]

def falling : Nat → Nat → Nat
  | _, 0 => 1
  | m, n+1 => m * falling (m-1) n

def paths (pool : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => pool.flatMap fun x => (paths (pool.erase x) n).map (List.cons x)

theorem paths_length (n : Nat) (pool : List α) :
    (paths pool n).length = falling pool.length n := by
  induction n generalizing pool with
  | zero => rfl
  | succ n ih =>
    rw [paths,List.length_flatMap,falling]
    have e : (pool.map fun x => ((paths (pool.erase x) n).map (List.cons x)).length) =
        pool.map (fun _ => falling (pool.length-1) n) := by
      apply List.map_congr_left
      intro x hx
      rw [List.length_map,ih,List.length_erase_of_mem hx]
    rw [e]
    change (pool.map (Function.const α _)).sum = _
    rw [List.map_const,List.sum_replicate_nat]

def pathHit (hit : List α → α → Bool) (seen : List α) : List α → Bool
  | [] => false
  | x::xs => hit seen x || pathHit hit (x::seen) xs

def budget (B : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => B k + budget B (k+1) n

theorem path_count_step (hit : List α → α → Bool) (seen pool : List α) (n : Nat) :
    (paths pool (n+1)).countP (pathHit hit seen) =
      (pool.map (fun x => if hit seen x then falling (pool.length-1) n
        else (paths (pool.erase x) n).countP (pathHit hit (x::seen)))).sum := by
  rw [paths,List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply,List.countP_map]
  cases h : hit seen x
  · simp [h,Function.comp_def,pathHit]
  · simp [h,Function.comp_def,pathHit,List.countP_true,paths_length,List.length_erase_of_mem hx]

omit [BEq α] [LawfulBEq α] in
theorem branch_sum_bound (xs : List α) (p : α → Bool) (f : α → Nat) (T D R : Nat)
    (h : ∀ x ∈ xs, f x*D ≤ (if p x then T*D else R)) :
    (xs.map f).sum*D ≤ xs.countP p*(T*D) + xs.length*R := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,Nat.add_mul,List.countP_cons,List.length_cons,Nat.one_mul]
    cases hp : p a <;> simp_all <;> omega

/-- If each possible next sample has a bad-count upper bound of
a function of the history length, the full path count satisfies an exact
integer union bound. D is any common lower bound on the number of
remaining choices at every step. No independence between bad events
is used. The sample-path space is symbolic, not enumerated in practice. -/
theorem path_union_bound (hit : List α → α → Bool) (allStates pool seen : List α)
    (n D : Nat) (limit : Nat → Nat) (hsub : pool.Sublist allStates)
    (hn : n ≤ pool.length) (hD : D+n ≤ pool.length+1)
    (hHit : ∀ hist : List α, allStates.countP (hit hist) ≤ limit hist.length) :
    (paths pool n).countP (pathHit hit seen)*D ≤
      (paths pool n).length * budget limit seen.length n := by
  induction n generalizing pool seen with
  | zero => simp [paths,pathHit,budget]
  | succ n ih =>
    let M := pool.length
    let T := falling (M-1) n
    let B := budget limit (seen.length+1) n
    let branch := fun x => if hit seen x then T
      else (paths (pool.erase x) n).countP (pathHit hit (x::seen))
    have hlen : (paths pool (n+1)).length = M*T := by
      rw [paths_length,falling]
    rw [path_count_step,hlen]
    change (pool.map branch).sum*D ≤ M*T*budget limit seen.length (n+1)
    have hbranch : ∀ x ∈ pool, branch x*D ≤ (if hit seen x then T*D else T*B) := by
      intro x hx
      by_cases hh : hit seen x = true
      · simp [branch,hh]
      · simp only [branch,ite_eq_right hh]
        have hsize : (pool.erase x).length = M-1 := List.length_erase_of_mem hx
        have hpool := (List.erase_sublist (a := x) (l := pool)).trans hsub
        have hnext := ih (pool.erase x) (x::seen) hpool
          (by rw [hsize]; dsimp [M]; omega)
          (by rw [hsize]; dsimp [M]; omega)
        rw [paths_length,hsize] at hnext
        exact hnext
    have hbound := branch_sum_bound pool (hit seen) branch T D (T*B) hbranch
    have hcount : pool.countP (hit seen) ≤ limit seen.length :=
      Nat.le_trans hsub.countP_le (hHit seen)
    have hdm : D ≤ M := by dsimp [M]; omega
    have hfirst : pool.countP (hit seen)*(T*D) ≤ M*T*(limit seen.length) := by
      calc
        _ ≤ (limit seen.length)*(T*D) := Nat.mul_le_mul_right _ hcount
        _ ≤ (limit seen.length)*(T*M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdm)
        _ = M*T*(limit seen.length) := by ac_rfl
    calc
      _ ≤ pool.countP (hit seen)*(T*D) + M*(T*B) := hbound
      _ ≤ M*T*(limit seen.length) + M*(T*B) := Nat.add_le_add_right hfirst _
      _ = M*T*budget limit seen.length (n+1) := by
        rw [budget,Nat.mul_add,Nat.mul_assoc M T B]

omit [BEq α] [LawfulBEq α] in
theorem cons_flatMap_nodup (pool : List α) (F : α → List (List α))
    (hp : pool.Nodup) (hf : ∀ a ∈ pool, (F a).Nodup) :
    (pool.flatMap fun a => (F a).map (List.cons a)).Nodup := by
  induction pool with
  | nil => simp
  | cons a pool ih =>
    obtain ⟨ha,hp'⟩ := List.nodup_cons.mp hp
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun x y h e => h (List.cons.inj e).2) (hf a (by simp)),
      ih hp' (fun b hb => hf b (by simp [hb])),?_⟩
    intro x hx y hy heq
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hy
    exact ha ((List.cons.inj heq).1 ▸ hb)

theorem paths_nodup (n : Nat) (pool : List α) (hp : pool.Nodup) :
    (paths pool n).Nodup := by
  induction n generalizing pool with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths]
    apply cons_flatMap_nodup pool _ hp
    intro x _
    exact ih _ (hp.erase x)

theorem paths_mem_iff (n : Nat) (pool path : List α) (hp : pool.Nodup) :
    path ∈ paths pool n ↔ path.length = n ∧ path.Nodup ∧ path ⊆ pool := by
  induction n generalizing pool path with
  | zero => cases path <;> simp [paths]
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨x,hx,hrest⟩ := List.mem_flatMap.mp h
      obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hrest
      obtain ⟨hl,hn,hs⟩ := (ih (pool.erase x) xs (hp.erase x)).mp hxs
      refine ⟨by simp [hl],List.nodup_cons.mpr ⟨?_,hn⟩,?_⟩
      · intro e
        exact ((hp.mem_erase_iff).mp (hs e)).1 rfl
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact ((hp.mem_erase_iff).mp (hs hy)).2
    · rintro ⟨hl,hn,hsub⟩
      cases path with
      | nil => simp at hl
      | cons x xs =>
        obtain ⟨hx,hn'⟩ := List.nodup_cons.mp hn
        apply List.mem_flatMap.mpr
        refine ⟨x,hsub (by simp),List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
        apply (ih (pool.erase x) xs (hp.erase x)).mpr
        refine ⟨by simpa using hl,hn',?_⟩
        intro y hy
        exact (hp.mem_erase_iff).mpr ⟨fun e => hx (e ▸ hy),hsub (by simp [hy])⟩

/-- Exact arithmetic progression for the rate+capacity monitor with
k initial history labels and C the size of one projection fiber. -/
theorem budget_linear (C k n : Nat) (hk : 0 < k) :
    budget (fun j => j*(C+C)) k n = n*(2*k+n-1)*C := by
  induction n generalizing k with
  | zero => simp [budget]
  | succ n ih =>
    rw [budget,ih (k+1) (by omega),
      show 2*(k+1)+n-1 = 2*k+n+1 by omega,
      show 2*k+(n+1)-1 = 2*k+n by omega]
    simp only [Nat.two_mul,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_one]
    ac_rfl

theorem budget_constant (C k n : Nat) :
    budget (fun _ => C) k n = n*C := by
  induction n generalizing k with
  | zero => simp [budget]
  | succ n ih =>
    rw [budget,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

omit [LawfulBEq α] in
theorem sum_if_eq (pool : List α) (x : α) (T : Nat) :
    (pool.map (fun y => if y == x then T else 0)).sum = pool.count x*T := by
  induction pool with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons]
    cases y == x <;> simp [Nat.add_mul,Nat.add_comm]

/-- A fixed admissible q-prefix has the same number of completions
regardless of its values. This proves the uniformity of prefixes of
a uniformly sampled ordered permutation, without replacement. -/
theorem paths_prefix_count (q t : Nat) (pool pre : List α) (hp : pool.Nodup)
    (hm : pre ∈ paths pool q) :
    (paths pool (q+t)).countP (fun xs => xs.take q == pre) =
      falling (pool.length-q) t := by
  induction q generalizing pool pre with
  | zero =>
    have h := (paths_mem_iff 0 pool pre hp).mp hm
    have he : pre = [] := by simpa using h.1
    subst pre
    simp only [Nat.zero_add,List.take_zero,beq_self_eq_true,List.countP_true,Nat.sub_zero,paths_length]
  | succ q ih =>
    obtain ⟨x,hx,hrest⟩ := List.mem_flatMap.mp hm
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hrest
    have e : q+1+t = (q+t)+1 := by omega
    rw [e,paths,List.countP_flatMap]
    let T := falling (pool.length-(q+1)) t
    have hmap : (pool.map (List.countP (fun ys => ys.take (q+1) == x::xs) ∘
        (fun y => (paths (pool.erase y) (q+t)).map (List.cons y)))) =
        pool.map (fun y => if y == x then T else 0) := by
      apply List.map_congr_left
      intro y hy
      simp only [Function.comp_apply,List.countP_map,Function.comp_def,List.take_succ_cons,List.cons_beq_cons]
      by_cases h : y = x
      · subst y
        simp only [beq_self_eq_true,Bool.true_and,↓reduceIte]
        have v := ih (pool.erase x) xs (hp.erase x) hxs
        rw [List.length_erase_of_mem hx,show pool.length-1-q = pool.length-(q+1) by omega] at v
        exact v
      · have hb : (y == x) = false := by simpa using h
        simp [hb]
    rw [hmap,sum_if_eq,hp.count,ite_eq_left hx,Nat.one_mul]

end PheroHash.Security.UniformSampler
