import PheroHash.Research.ParameterizedSIS

/-! Finite, exact counting model for uniform public coefficients using
rejection sampling. Draw independent uniform words from [0,N), with
N=2^w >= q. Accept the first word below q and otherwise abort after t
draws. All unused suffix draws are counted, so the sample space has
exactly N^t equally likely outcomes. Failure is explicit (never reduced
modulo q or replaced with a default coefficient). -/
namespace PheroHash.Research.PublicSampling

/-- Split a uniform word into one accepted value or one rejected
label. Bijection ensures the q accepted and N-q rejected branches
in the counting model really are equally numerous individual draws. -/
def splitWord (x : Fin N) (q : Nat) : Sum (Fin q) (Fin (N-q)) :=
  if h : x.val < q then .inl ⟨x.val,h⟩ else .inr ⟨x.val-q,by
    have hx := x.isLt
    omega⟩

def joinWord (hq : q ≤ N) : Sum (Fin q) (Fin (N-q)) → Fin N
  | .inl a => ⟨a.val,by have h := a.isLt; omega⟩
  | .inr r => ⟨q+r.val,by have h := r.isLt; omega⟩

theorem join_split (hq : q ≤ N) (x : Fin N) :
    joinWord hq (splitWord x q) = x := by
  unfold splitWord
  split
  · rfl
  · apply Fin.ext
    simp [joinWord]
    omega

theorem split_join (hq : q ≤ N) (x : Sum (Fin q) (Fin (N-q))) :
    splitWord (joinWord hq x) q = x := by
  cases x with
  | inl a => simp [splitWord,joinWord,a.isLt]
  | inr r => simp [splitWord,joinWord,show ¬ q+r.val < q by omega]

def outcomes (N q : Nat) : Nat → List (Option (Fin q))
  | 0 => [none]
  | t+1 =>
    (List.finRange q).flatMap (fun v => List.replicate (N^t) (some v)) ++
      (List.replicate (N-q) (outcomes N q t)).flatten

theorem copies_count {α : Type} (xs : List α) (p : α → Bool) (k : Nat) :
    ((List.replicate k xs).flatten).countP p = k * xs.countP p := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,List.countP_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_length {α : Type} (xs : List α) (k : Nat) :
    ((List.replicate k xs).flatten).length = k * xs.length := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

theorem repeat_count {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) (k : Nat) :
    (xs.flatMap (fun x => List.replicate k (f x))).countP p =
      k * xs.countP (p ∘ f) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.countP_append,List.countP_replicate,List.countP_cons,ih,
      Function.comp_apply,Nat.mul_add]
    split <;> simp_all [Nat.add_comm]

theorem repeat_length {α β : Type} (xs : List α) (f : α → β) (k : Nat) :
    (xs.flatMap (fun x => List.replicate k (f x))).length = k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add,Nat.add_comm]

theorem one_count (v : Fin q) :
    (List.finRange q).countP (fun x => decide (x = v)) = 1 := by
  change (List.finRange q).count v = 1
  rw [List.Nodup.count (List.nodup_finRange q)]
  simp

theorem outcomes_length (N q t : Nat) (hq : q ≤ N) :
    (outcomes N q t).length = N^t := by
  induction t with
  | zero => simp [outcomes]
  | succ t ih =>
    simp only [outcomes,List.length_append,repeat_length,List.length_finRange,copies_length,ih,Nat.pow_succ]
    rw [Nat.mul_comm (N-q),← Nat.mul_add,show q+(N-q)=N by omega]

/-- Number of equally likely draw strings yielding any particular residue. -/
def mass (N q : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => N^t + (N-q)*mass N q t

theorem accepted_count (N q t : Nat) (v : Fin q) :
    (outcomes N q t).countP (fun x => decide (x = some v)) = mass N q t := by
  induction t with
  | zero => simp [outcomes,mass]
  | succ t ih =>
    simp only [outcomes,List.countP_append,repeat_count,copies_count,ih,mass,Function.comp_def]
    have h : (List.finRange q).countP (fun x => decide ((some x : Option (Fin q)) = some v)) = 1 := by
      simpa using one_count v
    rw [h,Nat.mul_one]

theorem rejected_count (N q t : Nat) :
    (outcomes N q t).countP (fun x => decide (x = none)) = (N-q)^t := by
  induction t with
  | zero => simp [outcomes]
  | succ t ih =>
    simp only [outcomes,List.countP_append,repeat_count,copies_count,ih,Function.comp_def,
      Option.some_ne_none,decide_false,List.countP_false,Nat.pow_succ]
    simp [Function.const,Nat.mul_comm]

/-- Conditional on successful sampling, every coefficient has exactly
the same count, even with a finite retry cap. -/
theorem accepted_uniform (N q t : Nat) (a b : Fin q) :
    (outcomes N q t).countP (fun x => decide (x = some a)) =
      (outcomes N q t).countP (fun x => decide (x = some b)) := by
  rw [accepted_count,accepted_count]

theorem mass_pos (N q t : Nat) (hn : N > 0) :
    mass N q (t+1) > 0 := by
  unfold mass
  have h := Nat.pow_pos (n := t) hn
  omega

/-- Every outcome either accepts one of q residues or rejects all t draws. -/
theorem mass_partition (N q t : Nat) (hq : q ≤ N) :
    q * mass N q t + (N-q)^t = N^t := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    rw [mass,Nat.mul_add,Nat.pow_succ,Nat.pow_succ]
    calc
      q * N^t + q * ((N-q)*mass N q t) + (N-q)^t*(N-q)
        = q*N^t + (N-q)*(q*mass N q t + (N-q)^t) := by
          rw [Nat.mul_add]
          ac_rfl
      _ = N^t*N := by rw [ih,← Nat.add_mul,show q+(N-q)=N by omega,Nat.mul_comm]

/-- Cartesian product of independent draw streams. The list preserves
multiplicities, including duplicate values and failed coefficients. -/
def vectorOutcomes (N q t : Nat) : Nat → List (List (Option (Fin q)))
  | 0 => [[]]
  | l+1 => (outcomes N q t).flatMap (fun v => (vectorOutcomes N q t l).map (List.cons v))

theorem sum_indicator {α : Type} (xs : List α) (p : α → Bool) (n : Nat) :
    (xs.map (fun x => if p x then n else 0)).sum = xs.countP p * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih,Nat.add_mul]
    split <;> simp_all [Nat.add_comm]

/-- Product of exact coefficient counts: each fully accepted vector is
equally likely, not only each marginal coefficient. -/
theorem accepted_vector_count (N q t : Nat) (v : List (Fin q)) :
    (vectorOutcomes N q t v.length).countP (fun x => decide (x = v.map some)) =
      (mass N q t)^v.length := by
  induction v with
  | nil => simp [vectorOutcomes]
  | cons a as ih =>
    simp only [List.length_cons,vectorOutcomes,List.map_cons,List.countP_flatMap,
      List.countP_map,Function.comp_def]
    have he : ∀ x : Option (Fin q),
        (vectorOutcomes N q t as.length).countP
          (fun y => decide (x :: y = some a :: as.map some)) =
        if decide (x = some a) then mass N q t ^ as.length else 0 := by
      intro x
      by_cases h : x = some a
      · subst x; simpa using ih
      · simp [h]
    simp only [he,sum_indicator,accepted_count,Nat.pow_succ]
    exact Nat.mul_comm _ _

theorem vectorOutcomes_length (N q t l : Nat) (hq : q ≤ N) :
    (vectorOutcomes N q t l).length = N^(t*l) := by
  induction l with
  | zero => simp [vectorOutcomes]
  | succ l ih =>
    simp only [vectorOutcomes,List.length_flatMap,List.length_map,ih]
    have h : ((outcomes N q t).map (fun _ => N^(t*l))).sum =
        (outcomes N q t).length * N^(t*l) := by
      induction outcomes N q t with
      | nil => simp
      | cons a as ih => simp [ih,Nat.succ_mul,Nat.add_comm]
    rw [h,outcomes_length N q t hq,Nat.mul_succ,Nat.pow_add,Nat.mul_comm]

/-- The failure numerator for a single coefficient is at most half the
sample space per draw when the chosen power of two is at most twice q. -/
theorem rejection_bound (N q t : Nat) (hq : q ≤ N) (hhalf : N ≤ 2*q) :
    2^t * (N-q)^t ≤ N^t := by
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) t

end PheroHash.Research.PublicSampling
