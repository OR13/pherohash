import PheroHash.LinTrail
import PheroHash.Security.Differential
import Std

/-!
# Exact linear-correlation composition

A linear approximation of a fixed public permutation is a signed average,
not a probability obtained by assuming independent rounds. This file
establishes the exact composition identity for a finite orthogonal basis:
the signed contributions of **all intermediate masks** sum to the
correlation of the composition. No independence assumption is needed.

The theorem uses integer, unnormalized Walsh coefficients so that no
rational-number library or numerical approximation is required. If the
state space has size N, dividing the equality by N² gives the usual
normalized correlation identity. The result is generic; it does **not**
bound the absolute value of any actual PH-32 correlation.
-/

namespace PheroHash.Security.LinearComposition

def sumOver (xs : List α) (f : α → Int) : Int :=
  (xs.map f).sum

theorem sum_congr (xs : List α) (f g : α → Int)
    (h : ∀ x, x ∈ xs → f x = g x) :
    sumOver xs f = sumOver xs g := by
  unfold sumOver
  rw [List.map_inj_left.mpr h]

@[simp] theorem sum_nil (f : α → Int) : sumOver [] f = 0 := rfl

@[simp] theorem sum_cons (x : α) (xs : List α) (f : α → Int) :
    sumOver (x :: xs) f = f x + sumOver xs f := rfl

theorem sum_add (xs : List α) (f g : α → Int) :
    sumOver xs (fun x => f x + g x) = sumOver xs f + sumOver xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [sum_cons, ih]
    omega

theorem sum_mul_left (xs : List α) (f : α → Int) (c : Int) :
    sumOver xs (fun x => c * f x) = c * sumOver xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [sum_cons, ih, Int.mul_add]

theorem sum_mul_right (xs : List α) (f : α → Int) (c : Int) :
    sumOver xs (fun x => f x * c) = sumOver xs f * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [sum_cons, ih, Int.add_mul]

theorem sum_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    sumOver xs (fun x => sumOver ys (fun y => f x y))
      = sumOver ys (fun y => sumOver xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [sum_nil]
    induction ys with
    | nil => simp
    | cons y ys ih => simp [← ih]
  | cons x xs ih =>
    simp only [sum_cons, ih, sum_add]

theorem sum_zero (xs : List α) :
    sumOver xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- A delta sum selects a single member of an enumeration without duplicates. -/
theorem sum_delta [DecidableEq α] (xs : List α) (a : α)
    (f : α → Int) (hnd : xs.Nodup) :
    sumOver xs (fun x => if a = x then f x else 0) =
      if a ∈ xs then f a else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    rw [sum_cons, ih hxs]
    by_cases h : a = x
    · subst h; simp [hx]
    · by_cases ha : a ∈ xs <;> simp [h, ha]

/-- Integer numerator of the correlation between masks a and b of f.
    The normalization is one division by the state-space cardinality. -/
def walsh (states : List α) (χ : β → α → Int)
    (f : α → α) (a b : β) : Int :=
  sumOver states (fun x => χ a x * χ b (f x))

/-- Exact signed correlation composition for a finite orthogonal mask basis
    on an enumeration of the state space. The only analytical hypothesis is
    orthogonality, not independent keys or independent steps.

    For N = |states|, the hypothesis
    ∑_k χ(k,u) χ(k,v) = N [u=v] is ordinary Walsh orthogonality.
    The conclusion is N W(g ∘ f)(a,b) = ∑_k W(f)(a,k) W(g)(k,b).
-/
theorem walsh_comp [DecidableEq α] (states : List α) (basis : List β)
    (χ : β → α → Int) (f g : α → α) (a b : β)
    (hnd : states.Nodup) (hfull : ∀ x : α, x ∈ states)
    (horth : ∀ u v : α,
      sumOver basis (fun k => χ k u * χ k v) =
        if u = v then (states.length : Int) else 0) :
    (states.length : Int) * walsh states χ (g ∘ f) a b =
      sumOver basis (fun k => walsh states χ f a k * walsh states χ g k b) := by
  unfold walsh
  symm
  calc
    _ = sumOver basis (fun k =>
      sumOver states (fun x =>
        sumOver states (fun y => (χ a x * χ b (g y)) * (χ k (f x) * χ k y)))) := by
      apply sum_congr
      intro k _
      rw [← sum_mul_right]
      apply sum_congr
      intro x _
      rw [← sum_mul_left]
      apply sum_congr
      intro y _
      simp only [Int.mul_left_comm, Int.mul_comm]
    _ = sumOver states (fun x =>
      sumOver states (fun y =>
        sumOver basis (fun k => (χ a x * χ b (g y)) * (χ k (f x) * χ k y)))) := by
      rw [sum_swap]
      apply sum_congr
      intro x _
      rw [sum_swap]
    _ = sumOver states (fun x =>
      sumOver states (fun y =>
        if f x = y then (states.length : Int) * (χ a x * χ b (g y)) else 0)) := by
      apply sum_congr
      intro x _
      apply sum_congr
      intro y _
      rw [sum_mul_left, horth]
      by_cases h : f x = y <;> simp [h, Int.mul_comm]
    _ = _ := by
      calc
        _ = sumOver states (fun x =>
          (states.length : Int) * (χ a x * χ b (g (f x)))) := by
          apply sum_congr
          intro x _
          rw [sum_delta states (f x) _ hnd, ite_eq_left (hfull (f x))]
        _ = _ := by rw [sum_mul_left]; rfl


/-! ## An explicit finite binary state space

Represent an n-bit word as a nested product of n Booleans, terminated by
Unit. The enumeration contains each word exactly once and has length 2^n.
The sign is (-1) to the binary inner product (computed recursively as a
product of one-bit signs). Orthogonality follows by induction on n; this
does not enumerate a 2^128-element list during proof checking.
-/

/-- A binary word, independent of any particular state layout. -/
abbrev BinaryWord : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × BinaryWord n

instance binaryWordDecidableEq (n : Nat) : DecidableEq (BinaryWord n) := by
  induction n with
  | zero =>
    change DecidableEq Unit
    infer_instance
  | succ n ih =>
    change DecidableEq (Bool × BinaryWord n)
    letI := ih
    infer_instance

/-- All n-bit words, in lexicographic (false then true) order. -/
def words : (n : Nat) → List (BinaryWord n)
  | 0 => [()]
  | n + 1 => (words n).map (fun x => (false, x)) ++
      (words n).map (fun x => (true, x))

theorem words_complete (n : Nat) (x : BinaryWord n) : x ∈ words n := by
  induction n with
  | zero =>
    change Unit at x
    cases x
    simp [words]
  | succ n ih =>
    change Bool × BinaryWord n at x
    obtain ⟨b, x⟩ := x
    cases b <;> simp [words, ih]

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map _ (by intro a b h e; exact h (congrArg Prod.snd e)) ih
    · exact List.Pairwise.map _ (by intro a b h e; exact h (congrArg Prod.snd e)) ih
    · simp only [List.mem_map]
      intro a ha b hb
      obtain ⟨a', _, rfl⟩ := ha
      obtain ⟨b', _, rfl⟩ := hb
      simp

theorem words_length (n : Nat) : (words n).length = 2 ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- A binary character: the sign of the inner product of mask and word. -/
def character : {n : Nat} → BinaryWord n → BinaryWord n → Int
  | 0, _, _ => 1
  | _ + 1, (a, x), (b, y) =>
      (if a && b then -1 else 1) * character x y

theorem sum_append (xs ys : List α) (f : α → Int) :
    sumOver (xs ++ ys) f = sumOver xs f + sumOver ys f := by
  unfold sumOver
  rw [List.map_append, List.sum_append]

theorem sum_map (xs : List α) (f : α → β) (g : β → Int) :
    sumOver (xs.map f) g = sumOver xs (fun x => g (f x)) := by
  unfold sumOver
  rw [List.map_map]
  rfl

theorem sum_neg (xs : List α) (f : α → Int) :
    sumOver xs (fun x => -f x) = -sumOver xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [sum_cons, ih]
    omega

/-- Concrete Walsh orthogonality on all n-bit words. -/
theorem binary_orthogonality (n : Nat) (u v : BinaryWord n) :
    sumOver (words n) (fun k => character k u * character k v)
      = if u = v then ((words n).length : Int) else 0 := by
  induction n with
  | zero =>
    change Unit at u v
    cases u; cases v
    simp [words, character]
  | succ n ih =>
    change Bool × BinaryWord n at u v
    obtain ⟨a, u⟩ := u
    obtain ⟨b, v⟩ := v
    cases a <;> cases b
    all_goals
      simp [words, sum_append, sum_map, character, Int.mul_neg, Int.neg_mul,
        sum_neg, ih]
    all_goals
      try by_cases h : u = v <;> simp [h]
    all_goals
      omega

/-- Exact signed composition on an explicitly enumerated n-bit state
    space; all premises of walsh_comp are discharged. -/
theorem binary_walsh_comp (n : Nat) (f g : BinaryWord n → BinaryWord n)
    (a b : BinaryWord n) :
    (2 ^ n : Int) * walsh (words n) character (g ∘ f) a b =
      sumOver (words n) (fun k =>
        walsh (words n) character f a k * walsh (words n) character g k b) := by
  have h := walsh_comp (words n) (words n) character f g a b
    (words_nodup n) (words_complete n) (binary_orthogonality n)
  rw [words_length] at h
  simpa using h


/-! ## PH-32's actual state and row-mask parity

The generic binary result is useful as a sanity check, but the trail model
uses a vector of eight sixteen-bit rows. The following proof works directly
with that representation and the existing dotS, without assuming the
orthogonality of its characters. Any complete duplicate-free enumeration
of State suffices; no list of 2^128 values is evaluated.
-/

open PheroHash PheroHash.Trail PheroHash.LinTrail

/-- The sign of the actual PH-32 masked parity. -/
def stateCharacter (k x : State) : Int := if dotS k x then -1 else 1

theorem sum_perm {xs ys : List α} (p : xs.Perm ys) (f : α → Int) :
    sumOver xs f = sumOver ys f := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap a b xs => simp only [sum_cons]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- Xoring a fixed state is a bijection, hence a permutation of any complete
duplicate-free enumeration. -/
theorem xor_enumeration (states : List State)
    (hnd : states.Nodup) (hfull : ∀ x : State, x ∈ states) (d : State) :
    (states.map (xorState d)).Perm states := by
  have hinj : ∀ x y, xorState d x = xorState d y → x = y := by
    intro x y h
    have cancel (x : State) : xorState d (xorState d x) = x := by
      apply ext_rows; intro i _
      rw [row_xorState, row_xorState]
      generalize row d i = a
      generalize row x i = b
      bv_decide
    rw [← cancel x, ← cancel y, h]
  have hn : (states.map (xorState d)).Nodup :=
    List.Pairwise.map _ (by intro a b h e; exact h (hinj a b e)) hnd
  apply (List.perm_ext_iff_of_nodup hn hnd).2
  intro x
  refine ⟨fun _ => hfull x, fun _ => ?_⟩
  apply List.mem_map.mpr
  refine ⟨xorState d x, hfull _, ?_⟩
  apply ext_rows
  intro i _
  rw [row_xorState, row_xorState]
  generalize row d i = a
  generalize row x i = b
  bv_decide

/-- The row-wise inner product is nondegenerate: distinct states have a
single-bit mask on which their parities differ. -/
theorem state_character_separates (u v : State) (h : u ≠ v) :
    ∃ d : State, (dotS d u ^^ dotS d v) = true := by
  classical
  have hr : ∃ i : Nat, i < 8 ∧ row (xorState u v) i ≠ 0 := by
    by_cases hex : ∃ i : Nat, i < 8 ∧ row (xorState u v) i ≠ 0
    · exact hex
    · exfalso
      apply h
      apply ext_rows
      intro i hi
      have hz : row (xorState u v) i = 0 := by
        by_cases heq : row (xorState u v) i = 0
        · exact heq
        · exact False.elim (hex ⟨i, hi, heq⟩)
      rw [row_xorState] at hz
      generalize row u i = a at *
      generalize row v i = b at *
      bv_decide
  obtain ⟨i, hi, hne⟩ := hr
  obtain ⟨hn, ho, hs⟩ := low_props _ hne
  let d := bit i (low (row (xorState u v) i))
  have hd : dotS d (xorState u v) = true := by
    rw [dotS_bit i hi]
    exact dot_single _ _ hn ho hs
  rw [dotS_comm, dotS_xorState, dotS_comm u, dotS_comm v] at hd
  exact ⟨d, hd⟩

/-- Xoring the separating mask negates the two-character product. -/
theorem separating_mask_negates (d k u v : State)
    (h : (dotS d u ^^ dotS d v) = true) :
    stateCharacter (xorState d k) u * stateCharacter (xorState d k) v =
      -(stateCharacter k u * stateCharacter k v) := by
  unfold stateCharacter
  rw [dotS_xorState, dotS_xorState]
  generalize dotS d u = du at *
  generalize dotS d v = dv at *
  generalize dotS k u = ku
  generalize dotS k v = kv
  cases du <;> cases dv <;> cases ku <;> cases kv <;> simp_all

theorem sum_constant (xs : List α) (c : Int) :
    sumOver xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih, Int.add_mul]
    omega

/-- Orthogonality for the *actual* PH-32 dotS. The enumeration premises
state exactly what it means to sum over the entire state space once. -/
theorem state_orthogonality (states : List State)
    (hnd : states.Nodup) (hfull : ∀ x : State, x ∈ states) (u v : State) :
    sumOver states (fun k => stateCharacter k u * stateCharacter k v)
      = if u = v then (states.length : Int) else 0 := by
  by_cases h : u = v
  · subst h
    rw [ite_eq_left rfl]
    calc
      _ = sumOver states (fun _ => 1) := by
        apply sum_congr
        intro x _
        unfold stateCharacter
        cases dotS x u <;> decide
      _ = _ := by simp [sum_constant]
  · rw [ite_eq_right h]
    obtain ⟨d, hd⟩ := state_character_separates u v h
    have E : sumOver states (fun k => stateCharacter k u * stateCharacter k v)
      = -sumOver states (fun k => stateCharacter k u * stateCharacter k v) := by
      calc
        _ = sumOver (states.map (xorState d))
            (fun k => stateCharacter k u * stateCharacter k v) :=
          (sum_perm (xor_enumeration states hnd hfull d) _).symm
        _ = sumOver states (fun k =>
            -(stateCharacter k u * stateCharacter k v)) := by
          rw [sum_map]
          apply sum_congr
          intro k _
          exact separating_mask_negates d k u v hd
        _ = _ := sum_neg _ _
    omega

/-- Exact signed composition for PH-32's actual row masks, including
unkeyed, fixed rounds. No assumption that round inputs are independent.
An unconditional cardinality bound or a bound on one trail is not a
bound on this sum of signed contributions. -/
theorem ph32_walsh_comp (states : List State)
    (hnd : states.Nodup) (hfull : ∀ x : State, x ∈ states)
    (f g : State → State) (a b : State) :
    (states.length : Int) * walsh states stateCharacter (g ∘ f) a b =
      sumOver states (fun k =>
        walsh states stateCharacter f a k * walsh states stateCharacter g k b) :=
  walsh_comp states states stateCharacter f g a b hnd hfull
    (state_orthogonality states hnd hfull)


/-! ## A refused basic trail's signed contribution is zero

LinTrail's Balanced establishes cancellation via a pairing, not a
numerical sum. Connect it to the signed Walsh numerator defined here.
This covers the basic validity clauses, not the tied-gate cancellation
rule in LValid.
-/

def boolSign (b : Bool) : Int := if b then -1 else 1

/-- An involution permutes any complete duplicate-free list. -/
theorem involution_enumeration (states : List α) (hnd : states.Nodup)
    (hfull : ∀ x : α, x ∈ states) (f : α → α)
    (hinv : ∀ x, f (f x) = x) :
    (states.map f).Perm states := by
  have hinj : ∀ x y, f x = f y → x = y := by
    intro x y h
    rw [← hinv x, ← hinv y, h]
  have hn : (states.map f).Nodup :=
    List.Pairwise.map _ (by intro a b h e; exact h (hinj a b e)) hnd
  apply (List.perm_ext_iff_of_nodup hn hnd).2
  intro x
  refine ⟨fun _ => hfull x, fun _ => ?_⟩
  exact List.mem_map.mpr ⟨f x, hfull _, hinv x⟩

/-- Balanced approximations have zero signed numerator over the whole space. -/
theorem balanced_zero (states : List State) (hnd : states.Nodup)
    (hfull : ∀ x : State, x ∈ states) (g : State → Bool)
    (hg : Balanced g) :
    sumOver states (fun x => boolSign (g x)) = 0 := by
  obtain ⟨π, hinv, hflip⟩ := hg
  have E : sumOver states (fun x => boolSign (g x)) =
      -sumOver states (fun x => boolSign (g x)) := by
    calc
      _ = sumOver (states.map π) (fun x => boolSign (g x)) :=
        (sum_perm (involution_enumeration states hnd hfull π hinv) _).symm
      _ = sumOver states (fun x => -boolSign (g x)) := by
        rw [sum_map]
        apply sum_congr
        intro x _
        rw [hflip]
        unfold boolSign
        cases g x <;> rfl
      _ = _ := sum_neg _ _
  omega

/-- The existing masked parity approximation equals a character product. -/
theorem walsh_eq_approximation (states : List State) (f : State → State) (a b : State) :
    walsh states stateCharacter f a b =
      sumOver states (fun x => boolSign (dotS x a ^^ dotS (f x) b)) := by
  unfold walsh
  apply sum_congr
  intro x _
  unfold stateCharacter boolSign
  rw [dotS_comm a x, dotS_comm b (f x)]
  cases dotS x a <;> cases dotS (f x) b <;> rfl

theorem balanced_walsh_zero (states : List State) (hnd : states.Nodup)
    (hfull : ∀ x : State, x ∈ states) (f : State → State) (a b : State)
    (h : Balanced (fun x => dotS x a ^^ dotS (f x) b)) :
    walsh states stateCharacter f a b = 0 := by
  rw [walsh_eq_approximation]
  exact balanced_zero states hnd hfull _ h

/-- A contribution across React and the four ordered Hunt steps.
    Each factor has denominator |states| when normalized. -/
def basicTrailNumerator (states : List State) (t : LStep) : Int :=
  walsh states stateCharacter react t.a t.m0 *
  walsh states stateCharacter (LinTrail.huntStep (huntAt 0)) t.m0 t.m1 *
  walsh states stateCharacter (LinTrail.huntStep (huntAt 1)) t.m1 t.m2 *
  walsh states stateCharacter (LinTrail.huntStep (huntAt 2)) t.m2 t.m3 *
  walsh states stateCharacter (LinTrail.huntStep (huntAt 3)) t.m3 t.m4

/-- Each basic-invalid path contributes zero, without treating a
tied-gate clause as the claim that a single contribution vanishes. -/
theorem refused_basic_contribution_zero (states : List State) (hnd : states.Nodup)
    (hfull : ∀ x : State, x ∈ states) (t : LStep) (h : ¬LBasic t) :
    basicTrailNumerator states t = 0 := by
  rcases refused t h with hr | h0 | h1 | h2 | h3
  · have hz := balanced_walsh_zero states hnd hfull react t.a t.m0 hr
    simp [basicTrailNumerator, hz]
  · have hz := balanced_walsh_zero states hnd hfull (LinTrail.huntStep (huntAt 0)) t.m0 t.m1 h0
    simp [basicTrailNumerator, hz]
  · have hz := balanced_walsh_zero states hnd hfull (LinTrail.huntStep (huntAt 1)) t.m1 t.m2 h1
    simp [basicTrailNumerator, hz]
  · have hz := balanced_walsh_zero states hnd hfull (LinTrail.huntStep (huntAt 2)) t.m2 t.m3 h2
    simp [basicTrailNumerator, hz]
  · have hz := balanced_walsh_zero states hnd hfull (LinTrail.huntStep (huntAt 3)) t.m3 t.m4 h3
    simp [basicTrailNumerator, hz]


/-! ## Close the enumeration premises with the canonical packed-state list. -/

open PheroHash.Security.Differential

/-- Unconditional signed composition for PH-32. Its Walsh numerators are
sums over each of the 2^128 states exactly once. The equality holds for the
actual permutation steps and any deterministic State→State functions. -/
theorem ph32_exact_walsh_comp (f g : State → State) (a b : State) :
    (2 ^ 128 : Int) * walsh stateEnumeration stateCharacter (g ∘ f) a b =
      sumOver stateEnumeration (fun k =>
        walsh stateEnumeration stateCharacter f a k *
          walsh stateEnumeration stateCharacter g k b) := by
  have h := ph32_walsh_comp stateEnumeration stateEnumeration_nodup
    stateEnumeration_complete f g a b
  rw [stateEnumeration_length] at h
  simpa using h

/-- The actual PH-32 basic-invalid contribution vanishes in the exact signed
sum. No independence or orthogonality hypotheses remain. -/
theorem ph32_refused_basic_zero (t : LStep) (h : ¬LBasic t) :
    basicTrailNumerator stateEnumeration t = 0 :=
  refused_basic_contribution_zero stateEnumeration stateEnumeration_nodup
    stateEnumeration_complete t h

end PheroHash.Security.LinearComposition
