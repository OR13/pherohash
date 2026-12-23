import PheroHash.Spec

/-!
# PH-32 security goals and XOF output semantics

These are concrete winning-event predicates, not proofs of hardness. A
security game must additionally specify the challenge distribution,
adversary resources and model (classical, quantum, ideal permutation,
or actual fixed implementation).
-/

namespace PheroHash.Security.Goals
open PheroHash

def Collision (bytes : Nat) (m₀ m₁ : List UInt8) : Prop :=
  m₀ ≠ m₁ ∧ xof m₀ bytes = xof m₁ bytes

def Preimage (bytes : Nat) (target m : List UInt8) : Prop :=
  target.length = bytes ∧ xof m bytes = target

def SecondPreimage (bytes : Nat) (challenge candidate : List UInt8) : Prop :=
  challenge ≠ candidate ∧ xof challenge bytes = xof candidate bytes

theorem rateBytes_length (s : State) : (rateBytes s).length = rate := by
  simp [rateBytes, bytesOfWord, rate, List.range_succ]

theorem squeeze_length (n : Nat) (s : State) :
    (squeeze n s).length = n * rate := by
  induction n generalizing s with
  | zero => simp [squeeze]
  | succ n ih =>
    simp [squeeze, rateBytes_length, ih, Nat.succ_mul, Nat.add_comm]

private theorem ceil_rate (n : Nat) : n ≤ ((n+rate-1)/rate)*rate := by
  simp [rate]
  omega

/-- The XOF always produces exactly the requested number of bytes.
This also covers the empty output. -/
theorem xof_length (m : List UInt8) (n : Nat) : (xof m n).length = n := by
  unfold xof
  rw [List.length_take, squeeze_length, Nat.min_eq_left (ceil_rate n)]

theorem squeeze_prefix (n k : Nat) (s : State) (h : n ≤ k) :
    ∃ tail, squeeze k s = squeeze n s ++ tail := by
  induction n generalizing k s with
  | zero =>
    exact ⟨squeeze k s, by simp [squeeze]⟩
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨tail, ht⟩ := ih k (permute s) (by omega)
      refine ⟨tail, ?_⟩
      simp only [squeeze, ht, List.append_assoc]

/-- A shorter XOF output is exactly a prefix of a longer one. -/
theorem xof_prefix (m : List UInt8) (n k : Nat) (h : n ≤ k) :
    (xof m k).take n = xof m n := by
  unfold xof
  have hceil : (n + rate - 1) / rate ≤ (k + rate - 1) / rate :=
    Nat.div_le_div_right (by omega)
  obtain ⟨tail, ht⟩ := squeeze_prefix _ _ _ hceil
  rw [List.take_take, Nat.min_eq_left h, ht, List.take_append_of_le_length]
  rw [squeeze_length]
  exact ceil_rate n

/-- A collision on a long digest is also a collision at any shorter
digest length. The converse is not claimed. -/
theorem collision_shorter (m₀ m₁ : List UInt8) (n k : Nat) (h : n ≤ k)
    (hc : Collision k m₀ m₁) : Collision n m₀ m₁ := by
  refine ⟨hc.1, ?_⟩
  have e := congrArg (List.take n) hc.2
  rw [xof_prefix _ _ _ h, xof_prefix _ _ _ h] at e
  exact e

end PheroHash.Security.Goals
