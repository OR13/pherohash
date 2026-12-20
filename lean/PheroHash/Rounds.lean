import PheroHash.Spec

/-!
# From a 3-round bound to the whole permutation (PH-32.unconfirmed)

The weight of a trail is the sum of the weights of its rounds. If every 3
consecutive rounds of a trail weigh at least 26 bits, then the 44 rounds
weigh at least `14 * 26 = 364` bits, and any 15 consecutive rounds already
weigh at least 130 bits, more than the 128-bit state.

This is arithmetic only. That every real trail satisfies the hypothesis is
what the certificates in `designs/ph-32-certs.tsv` and the trail model
establish; that link is not yet a Lean theorem.
-/

namespace PheroHash

/-- Sum of `w r` for `r = a, ..., a + n - 1`. -/
def weightFrom (w : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => w a + weightFrom w (a + 1) n

/-- `k` groups of 3 rounds weigh at least `26 k` bits. -/
theorem weight_groups (w : Nat → Nat) (h : ∀ r, 26 ≤ w r + w (r + 1) + w (r + 2)) :
    ∀ k a, 26 * k ≤ weightFrom w a (3 * k) := by
  intro k
  induction k with
  | zero => intro a; simp [weightFrom]
  | succ k ih =>
    intro a
    have e : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
    rw [e]
    simp only [weightFrom]
    have h1 := h a
    have h2 := ih (a + 1 + 1 + 1)
    have e4 : a + 1 + 1 = a + 2 := by omega
    rw [e4] at *
    omega

theorem weightFrom_mono (w : Nat → Nat) (a n m : Nat) :
    weightFrom w a n ≤ weightFrom w a (n + m) := by
  induction n generalizing a with
  | zero => simp [weightFrom]
  | succ n ih =>
    have e : n + 1 + m = (n + m) + 1 := by omega
    rw [e]
    simp only [weightFrom]
    have := ih (a + 1)
    omega

/-- Over the 44 rounds, every trail weighs at least 364 bits. -/
theorem weight_44 (w : Nat → Nat) (h : ∀ r, 26 ≤ w r + w (r + 1) + w (r + 2)) :
    364 ≤ weightFrom w 0 rounds := by
  have h1 := weight_groups w h 14 0
  have h2 := weightFrom_mono w 0 42 2
  simpa [rounds] using Nat.le_trans h1 h2

/-- Any 15 consecutive rounds weigh at least 130 bits, more than the state. -/
theorem weight_15 (w : Nat → Nat) (h : ∀ r, 26 ≤ w r + w (r + 1) + w (r + 2)) (a : Nat) :
    128 < weightFrom w a 15 := by
  have := weight_groups w h 5 a
  have e : 3 * 5 = 15 := by decide
  rw [e] at this
  omega

/-- `k` groups of 4 rounds weigh at least `38 k` bits. -/
theorem weight_groups4 (w : Nat → Nat)
    (h : ∀ r, 38 ≤ w r + w (r + 1) + w (r + 2) + w (r + 3)) :
    ∀ k a, 38 * k ≤ weightFrom w a (4 * k) := by
  intro k
  induction k with
  | zero => intro a; simp [weightFrom]
  | succ k ih =>
    intro a
    have e : 4 * (k + 1) = (4 * k + 3) + 1 := by omega
    rw [e]
    simp only [weightFrom]
    have h1 := h a
    have h2 := ih (a + 1 + 1 + 1 + 1)
    have e2 : a + 1 + 1 = a + 2 := by omega
    have e3 : a + 2 + 1 = a + 3 := by omega
    rw [e2] at *
    rw [e3] at *
    omega

/-- With the 4-round bound (38 bits, the smaller of the differential 40 and
the linear 38), the 44 rounds weigh at least 418 bits. -/
theorem weight_44_from4 (w : Nat → Nat)
    (h : ∀ r, 38 ≤ w r + w (r + 1) + w (r + 2) + w (r + 3)) :
    418 ≤ weightFrom w 0 rounds := by
  have h1 := weight_groups4 w h 11 0
  simpa [rounds] using h1

end PheroHash
