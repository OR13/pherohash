import PheroHash.General.PH256

/-!
# PH-256 XOF semantics and concrete security goals

The table evaluator is equivalent to taking a prefix of the reference
sponge stream, for every message and output length. Winning-event
predicates describe events, not bounds on adversarial success.
-/
namespace PheroHash.Security.PH256Goals
open PheroHash.General.PH256

def rateBytes (s : General.PH256.State) : List UInt8 :=
  (List.range General.PH256.rate).map (readByte s)

def squeeze : Nat → General.PH256.State → List UInt8
  | 0, _ => []
  | f + 1, s => rateBytes s ++ squeeze f (permutation s)

private theorem byte_certificate (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Fin 8) :
    (UInt8.ofNat ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0) +
      (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0) + (if b7 then 128 else 0))).toBitVec.getLsbD i.val =
      #[b0,b1,b2,b3,b4,b5,b6,b7][i.val] := by
  revert b0 b1 b2 b3 b4 b5 b6 b7 i
  decide +kernel
theorem readByte_bit (s : General.PH256.State) (j : Nat) (i : Fin 8) :
    (readByte s j).toBitVec.getLsbD i.val =
      s (Fin.ofNat 16 (j/8)) (i, Fin.ofNat 8 (j%8)) := by
  let bits := fun k : Fin 8 => s (Fin.ofNat 16 (j/8)) (k, Fin.ofNat 8 (j%8))
  have q := byte_certificate (bits 0) (bits 1) (bits 2) (bits 3) (bits 4) (bits 5) (bits 6) (bits 7) i
  have h : #[bits 0,bits 1,bits 2,bits 3,bits 4,bits 5,bits 6,bits 7][i.val] = bits i := by
    rcases i with ⟨i, hi⟩
    have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [h] at q
  change _ = bits i
  unfold readByte
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.foldl_cons,List.foldl_nil,Nat.zero_add]
  change (UInt8.ofNat ((if bits 0 then 1 else 0) + (if bits 1 then 2 else 0) +
      (if bits 2 then 4 else 0) + (if bits 3 then 8 else 0) +
      (if bits 4 then 16 else 0) + (if bits 5 then 32 else 0) +
      (if bits 6 then 64 else 0) + (if bits 7 then 128 else 0))).toBitVec.getLsbD i.val = bits i
  exact q


theorem rateBytes_length (s : General.PH256.State) : (rateBytes s).length = General.PH256.rate := by
  simp [rateBytes]

theorem squeeze_length (f : Nat) (s : General.PH256.State) :
    (squeeze f s).length = f * General.PH256.rate := by
  induction f generalizing s with
  | zero => simp [squeeze]
  | succ f ih => simp [squeeze, rateBytes_length, ih, Nat.succ_mul, Nat.add_comm]

/-- Bridge the executable table evaluator and the structural sponge.
The equality also holds with insufficient fuel: both sides truncate
at the available number of complete rate blocks. -/
theorem squeezeTable_eq (f n : Nat) (a : Table) :
    squeezeTable f n a = (squeeze f (unpackTable a)).take n := by
  induction f generalizing n a with
  | zero => simp [squeezeTable, squeeze]
  | succ f ih =>
    rw [squeezeTable, squeeze]
    by_cases hn : n = 0
    · simp [hn]
    rw [ite_eq_right hn]
    have hr : (List.range (min General.PH256.rate n)).map (readByte (unpackTable a)) =
        (rateBytes (unpackTable a)).take n := by
      rw [rateBytes, ← List.map_take, List.take_range, Nat.min_comm]
    rw [hr]
    by_cases h : n ≤ General.PH256.rate
    · rw [ite_eq_left h, List.take_append_of_le_length]
      simpa only [rateBytes_length] using h
    · rw [ite_eq_right h, List.take_append, rateBytes_length, ih, tablePermute_eq]

theorem xof_eq (m : List UInt8) (n : Nat) :
    General.PH256.xof m n = (squeeze ((n + General.PH256.rate - 1) / General.PH256.rate) (absorbed m)).take n := by
  rw [General.PH256.xof, squeezeTable_eq, absorbedTable_eq]

private theorem ceil_rate (n : Nat) : n ≤ ((n+General.PH256.rate-1)/General.PH256.rate)*General.PH256.rate := by
  simp [General.PH256.rate]
  omega

theorem xof_length (m : List UInt8) (n : Nat) : (General.PH256.xof m n).length = n := by
  rw [xof_eq, List.length_take, squeeze_length, Nat.min_eq_left (ceil_rate n)]

theorem squeeze_prefix (f k : Nat) (s : General.PH256.State) (h : f ≤ k) :
    ∃ tail, squeeze k s = squeeze f s ++ tail := by
  induction f generalizing k s with
  | zero => exact ⟨squeeze k s, by simp [squeeze]⟩
  | succ f ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨tail, ht⟩ := ih k (permutation s) (by omega)
      exact ⟨tail, by simp only [squeeze, ht, List.append_assoc]⟩

theorem xof_prefix (m : List UInt8) (n k : Nat) (h : n ≤ k) :
    (General.PH256.xof m k).take n = General.PH256.xof m n := by
  rw [xof_eq, xof_eq]
  have hceil : (n + General.PH256.rate - 1) / General.PH256.rate ≤ (k + General.PH256.rate - 1) / General.PH256.rate :=
    Nat.div_le_div_right (by omega)
  obtain ⟨tail, ht⟩ := squeeze_prefix _ _ _ hceil
  rw [List.take_take, Nat.min_eq_left h, ht, List.take_append_of_le_length]
  rw [squeeze_length]
  exact ceil_rate n

def Collision (bytes : Nat) (m₀ m₁ : List UInt8) : Prop :=
  m₀ ≠ m₁ ∧ General.PH256.xof m₀ bytes = General.PH256.xof m₁ bytes

def Preimage (bytes : Nat) (target m : List UInt8) : Prop :=
  target.length = bytes ∧ General.PH256.xof m bytes = target

def SecondPreimage (bytes : Nat) (challenge candidate : List UInt8) : Prop :=
  challenge ≠ candidate ∧ General.PH256.xof challenge bytes = General.PH256.xof candidate bytes

theorem collision_shorter (m₀ m₁ : List UInt8) (n k : Nat) (h : n ≤ k)
    (hc : Collision k m₀ m₁) : Collision n m₀ m₁ := by
  refine ⟨hc.1, ?_⟩
  have e := congrArg (List.take n) hc.2
  rw [xof_prefix _ _ _ h, xof_prefix _ _ _ h] at e
  exact e

/-- Full absorbed-state equality is sufficient for equality at *every*
output length, not necessary for a finite digest collision. -/
theorem equal_absorbed_outputs (m₀ m₁ : List UInt8)
    (h : absorbed m₀ = absorbed m₁) (n : Nat) :
    General.PH256.xof m₀ n = General.PH256.xof m₁ n := by
  rw [xof_eq, xof_eq, h]

/-- The complete first rate block is exactly the serialized rate state. -/
theorem xof_rate (m : List UInt8) : General.PH256.xof m 64 = rateBytes (absorbed m) := by
  rw [xof_eq]
  change (squeeze 1 (absorbed m)).take 64 = _
  rw [squeeze, squeeze]
  apply List.take_of_length_le
  simp [rateBytes_length, General.PH256.rate]

theorem equal_rate_bits (s t : General.PH256.State) (h : rateBytes s = rateBytes t)
    (r : Fin 16) (p : PheroHash.General.Cell 8) (hr : r.val < 8) :
    s r p = t r p := by
  let j := 8 * r.val + p.2.val
  have hj : j < General.PH256.rate := by simp [j, General.PH256.rate]; omega
  have hm : (List.range General.PH256.rate).map (readByte s) =
      (List.range General.PH256.rate).map (readByte t) := h
  have hs : j < ((List.range General.PH256.rate).map (readByte s)).length := by simpa using hj
  have e := List.getElem_of_eq hm hs
  simp only [List.getElem_map, List.getElem_range] at e
  have eq := congrArg (fun b : UInt8 => b.toBitVec.getLsbD p.1.val) e
  rw [readByte_bit, readByte_bit] at eq
  have ri : Fin.ofNat 16 (j/8) = r := by
    apply Fin.eq_of_val_eq
    simp [Fin.val_ofNat, j]
    omega
  have cy : Fin.ofNat 8 (j%8) = p.2 := by
    apply Fin.eq_of_val_eq
    simp [Fin.val_ofNat, j]
  rw [ri, cy] at eq
  exact eq

/-- Equal full-rate digests and equal hidden capacities imply equal
absorbed states. The capacity equality is an additional condition,
not implied by the digest. -/
theorem equal_digest_and_capacity (m m' : List UInt8)
    (hd : General.PH256.xof m 64 = General.PH256.xof m' 64)
    (hc : capacity (absorbed m) = capacity (absorbed m')) :
    absorbed m = absorbed m' := by
  rw [xof_rate, xof_rate] at hd
  funext r p
  by_cases hr : r.val < 8
  · exact equal_rate_bits _ _ hd r p hr
  · let i : Fin 8 := ⟨r.val - 8, by omega⟩
    have e := congrFun (congrFun hc i) p
    have er : (⟨8 + i.val, by omega⟩ : Fin 16) = r := by
      apply Fin.eq_of_val_eq
      simp [i]
      omega
    unfold capacity at e
    rwa [er] at e

/-- At the 64-byte output length, a digest collision either is a
full absorbed-state collision or leaves different hidden capacities. -/
theorem collision64_split (m m' : List UInt8) (h : Collision 64 m m') :
    absorbed m = absorbed m' ∨ capacity (absorbed m) ≠ capacity (absorbed m') := by
  by_cases hc : capacity (absorbed m) = capacity (absorbed m')
  · exact Or.inl (equal_digest_and_capacity m m' h.2 hc)
  · exact Or.inr hc

end PheroHash.Security.PH256Goals
