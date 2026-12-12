import PheroHash.Spec

/-!
# Exercises

Not built by `lake build`: open this file in VS Code and replace each `sorry`.
They follow the milestones in the design doc, roughly easiest first.
-/

namespace PheroHash

/-- 1. `mixInvCoeffs` really inverts the mix: the product of the two
circulant matrices is the identity, entry by entry. Everything here is
finite. Hint: try `decide`, find out why it struggles, then compare
`native_decide` (and what it trusts). -/
theorem mix_inverse : ∀ i k : Fin 8,
    (List.range 8).foldl
      (fun acc j => acc ^^^ gmul (circ mixCoeffs i.val j) (circ mixInvCoeffs j k.val)) 0
      = if i = k then 1 else 0 := by
  sorry

/-- 2. `shiftColumnsInv` undoes `shiftColumns`. Hint: `Array.ext`; the size
is 64 on both sides; then for `j < 64` write `j = 8 * (j / 8) + j % 8` and
let `omega` handle the index arithmetic. -/
theorem shiftColumnsInv_shiftColumns (c : Array UInt8) (hc : c.size = 64) :
    shiftColumnsInv (shiftColumns c) = c := by
  sorry

/-- 3. Shifting 8 times gives back the start (each shift moves entry `i` of
every group back by `i` groups). Hint: first prove a lemma for what
`shiftColumns` does to the index after `n` steps. -/
theorem shiftColumns_iterate_8 (c : Array UInt8) (hc : c.size = 64) :
    Nat.repeat shiftColumns 8 c = c := by
  sorry

/-- 4. Padding is injective (for a fixed domain byte below `0x80`). -/
theorem pad_injective (d : UInt8) (hd : d < 0x80) (m₁ m₂ : List UInt8) :
    pad d m₁ = pad d m₂ → m₁ = m₂ := by
  sorry

/-- 5. The XOF returns exactly the requested length. -/
theorem xof_length (m : List UInt8) (len : Nat) : (xof m len).length = len := by
  sorry

/-- 6 (hard). κ is a bijection on every ring whose size is not a multiple of 6.
Follow Kriepke and Kyureghyan (Designs, Codes and Cryptography, 2026).
This will want Mathlib. -/
theorem kappa_injective (n : Nat) (hn : n % 6 ≠ 0) :
    Function.Injective (kappa (n := n)) := by
  sorry

end PheroHash
