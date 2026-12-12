import PheroHash.Spec

/-!
# Exercises

Not built by `lake build`: open this file in VS Code and replace each `sorry`.
They follow the milestones in the design doc, roughly easiest first.
-/

namespace PheroHash

/-- 1. Each leak step undoes itself. Hint: `Vector.ext`, then split on `j = k + 1`;
you will need `k + 1 ≠ k` in `Fin 8`. -/
theorem leakStep_involutive (k : Fin 8) (s : State) : leakStep k (leakStep k s) = s := by
  sorry

/-- 2. Running the leak steps backwards undoes `leak`. -/
def leakInv (s : State) : State :=
  s |> leakStep 7 |> leakStep 6 |> leakStep 5 |> leakStep 4
    |> leakStep 3 |> leakStep 2 |> leakStep 1 |> leakStep 0

theorem leakInv_leak (s : State) : leakInv (leak s) = s := by
  sorry

/-- 3. Spreading 64 times gives back the start. Hint: generalise
`spread_row0_twice` to any offsets, then iterate it six times. -/
theorem spreadWord_pow64 (a b : Int) (x : Word) :
    Nat.repeat (spreadWord a b) 64 x = x := by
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
