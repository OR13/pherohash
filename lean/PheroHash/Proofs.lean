import PheroHash.Spec
import Std.Tactic.BVDecide

/-!
# First facts about PheroHash

Small theorems checked by computation. `bv_decide` turns a bit-vector goal
into a SAT problem and checks the solver's certificate in the kernel.
The harder goals are in `PheroHash/Exercises.lean`.
-/

namespace PheroHash

/-- κ is a bijection on the 8-bit columns. -/
theorem kappa8_injective : ∀ x y : BitVec 8, kappa x = kappa y → x = y := by
  intro x y; simp only [kappa]; bv_decide

theorem kappa4_injective : ∀ x y : BitVec 4, kappa x = kappa y → x = y := by
  intro x y; simp only [kappa]; bv_decide

theorem kappa5_injective : ∀ x y : BitVec 5, kappa x = kappa y → x = y := by
  intro x y; simp only [kappa]; bv_decide

theorem kappa7_injective : ∀ x y : BitVec 7, kappa x = kappa y → x = y := by
  intro x y; simp only [kappa]; bv_decide

/-- κ is not a bijection on a ring of 6: cells `000001` and `000100`
both map to `010101`. -/
theorem kappa6_not_injective : kappa (1#6) = kappa (4#6) := by decide

/-- Doubling `0x80` overflows and reduces by the field polynomial. `gmul`
is a loop, which the kernel's `decide` cannot unfold, so this is checked by
compiled code (`native_decide`). -/
theorem gmul_reduces : gmul 0x80 2 = 0x1D := by native_decide

/-- The first entry of the mix's first row is 1. -/
theorem circ_diag : circ mixCoeffs 3 3 = 1 := by decide

end PheroHash
