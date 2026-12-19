import PheroHash.Kappa

/-!
# Proofs about the rule κ

React applies κ to the 8 chemicals of each cell, so the permutation needs κ
to be a bijection on a ring of 8 bits. `decide`-style proofs check every
input; the kernel (or the compiler, for `native_decide`) does the work.
-/

namespace PheroHash

/-- κ is injective on a ring of 8 cells, so React is invertible. -/
theorem kappa8_injective : ∀ x y : BitVec 8, kappa x = kappa y → x = y := by
  native_decide

/-- κ is not injective on a ring of 6 cells: the ring size matters. -/
theorem kappa6_not_injective : kappa (1#6) = kappa (4#6) := by decide

end PheroHash
