/-
κ on an 8-cell ring: exact difference and correlation tables.

These are the constants behind `eco kappa` in Rust: the 2.19 bits per active
cell of the trail model, and the cluster-aware weights (1.486 differential
and 1.293 linear bits per cell) from the Cauchy-Schwarz argument in PLAN.md.
Checked by compiled evaluation (`native_decide`, as in `Vectors.lean`),
which trusts the Lean compiler, not just the kernel. Counts are out of 256
inputs; correlations are out of 256 (so 128 means 1/2).
-/
import PheroHash.Kappa

namespace PheroHash.Tables

def kap (x : Nat) : Nat := (kappa (BitVec.ofNat 8 x)).toNat

/-- Number of `x` with `κ(x) ⊕ κ(x ⊕ a) = b`. -/
def cnt (a b : Nat) : Nat :=
  ((List.range 256).filter fun x => (kap x ^^^ kap (x ^^^ a)) == b).length

def par (x : Nat) : Nat := (List.range 8).foldl (fun s i => s ^^^ ((x >>> i) &&& 1)) 0

/-- Correlation sum (out of 256) of input mask `a` and output mask `b`. -/
def cor (a b : Nat) : Int :=
  ((List.range 256).map fun x => (1 : Int) - 2 * (par ((a &&& x) ^^^ (b &&& kap x)) : Nat)).sum

def nz : List Nat := (List.range 256).tail

/-- Largest difference count over nonzero input differences: 56/256 = 2^-2.19. -/
theorem max_diff_count : (nz.all fun a => nz.all fun b => cnt a b ≤ 56) = true := by
  native_decide

/-- ... and 56 is reached. -/
theorem max_diff_count_attained : (nz.any fun a => nz.any fun b => cnt a b == 56) = true := by
  native_decide

/-- Largest |correlation| over nonzero masks: 128/256 = 1/2. -/
theorem max_correlation : (nz.all fun a => nz.all fun b => (cor a b).natAbs ≤ 128) = true := by
  native_decide

theorem max_correlation_attained :
    (nz.any fun a => nz.any fun b => (cor a b).natAbs == 128) = true := by
  native_decide

/-- Σ_e count(a, e)² ≤ 8064 for every nonzero `a` (0.1230 of 65536). -/
theorem diff_row_sum_sq :
    (nz.all fun a => (nz.map fun e => cnt a e ^ 2).sum ≤ 8064) = true := by
  native_decide

/-- Σ_a count(a, b)² ≤ 8352 for every nonzero `b` (0.1274 of 65536). -/
theorem diff_col_sum_sq :
    (nz.all fun b => (nz.map fun a => cnt a b ^ 2).sum ≤ 8352) = true := by
  native_decide

/-- Σ_b cor(a, b)⁴ ≤ 715128832 (0.1665 of 256⁴). -/
theorem lin_row_sum_4 :
    (nz.all fun a => (nz.map fun b => (cor a b) ^ 4).sum ≤ 715128832) = true := by
  native_decide

/-- Σ_a cor(a, b)⁴ ≤ 671088640 (0.1562 of 256⁴). -/
theorem lin_col_sum_4 :
    (nz.all fun b => (nz.map fun a => (cor a b) ^ 4).sum ≤ 671088640) = true := by
  native_decide

/-- κ keeps "active" on both sides, for differences: a nonzero input
difference never gives a zero output difference, and a zero one never gives
a nonzero one. -/
theorem diff_active_iff :
    (nz.all fun a => cnt a 0 == 0 && cnt 0 a == 0) = true := by
  native_decide

/-- ... and for masks: a zero mask on one side and a nonzero mask on the
other have correlation 0. -/
theorem lin_active_iff :
    (nz.all fun a => cor a 0 == 0 && cor 0 a == 0) = true := by
  native_decide

end PheroHash.Tables
