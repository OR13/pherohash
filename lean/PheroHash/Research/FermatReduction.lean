import PheroHash.Research.ParameterizedRing

/-! Exact modular multiplication for public moduli of the form 2^b+1.
This is an arithmetic optimization, not a selection of security
parameters or proof of the NTT algorithm. -/
namespace PheroHash.Research.FermatReduction

def fold (t x : Nat) : Int :=
  ((x % t : Nat) : Int) + ((t : Int)+1) - ((x/t : Nat) : Int)

theorem fold_mod (t x : Nat) :
    fold t x % ((t : Int)+1) = (x : Int) % ((t : Int)+1) := by
  have he : ((x%t : Nat) : Int)+(t : Int)*((x/t : Nat) : Int) = (x : Int) := by
    exact_mod_cast Nat.mod_add_div x t
  have e : fold t x = (x : Int) + (1-((x/t : Nat) : Int))*((t : Int)+1) := by
    unfold fold
    rw [← he,Int.sub_mul,Int.one_mul,Int.mul_add,Int.mul_one]
    have hc : ((x/t : Nat) : Int) * (t : Int) = (t : Int) * ((x/t : Nat) : Int) := Int.mul_comm ..
    rw [hc]
    omega
  rw [e,Int.add_mul_emod_self_right]

def reduce (t x : Nat) : Int :=
  let y := fold t x
  if y ≥ (t : Int)+1 then y-((t : Int)+1) else y

theorem reduce_correct (t x : Nat) (ht : t > 0) (hx : x ≤ t*t) :
    reduce t x = (x : Int) % ((t : Int)+1) := by
  have hh : x/t ≤ t := Nat.div_le_of_le_mul hx
  have hl : x%t < t := Nat.mod_lt _ ht
  have hhd : 0 ≤ ((x/t : Nat) : Int) := Int.natCast_nonneg _
  have hlow : 0 ≤ fold t x := by unfold fold; omega
  have hhigh : fold t x < 2*((t : Int)+1) := by unfold fold; omega
  unfold reduce
  dsimp only
  split
  · rename_i he
    calc
      _ = (fold t x-((t : Int)+1)) % ((t : Int)+1) :=
        (Int.emod_eq_of_lt (by omega) (by omega)).symm
      _ = fold t x % ((t : Int)+1) := Int.sub_emod_right ..
      _ = _ := fold_mod t x
  · rename_i he
    calc
      _ = fold t x % ((t : Int)+1) := (Int.emod_eq_of_lt hlow (by omega)).symm
      _ = _ := fold_mod t x

/-- For canonical operands below t+1, the product is at most t²,
so the single conditional correction is exact. -/
theorem mul_correct (t a b : Nat) (ht : t > 0) (ha : a ≤ t) (hb : b ≤ t) :
    reduce t (a*b) = ((a : Int)*(b : Int)) % ((t : Int)+1) := by
  rw [reduce_correct _ _ ht (Nat.mul_le_mul ha hb)]
  rfl

end PheroHash.Research.FermatReduction
