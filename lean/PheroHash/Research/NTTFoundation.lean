import PheroHash.Research.FermatReduction

/-! Arithmetic foundation for the radix-2 modular transform. The
decimation identity is exact; a proof of the iterative NTT and its
inverse still needs an appropriate root-of-unity/orthogonality proof
and a refinement of the implementation's stage ordering. -/
namespace PheroHash.Research.NTTFoundation

def sumRange (n : Nat) (f : Nat → Int) : Int :=
  ((List.range n).map f).sum

theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n+1) f = sumRange n f + f n := by
  unfold sumRange
  rw [List.range_succ,List.map_append,List.sum_append]
  simp

theorem sumRange_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i < n, f i = g i) : sumRange n f = sumRange n g := by
  unfold sumRange
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem sumRange_even_odd (n : Nat) (f : Nat → Int) :
    sumRange (2*n) f = sumRange n (fun j => f (2*j)) + sumRange n (fun j => f (2*j+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,sumRange_succ,sumRange_succ,ih,
      sumRange_succ,sumRange_succ]
    omega

theorem sumRange_mul (n : Nat) (a : Int) (f : Nat → Int) :
    sumRange n (fun j => a * f j) = a*sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange_succ,ih,sumRange_succ,Int.mul_add]

def dftRaw (n : Nat) (omega : Int) (x : Nat → Int) (i : Nat) : Int :=
  sumRange n (fun j => x j * omega^(i*j))

def dft (n : Nat) (q omega : Int) (x : Nat → Int) (i : Nat) : Int :=
  dftRaw n omega x i % q

/-- Exact radix-two decimation in time, with no modular assumption. -/
theorem dftRaw_even_odd (n : Nat) (omega : Int) (x : Nat → Int) (i : Nat) :
    dftRaw (2*n) omega x i =
      dftRaw n (omega^2) (fun j => x (2*j)) i +
      omega^i * dftRaw n (omega^2) (fun j => x (2*j+1)) i := by
  unfold dftRaw
  rw [sumRange_even_odd,← sumRange_mul]
  congr 1
  · apply sumRange_congr
    intro j _
    rw [show i*(2*j) = 2*(i*j) by ac_rfl,Int.pow_mul]
  · apply sumRange_congr
    intro j _
    rw [Nat.mul_add,Nat.mul_one,show i*(2*j) = 2*(i*j) by ac_rfl,Int.pow_add,Int.pow_mul]
    dsimp only
    ac_rfl

/-- Modular butterfly: replacing each intermediate by its canonical
residue leaves the final transform value unchanged. -/
theorem dft_even_odd (n : Nat) (q omega : Int) (x : Nat → Int) (i : Nat) :
    dft (2*n) q omega x i =
      (dft n q (omega^2) (fun j => x (2*j)) i +
        (omega^i % q)*dft n q (omega^2) (fun j => x (2*j+1)) i) % q := by
  unfold dft
  rw [dftRaw_even_odd]
  let a := dftRaw n (omega^2) (fun j => x (2*j)) i
  let b := dftRaw n (omega^2) (fun j => x (2*j+1)) i
  change (a+omega^i*b)%q = (a%q+(omega^i%q)*(b%q))%q
  rw [Int.add_emod a (omega^i*b) q,Int.mul_emod (omega^i) b q]
  rw [Int.add_emod_emod]

/-- Recursive value-level radix-2 specification. Computing every
output by calling this definition separately is not an efficient
FFT implementation; it gives a simple reference for stage proofs. -/
def radixValue : Nat → Int → Int → (Nat → Int) → Nat → Int
  | 0,q,_,x,_ => x 0 % q
  | d+1,q,w,x,i =>
    (radixValue d q (w^2) (fun j => x (2*j)) i +
      (w^i % q)*radixValue d q (w^2) (fun j => x (2*j+1)) i) % q

theorem radixValue_correct (d : Nat) (q omega : Int) (x : Nat → Int) (i : Nat) :
    radixValue d q omega x i = dft (2^d) q omega x i := by
  induction d generalizing omega x i with
  | zero => simp [radixValue,dft,dftRaw,sumRange]
  | succ d ih =>
    rw [radixValue,ih,ih]
    rw [show 2^(d+1) = 2*(2^d) by rw [Nat.pow_succ,Nat.mul_comm],dft_even_odd]

/-- Bounded modular exponentiation used only to verify public
root conditions. All intermediate calculations stay reduced. -/
def modPow (a q : Nat) : Nat → Nat
  | 0 => 1%q
  | n+1 => (modPow a q n * (a%q))%q

theorem modPow_eq (a q n : Nat) : modPow a q n = a^n%q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [modPow,ih,Nat.pow_succ]; exact (Nat.mul_mod _ _ _).symm

/-- Public roots used in the illustrative benchmarks satisfy the
negacyclic root equations. This does not certify parameter security
or a full NTT orthogonality proof. -/
theorem benchmark_roots :
    modPow 9 257 64 = 256 ∧ modPow 9 257 128 = 1 ∧
    modPow 15028 65537 256 = 65536 ∧ modPow 15028 65537 512 = 1 ∧
    modPow 19139 65537 512 = 65536 ∧ modPow 19139 65537 1024 = 1 := by
  decide +kernel

end PheroHash.Research.NTTFoundation
