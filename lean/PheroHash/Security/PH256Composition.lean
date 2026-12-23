import PheroHash.Security.PH256HuntLinear
import PheroHash.Security.PH256Trace

/-!
# Exact signed Walsh composition for PH-256

Orthogonality is verified on the actual complete 1024-bit state and mask
enumeration. The component coefficients compose as a signed sum over
all intermediate masks without independence assumptions. This identity
does not bound the sum.
-/
namespace PheroHash.Security.PH256Composition
set_option exponentiation.threshold 2048
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Linear
open PheroHash.Security.LinearComposition
open PheroHash.Security.LinearLocal
  (xorList sign_xor sign_xorList map_prod_ofFn prod_ofFn_mul assignment_sum product int_prod_zero_of_mem)

noncomputable local instance : DecidableEq Chemical := Classical.typeDecidableEq _
noncomputable local instance : DecidableEq S := Classical.typeDecidableEq _

theorem dotCell_comm (a b : Chemical) : dotCell a b = dotCell b a := by
  unfold dotCell
  apply congrArg xorList
  apply congrArg List.ofFn
  funext i
  exact Bool.and_comm _ _

theorem cell_orth (u v : Chemical) :
    sumOver cellInputs (fun k => cellSign k u * cellSign k v) =
      if u = v then 65536 else 0 := by
  classical
  by_cases h : u = v
  · subst v
    rw [ite_eq_left rfl]
    have e : sumOver cellInputs (fun k => cellSign k u * cellSign k u) =
        sumOver cellInputs (fun _ => 1) := by
      apply sum_congr
      intro k _
      unfold cellSign boolSign
      cases dotCell u k <;> decide
    rw [e, sum_constant, cellInputs_length]
    decide
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ : ∃ i : Fin 16, u i ≠ v i := by
      apply Classical.byContradiction
      intro he
      apply h
      funext j
      exact Classical.byContradiction fun hj => he ⟨j,hj⟩
    let f := fun k => cellSign k u * cellSign k v
    have e := sum_perm (toggle_enumeration i) f
    rw [sum_map] at e
    have z : sumOver cellInputs (fun k => f (toggle i k)) = -sumOver cellInputs f := by
      rw [← sum_neg]
      apply sum_congr
      intro k _
      simp only [f, cellSign]
      rw [dotCell_comm u (toggle i k), dotCell_comm v (toggle i k),
        dotCell_toggle, dotCell_toggle, dotCell_comm u k, dotCell_comm v k]
      generalize dotCell k u = a
      generalize dotCell k v = b
      cases a <;> cases b <;> cases hu : u i <;> cases hv : v i <;>
        simp_all [boolSign]
    rw [z] at e
    change sumOver cellInputs f = 0
    omega

theorem prod_const (n : Nat) (v : Int) :
    (List.ofFn fun _ : Fin n => v).prod = v^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, Int.pow_succ, Int.mul_comm]

theorem state_orth_factor (u v : S) :
    sumOver stateInputs (fun k => stateSign k u * stateSign k v) =
      (List.ofFn fun i : Fin 64 =>
        sumOver cellInputs (fun k => cellSign k (cellView u i) * cellSign k (cellView v i))).prod := by
  unfold stateInputs
  rw [sum_map, ← assignment_sum cellInputs 64]
  apply sum_congr
  intro f _
  unfold stateSign dotState
  rw [sign_xorList, sign_xorList, map_prod_ofFn, map_prod_ofFn, prod_ofFn_mul]
  unfold product
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  simp only [cellSign, cell_state]

theorem state_orth (u v : S) :
    sumOver stateInputs (fun k => stateSign k u * stateSign k v) =
      if u = v then (stateInputs.length : Int) else 0 := by
  classical
  rw [state_orth_factor]
  by_cases h : u = v
  · subst v
    rw [ite_eq_left rfl]
    simp only [cell_orth, ↓reduceIte, prod_const, stateInputs_length]
    change (2^16 : Int)^64 = ((2^1024 : Nat) : Int)
    rw [← Int.pow_mul]
    rw [Int.natCast_pow]
    rfl
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ : ∃ i : Fin 64, cellView u i ≠ cellView v i := by
      apply Classical.byContradiction
      intro he
      apply h
      have e : cellView u = cellView v := by
        funext j
        exact Classical.byContradiction fun hj => he ⟨j,hj⟩
      rw [← state_cell u, ← state_cell v, e]
    apply int_prod_zero_of_mem
    apply List.mem_ofFn.mpr
    refine ⟨i,?_⟩
    rw [cell_orth, ite_eq_right hi]

/-- Actual 1024-bit signed composition, not a Markov approximation:
    N W(g ∘ f)(a,b) = sum_k W(f)(a,k) W(g)(k,b), with N=2^1024. -/
theorem ph256_exact_walsh_comp (f g : S → S) (a b : S) :
    (2^1024 : Int) * walsh stateInputs stateSign (g ∘ f) a b =
      sumOver stateInputs (fun k => walsh stateInputs stateSign f a k *
        walsh stateInputs stateSign g k b) := by
  classical
  have h := walsh_comp stateInputs stateInputs stateSign f g a b
    stateInputs_nodup stateInputs_complete state_orth
  rw [stateInputs_length] at h
  simpa using h


open PheroHash.Security.PH256HuntLinear
open PheroHash.Security.PH256Trace (activeReact)
open PheroHash.Security.PH256Hunt (sum_le_mul)

theorem huntForestCost_le (a b : S) : huntForestCost a b ≤ 320 := by
  unfold huntForestCost
  have h := sum_le_mul
    (List.ofFn fun i : Fin 64 => forestCost (fun j => alignedFlag a b j (indexCell i))) 5 (by
      intro n hn
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hn
      rw [← hi]
      exact forestCost_le _)
  simpa only [List.length_ofFn] using h

theorem hunt_normalized (a b : S) :
    (huntWalsh a b).natAbs * 2^huntForestCost a b ≤ 2^1024 := by
  rcases hunt_spectrum a b with h | h
  · rw [h, Int.natAbs_zero, Nat.zero_mul]
    exact Nat.zero_le _
  · rw [h, ← Nat.pow_add, Nat.sub_add_cancel
      (Nat.le_trans (huntForestCost_le a b) (by decide : 320 ≤ 1024))]
    exact Nat.le_refl _

/-- Exact grouped React/Hunt expansion of the actual signed coefficient.
    Each product is one contribution to the sum over the intermediate
    React output mask. The normalized contribution denominator is N². -/
theorem react_hunt_walsh_comp (a b : S) :
    (2^1024 : Int) *
      walsh stateInputs stateSign
        (PheroHash.General.hunt PheroHash.General.PH256.design ∘ PheroHash.General.react) a b =
      sumOver stateInputs (fun m => reactWalsh a m * huntWalsh m b) :=
  ph256_exact_walsh_comp PheroHash.General.react
    (PheroHash.General.hunt PheroHash.General.PH256.design) a b

/-- Individual grouped contribution bound; it does not bound the
    sum of contributions of different intermediate masks. -/
theorem grouped_contribution_bound (a m b : S) :
    (reactWalsh a m * huntWalsh m b).natAbs *
      2^(activeReact a + huntForestCost m b) ≤ 2^2048 := by
  rw [Int.natAbs_mul, Nat.pow_add]
  calc
    _ = ((reactWalsh a m).natAbs * 2^activeReact a) *
        ((huntWalsh m b).natAbs * 2^huntForestCost m b) :=
          Nat.mul_mul_mul_comm _ _ _ _
    _ ≤ 2^1024 * 2^1024 := Nat.mul_le_mul (react_half_normalized a m) (hunt_normalized m b)
    _ = 2^2048 := by rw [← Nat.pow_add]

end PheroHash.Security.PH256Composition
