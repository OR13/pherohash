import PheroHash.Security.PH256Cut

/-!
# Projection multiplicity certificates for actual endpoint populations

A projection with k retained bits has at most 2^k labels. If an
endpoint relation has at most m distinct full states per label, its
population is at most m * 2^k. The absence of an (m+1)-state
witness is a concrete satisfiability target that does not require
enumerating all fibers or treating local trail probabilities as
independent. No such certificate for full PH-256 is claimed here.
-/
namespace PheroHash.Security.PH256Projection
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256Model
open PheroHash.Security.PH256Fibers
open PheroHash.Security.PH256Cut
open PheroHash.Security.LocalCounts

def project (coords : Fin k → Fin 16 × PheroHash.General.Cell 8)
    (s : S) : Fin k → Bool :=
  fun i => s (coords i).1 (coords i).2

/-- Projecting a finite endpoint population onto k bits and bounding
each fiber gives an unconditional count bound, conditional only on
the supplied fiber bound. -/
theorem endpoint_projection_upper (r n k m : Nat) (d b : S)
    (key : S → Fin k → Bool)
    (h : ∀ p : Fin k → Bool,
      (endpointInputs r n d b).countP (fun x => @decide _ (Classical.propDecidable (key x = p))) ≤ m) :
    endpointCount r n d b ≤ 2^k*m := by
  classical
  letI : DecidableEq (Fin k → Bool) := fun a b => Classical.propDecidable (a = b)
  letI : BEq (Fin k → Bool) := instBEqOfDecidableEq
  letI : LawfulBEq (Fin k → Bool) := inferInstance
  let ps := assignments bools k
  have hp := PheroHash.Security.Differential.partition_count key
    (endpointInputs r n d b) ps (assignments_nodup _ bools_nodup _)
    (fun x _ => assignments_complete _ bools_complete _ (key x))
  change (ps.map (fun p => (endpointInputs r n d b).countP
      (fun x => @decide _ (Classical.propDecidable (key x = p))))).sum = endpointCount r n d b at hp
  rw [← hp]
  have hb := sum_map_le ps
    (fun p => (endpointInputs r n d b).countP (fun x => decide (key x = p)))
    (fun _ => m) (fun p _ => h p)
  rw [show (ps.map fun _ => m) = List.replicate ps.length m from List.map_const,
    List.sum_replicate_nat,show ps.length = 2^k from by simp [ps,assignments_length,bools]] at hb
  exact hb

/-- A bound on a finite fiber is equivalent to excluding a list of
m+1 pairwise distinct states satisfying its endpoint and projection
conditions. This direction extracts a concrete counterexample whenever
a proposed multiplicity bound fails. -/
theorem large_fiber_witness (r n k m : Nat) (d b : S)
    (key : S → Fin k → Bool) (p : Fin k → Bool)
    (h : m < (endpointInputs r n d b).countP
      (fun x => @decide _ (Classical.propDecidable (key x = p)))) :
    ∃ xs : List S, xs.length = m+1 ∧ xs.Nodup ∧
      ∀ x ∈ xs, diffAt r n d x = b ∧ key x = p := by
  classical
  let ys := (endpointInputs r n d b).filter (fun x => decide (key x = p))
  have hy : m+1 ≤ ys.length := by
    dsimp only [ys]
    rw [← List.countP_eq_length_filter]
    omega
  let xs := ys.take (m+1)
  refine ⟨xs,by rw [List.length_take,Nat.min_eq_left hy],?_,?_⟩
  · apply List.Nodup.sublist (List.take_sublist _ _)
    apply List.Nodup.sublist (List.filter_sublist)
    unfold endpointInputs
    exact List.Nodup.sublist List.filter_sublist stateInputs_nodup
  · intro x hx
    have hy' := List.mem_of_mem_take hx
    have hf := List.mem_filter.mp hy'
    have hp := List.mem_filter.mp hf.1
    exact ⟨of_decide_eq_true hp.2,of_decide_eq_true hf.2⟩

/-- Absence of m+1 distinct equal-projection endpoint witnesses implies
the numerical bound without counting or listing all possible endpoints.
The witness exclusion is a separate explicit proof obligation. -/
theorem endpoint_no_witness_upper (r n k m : Nat) (d b : S)
    (key : S → Fin k → Bool)
    (h : ∀ p : Fin k → Bool, ¬ ∃ xs : List S, xs.length = m+1 ∧ xs.Nodup ∧
        ∀ x ∈ xs, diffAt r n d x = b ∧ key x = p) :
    endpointCount r n d b ≤ 2^k*m := by
  apply endpoint_projection_upper r n k m d b key
  intro p
  apply Classical.byContradiction
  intro hn
  exact h p (large_fiber_witness r n k m d b key p (by omega))

set_option exponentiation.threshold 1024 in
/-- A precise sufficient condition for a 2^-256 *endpoint differential*
probability bound: no five distinct inputs sharing 766 projected bits
can yield the same fixed input/output difference. The premise remains
unproved for PH-256. This is not a sponge collision or preimage proof. -/
theorem endpoint_target256_if (r n : Nat) (d b : S)
    (key : S → Fin 766 → Bool)
    (h : ∀ p : Fin 766 → Bool, ¬ ∃ xs : List S, xs.length = 5 ∧ xs.Nodup ∧
        ∀ x ∈ xs, diffAt r n d x = b ∧ key x = p) :
    endpointCount r n d b ≤ 2^768 := by
  have hbound := endpoint_no_witness_upper r n 766 4 d b key h
  rw [show (2:Nat)^766 * 4 = 2^768 from by
    rw [show (4:Nat) = 2^2 from rfl,← Nat.pow_add]] at hbound
  exact hbound

/-- A fixed-size witness formulation suited to a Boolean encoder:
five distinct base states, their ten permutation evaluations, and
equal output differences and retained coordinates. A successful
UNSAT proof of this condition would imply the target endpoint bound.
A satisfying witness alone would not disprove the target because the
projection criterion is sufficient, not necessary. -/
theorem endpoint_target256_if_no_five (r n : Nat) (d b : S)
    (coords : Fin 766 → Fin 16 × PheroHash.General.Cell 8)
    (h : ¬ ∃ xs : Fin 5 → S,
      (∀ i j, xs i = xs j → i = j) ∧
      (∀ i, diffAt r n d (xs i) = diffAt r n d (xs 0)) ∧
      (∀ i, project coords (xs i) = project coords (xs 0))) :
    endpointCount r n d b ≤ 2^768 := by
  apply endpoint_target256_if r n d b (project coords)
  intro p hp
  obtain ⟨ys,hy,hnd,hfiber⟩ := hp
  let xs : Fin 5 → S := fun i => ys[i.val]'(by rw [hy]; exact i.isLt)
  have hf (i : Fin 5) : diffAt r n d (xs i) = b ∧ project coords (xs i) = p :=
    hfiber _ (List.getElem_mem (by rw [hy]; exact i.isLt))
  apply h
  refine ⟨xs,?_,fun i => (hf i).1.trans (hf 0).1.symm,
    fun i => (hf i).2.trans (hf 0).2.symm⟩
  intro i j he
  apply Fin.eq_of_val_eq
  exact hnd.getElem_inj.mp he

end PheroHash.Security.PH256Projection
