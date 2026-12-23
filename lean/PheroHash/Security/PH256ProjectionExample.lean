import PheroHash.Security.PH256Projection

/-! A reproducible one-round negative diagnostic for the five-state
projection condition. The full-round condition remains open. -/
namespace PheroHash.Security.PH256ProjectionExample
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Model
open PheroHash.Security.PH256CnfWitness
open PheroHash.Security.PH256Projection

def bitState (b : Nat) : S := fun r p => r.val*64+(cellIndex p).val == b

def sampleIndex (i : Fin 5) : Nat := if i = 0 then 1024 else 765+i.val

def sample (i : Fin 5) : S := bitState (sampleIndex i)

def coords (i : Fin 766) : Fin 16 × PheroHash.General.Cell 8 :=
  (Fin.ofNat 16 (i.val/64),indexCell (Fin.ofNat 64 (i.val%64)))

theorem stateBits_injective (x y : S) (h : stateBits x = stateBits y) : x = y := by
  funext j p
  rw [← stateBits_get x j p,← stateBits_get y j p,h]

theorem example_distinct :
    ∀ i j : Fin 5, sample i = sample j → i=j := by
  have h : ∀ i j : Fin 5, stateBits (sample i) = stateBits (sample j) → i=j := by native_decide
  intro i j e
  exact h i j (congrArg stateBits e)

theorem example_endpoint :
    ∀ i : Fin 5, diffAt 0 1 (bitState 0) (sample i) = diffAt 0 1 (bitState 0) (sample 0) := by
  have h : ∀ i : Fin 5, stateBits (diffAt 0 1 (bitState 0) (sample i)) =
      stateBits (diffAt 0 1 (bitState 0) (sample 0)) := by native_decide
  intro i
  exact stateBits_injective _ _ (h i)

theorem example_projection :
    ∀ i : Fin 5, project coords (sample i) = project coords (sample 0) := by
  intro i
  funext p
  have h : ∀ i : Fin 5, ∀ p : Fin 766,
      project coords (sample i) p = project coords (sample 0) p := by native_decide
  exact h i p

/-- A real counterexample to the sufficient certificate criterion at
one round. It does not disprove a 256-bit endpoint probability bound. -/
theorem one_round_five_witness :
    ∃ xs : Fin 5 → S,
      (∀ i j, xs i = xs j → i = j) ∧
      (∀ i, diffAt 0 1 (bitState 0) (xs i) = diffAt 0 1 (bitState 0) (xs 0)) ∧
      (∀ i, project coords (xs i) = project coords (xs 0)) :=
  ⟨sample,example_distinct,example_endpoint,example_projection⟩

end PheroHash.Security.PH256ProjectionExample
