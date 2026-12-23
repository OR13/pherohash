import PheroHash.Security.PH256Transcript

/-! A chosen-message capacity collision can be extended to an actual
full-state PH-256 collision by adding one rate block. This is the
constructive converse for a specific (first-block) attack surface;
it says nothing about how to find such a collision cheaply. -/
namespace PheroHash.Security.PH256CapacityBridge
open PheroHash.General
open PheroHash.General.PH256
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Transcript
open PheroHash.Security.PH256Goals

def rateDifference (s t : S) : List UInt8 :=
  PH256Goals.rateBytes (fun i p => s i p ^^ t i p)

theorem difference_length (s t : S) : (rateDifference s t).length = 64 :=
  rateBytes_length _

theorem align_rate (s t : S) (hc : PH256.capacity s = PH256.capacity t) :
    PH256.xorBlock s (rateDifference s t) = t := by
  funext i p
  by_cases hi : i.val < 8
  · unfold PH256.xorBlock
    rw [ite_eq_left hi]
    let j := 8*i.val+p.2.val
    have hj : j < (rateDifference s t).length := by rw [difference_length]; dsimp [j]; omega
    change (s i p ^^ ((rateDifference s t).getD j 0).toBitVec.getLsbD p.1.val) = _
    rw [← List.getElem_eq_getD (h := hj) 0]
    simp only [rateDifference,PH256Goals.rateBytes,List.getElem_map,List.getElem_range,readByte_bit]
    have ri : Fin.ofNat 16 (j/8) = i := by
      apply Fin.eq_of_val_eq
      simp [Fin.val_ofNat,j]
      omega
    have cy : Fin.ofNat 8 (j%8) = p.2 := by
      apply Fin.eq_of_val_eq
      simp [Fin.val_ofNat,j]
    rw [ri,cy]
    cases he : s i p <;> cases ht : t i p <;> rfl
  · simp only [PH256.xorBlock,hi,ite_false]
    exact partEq_capacity _ _ hc i p (by simp [selected,hi])

theorem zero_block (s : S) : PH256.xorBlock s (List.replicate 64 0) = s := by
  funext i p
  unfold PH256.xorBlock
  by_cases hi : i.val < 8
  · rw [ite_eq_left hi]
    have he : 8*i.val+p.2.val < (List.replicate 64 (0 : UInt8)).length := by simp; omega
    rw [← List.getElem_eq_getD (h := he) 0]
    rw [List.getElem_replicate]
    simp
  · simp [hi]

def alignedPadding : List UInt8 :=
  [PH256.domain] ++ List.replicate 62 0 ++ [0x80]

theorem alignedPadding_length : alignedPadding.length = 64 := by decide

theorem blocks_two (a b : List UInt8) (ha : a.length = 64) (hb : b.length = 64) :
    blocks (a++b) = [a,b,alignedPadding] := by
  have hp : PheroHash.General.Sponge.pad PH256.rate PH256.domain (a++b) =
      a++b++alignedPadding := by
    simp [PheroHash.General.Sponge.pad,PH256.rate,ha,hb,alignedPadding,List.append_assoc]
  unfold blocks
  rw [hp]
  have hl : (a++b++alignedPadding).length = 192 := by simp [ha,hb,alignedPadding_length]
  rw [hl]
  have step (x y : List UInt8) (hx : x.length = 64) :
      (x++y).take PH256.rate = x ∧ (x++y).drop PH256.rate = y := by
    rw [show PH256.rate = x.length by exact hx.symm]
    simp
  have e1 := step a (b++alignedPadding) ha
  have e2 := step b alignedPadding hb
  rw [List.append_assoc]
  cases a with
  | nil => simp at ha
  | cons x xs =>
    rw [List.cons_append,PheroHash.General.Sponge.chunks]
    all_goals try (solve | exact fun h => nomatch h)
    rw [← List.cons_append,e1.1,e1.2]
    cases b with
    | nil => simp at hb
    | cons y ys =>
      rw [List.cons_append,PheroHash.General.Sponge.chunks]
      all_goals try (solve | exact fun h => nomatch h)
      rw [← List.cons_append,e2.1,e2.2]
      have he : PheroHash.General.Sponge.chunks PH256.rate 190 alignedPadding = [alignedPadding] := by decide
      rw [he]

/-- Given two distinct first rate blocks that produce the same hidden
capacity, explicitly choose a second block to merge their states.
The messages have equal length, so the final padding is identical. -/
theorem capacity_collision_to_hash (P : S → S) (a b : List UInt8)
    (ha : a.length = 64) (hb : b.length = 64) (hne : a ≠ b)
    (hcap : PH256.capacity (P (PH256.xorBlock PH256.initial a)) =
      PH256.capacity (P (PH256.xorBlock PH256.initial b))) :
    let d := rateDifference (P (PH256.xorBlock PH256.initial a))
      (P (PH256.xorBlock PH256.initial b))
    let m := a++d
    let m' := b++List.replicate 64 0
    m ≠ m' ∧ absorbedUnder P m = absorbedUnder P m' ∧ digestUnder P m = digestUnder P m' := by
  dsimp only
  let d := rateDifference (P (PH256.xorBlock PH256.initial a)) (P (PH256.xorBlock PH256.initial b))
  have hd : d.length = 64 := difference_length _ _
  have hn : a++d ≠ b++List.replicate 64 0 := by
    intro h
    have he := congrArg (List.take 64) h
    rw [List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega),← ha,List.take_length,ha,← hb,List.take_length] at he
    exact hne he
  have hmerge : absorbedUnder P (a++d) = absorbedUnder P (b++List.replicate 64 0) := by
    rw [absorbedUnder_prefix,absorbedUnder_prefix,blocks_two _ _ ha hd,blocks_two _ _ hb (by simp)]
    unfold prefixUnder PheroHash.General.Sponge.absorbB PheroHash.General.Sponge.absorb1
    simp only [List.foldl_cons,List.foldl_nil]
    rw [align_rate _ _ hcap,zero_block]
  exact ⟨hn,hmerge,congrArg PH256Goals.rateBytes hmerge⟩

/-- An explicit collision construction against the exact reference
PH-256 XOF, conditional on finding a collision of first-block
capacities. No ideal-permutation hypothesis is used. -/
theorem actual_capacity_collision (a b : List UInt8)
    (ha : a.length = 64) (hb : b.length = 64) (hne : a ≠ b)
    (hcap : PH256.capacity (PH256.permutation (PH256.xorBlock PH256.initial a)) =
      PH256.capacity (PH256.permutation (PH256.xorBlock PH256.initial b))) :
    let d := rateDifference (PH256.permutation (PH256.xorBlock PH256.initial a))
      (PH256.permutation (PH256.xorBlock PH256.initial b))
    Collision 64 (a++d) (b++List.replicate 64 0) := by
  have h := capacity_collision_to_hash PH256.permutation a b ha hb hne hcap
  dsimp only at h ⊢
  exact ⟨h.1,by simpa only [digestUnder_actual] using h.2.2⟩

/-- Even a bijective permutation fails as a hash if its capacity
evolution ignores the rate entirely: any distinct first rate blocks
give a constructive collision. This is a design obligation, not a
claim that the actual PH-256 permutation has this defect. -/
theorem capacity_independent_collision (P : S → S)
    (hcap : ∀ s t, PH256.capacity s = PH256.capacity t →
      PH256.capacity (P s) = PH256.capacity (P t)) :
    ∃ m m', m ≠ m' ∧ digestUnder P m = digestUnder P m' := by
  let a : List UInt8 := List.replicate 64 0
  let b : List UInt8 := List.replicate 64 1
  have hc : PH256.capacity (PH256.xorBlock PH256.initial a) =
      PH256.capacity (PH256.xorBlock PH256.initial b) :=
    (PH256.capacity_preserved _ _).trans (PH256.capacity_preserved _ _).symm
  have h := capacity_collision_to_hash P a b (by decide) (by decide) (by decide) (hcap _ _ hc)
  exact ⟨_,_,h.1,h.2.2⟩

end PheroHash.Security.PH256CapacityBridge
