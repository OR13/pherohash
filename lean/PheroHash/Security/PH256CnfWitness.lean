import PheroHash.Security.CnfWitness
import PheroHash.Security.PH256Encoder
import PheroHash.Security.PH256React

/-!
# Constructive witnesses for PH-256 encoder cell activity

This instantiates the actual variable and OR-gadget witness constructors
on PH-256's 1024 row-major literals. All previous assignments remain
valid, and the output activity literals evaluate to the actual 64 cell
activity flags. The remaining ordered Hunt/leak/spread and full counter
construction require additional proofs.
-/
namespace PheroHash.Security.PH256CnfWitness
open PheroHash.Encoder
open PheroHash.Security.PH256React
open PheroHash.Security.CnfWitness

def represents (v : Assignment) (s : Sym) (d : S) : Prop :=
  s.size = 1024 ∧ ∀ j : Fin 16, ∀ p : PheroHash.General.Cell 8,
    litValue v s[j.val*64+(cellIndex p).val]! = d j p

def symBounded (f : Cnf) (s : Sym) : Prop :=
  ∀ l ∈ s.toList, validLit f.vars l

theorem index_valid (s : Sym) (h : s.size = 1024)
    (j : Fin 16) (i : Fin 64) : j.val*64+i.val < s.size := by omega

theorem cellInputs_valid (f : Cnf) (s : Sym) (hs : s.size = 1024)
    (hb : symBounded f s) :
    ∀ a ∈ PH256Encoder.cellInputs s, ∀ l ∈ a.toList, validLit f.vars l := by
  intro a ha l hl
  unfold PH256Encoder.cellInputs at ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  rw [Array.toList_map] at hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  have hc' := List.mem_range.mp hc
  have hj' : j < 16 := by simpa using hj
  have hi : j*64+c < s.size := by omega
  rw [getElem!_pos s _ hi]
  exact hb _ (Array.getElem_mem_toList hi)

theorem cellValue (v : Assignment) (s : Sym) (d : S) (h : represents v s d)
    (i : Fin 64) :
    orValue v ((Array.range 16).map fun j => s[j*64+i.val]!) =
      active (cellView d i) := by
  rw [Bool.eq_iff_iff, active_iff]
  unfold orValue
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b,hb,ht⟩
    obtain ⟨l,hl,hv⟩ := List.mem_map.mp hb
    rw [Array.toList_map] at hl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    have hj' : j < 16 := by simpa using hj
    refine ⟨⟨j,hj'⟩,?_⟩
    have e := h.2 ⟨j,hj'⟩ (indexCell i)
    rw [cell_index] at e
    exact e.symm.trans (hv.trans ht)
  · intro hact
    obtain ⟨j,hj⟩ := hact
    have e := h.2 j (indexCell i)
    rw [cell_index] at e
    refine ⟨true,List.mem_map.mpr ⟨s[j.val*64+i.val]!,?_,e.trans hj⟩,rfl⟩
    rw [Array.toList_map]
    exact List.mem_map.mpr ⟨j.val,by simp,rfl⟩

theorem cellOr_values (v : Assignment) (s : Sym) (d : S) (h : represents v s d) :
    (PH256Encoder.cellInputs s).map (orValue v) =
      (List.range 64).map (fun c => active (cellView d (Fin.ofNat 64 c))) := by
  unfold PH256Encoder.cellInputs
  rw [List.map_map]
  apply List.map_congr_left
  intro c hc
  have hc' := List.mem_range.mp hc
  have e := cellValue v s d h ⟨c,hc'⟩
  have ce : Fin.ofNat 64 c = ⟨c,hc'⟩ := by
    apply Fin.eq_of_val_eq
    simp [Fin.val_ofNat, Nat.mod_eq_of_lt hc']
  rw [ce]
  exact e

/-- Fresh cell-activity variables universally admit a satisfying
extension equal to the concrete cell activity, not a sampled trace. -/

theorem cellOr_witness (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (hb : bounded f) (hs : satisfied f v) (hr : represents v s d)
    (hbound : symBounded f s) :
    let result := (PH256Encoder.cellOr s).run f
    ∃ w, agreeThrough f.vars v w ∧ f.vars ≤ result.2.vars ∧
      bounded result.2 ∧ satisfied result.2 w ∧
      (∀ l ∈ result.1.toList, validLit result.2.vars l) ∧
      result.1.toList.map (litValue w) =
        (List.range 64).map (fun c => active (cellView d (Fin.ofNat 64 c))) := by
  unfold PH256Encoder.cellOr
  rw [← cellOr_values v s d hr]
  exact orManyArray_witness f v (PH256Encoder.cellInputs s) hb hs
    (cellInputs_valid f s hr.1 hbound)

def stateBits (d : S) : Array Bool :=
  (Array.range 1024).map fun i =>
    d (Fin.ofNat 16 (i/64)) (indexCell (Fin.ofNat 64 (i%64)))

theorem stateBits_size (d : S) : (stateBits d).size = 1024 := by simp [stateBits]

theorem stateBits_get (d : S) (j : Fin 16) (p : PheroHash.General.Cell 8) :
    (stateBits d)[j.val*64+(cellIndex p).val]! = d j p := by
  have h : j.val*64+(cellIndex p).val < (stateBits d).size := by rw [stateBits_size]; omega
  unfold stateBits at h ⊢
  rw [getElem!_pos ( (Array.range 1024).map (fun i => d (Fin.ofNat 16 (i/64)) (indexCell (Fin.ofNat 64 (i%64))))) _ h]
  simp only [Array.getElem_map,Array.getElem_range]
  have r : Fin.ofNat 16 ((j.val*64+(cellIndex p).val)/64) = j := by
    apply Fin.eq_of_val_eq
    simp [Fin.val_ofNat]
    omega
  have c : Fin.ofNat 64 ((j.val*64+(cellIndex p).val)%64) = cellIndex p := by
    apply Fin.eq_of_val_eq
    simp [Fin.val_ofNat]
  rw [r,c,index_cell]

/-- The actual 1024-variable allocator can represent any desired PH-256
state-difference, with a satisfying extension of the existing CNF. -/
theorem initial_witness (f : Cnf) (v : Assignment) (d : S)
    (hb : bounded f) (hs : satisfied f v) :
    let result := (freshN 1024).run f
    ∃ w, agreeThrough f.vars v w ∧ bounded result.2 ∧
      satisfied result.2 w ∧ symBounded result.2 result.1 ∧
      represents w result.1 d := by
  let bits := stateBits d
  let w := setBlock v f.vars bits
  have h := freshN_witness f v bits hb hs
  dsimp only at h
  have e : bits.size = 1024 := stateBits_size d
  let r := (freshN bits.size).run f
  change ∃ u, agreeThrough f.vars v u ∧ bounded ((freshN 1024).run f).2 ∧
      satisfied ((freshN 1024).run f).2 u ∧ symBounded ((freshN 1024).run f).2 ((freshN 1024).run f).1 ∧
      represents u ((freshN 1024).run f).1 d
  rw [← e]
  refine ⟨w,h.1,h.2.1,h.2.2.1,?_,?_,?_⟩
  · intro l hl
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hl
    have hi' : i < bits.size := by
      simpa only [Array.length_toList,freshN_size] using hi
    have hv := (h.2.2.2 ⟨i,hi'⟩).1
    have he' : r.1[i]! = l := by
      rw [getElem!_pos r.1 i (by rw [show r.1.size = bits.size from freshN_size _ _]; exact hi')]
      exact he
    rwa [he'] at hv
  · exact freshN_size _ _ |>.trans e
  · intro j p
    have hi : j.val*64+(cellIndex p).val < bits.size := by rw [e]; omega
    have hh := (h.2.2.2 ⟨j.val*64+(cellIndex p).val,hi⟩).2
    have hbit := stateBits_get d j p
    rw [getElem!_pos (stateBits d) (j.val*64+(cellIndex p).val) hi] at hbit
    exact hh.trans hbit

end PheroHash.Security.PH256CnfWitness
