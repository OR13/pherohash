import PheroHash.Security.CnfWitness
import PheroHash.Security.PH256Encoder
import PheroHash.Security.PH256Trace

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


/-- The model's actual 64 equality pairs, with unchanged clause order. -/
theorem matchActivity_shape (f : Cnf) (act out : Array Lit) :
    (PH256Encoder.matchActivity act out).run f =
      ((), { f with clauses := f.clauses ++ (PH256Encoder.activityClauses act out).toArray }) := rfl

theorem activity_clause_shape (act out : Array Lit) (c : Clause)
    (hc : c ∈ PH256Encoder.activityClauses act out) :
    ∃ i < 64, c = #[-act[i]!,out[i]!] ∨ c = #[act[i]!,-out[i]!] := by
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hc
  exact ⟨i,List.mem_range.mp hi,by simpa using he⟩

/-- When the two arrays represent equal activity flags, the exact
equality clauses emitted by the PH-256 encoder are satisfied. -/
theorem matchActivity_witness (f : Cnf) (v : Assignment) (act out : Array Lit)
    (hb : bounded f) (hs : satisfied f v)
    (hact : act.size = 64) (hout : out.size = 64)
    (ha : ∀ l ∈ act.toList, validLit f.vars l)
    (ho : ∀ l ∈ out.toList, validLit f.vars l)
    (he : ∀ i < 64, litValue v act[i]! = litValue v out[i]!) :
    bounded ((PH256Encoder.matchActivity act out).run f).2 ∧
    satisfied ((PH256Encoder.matchActivity act out).run f).2 v := by
  rw [matchActivity_shape]
  have av (i : Nat) (hi : i < 64) : validLit f.vars act[i]! := by
    have hh : i < act.size := by rwa [hact]
    rw [getElem!_pos act i hh]
    exact ha _ (Array.getElem_mem_toList hh)
  have ov (i : Nat) (hi : i < 64) : validLit f.vars out[i]! := by
    have hh : i < out.size := by rwa [hout]
    rw [getElem!_pos out i hh]
    exact ho _ (Array.getElem_mem_toList hh)
  have hbc : ∀ c ∈ (PH256Encoder.activityClauses act out).toArray.toList, ∀ l ∈ c.toList,
      validLit f.vars l := by
    intro c hc l hl
    rcases activity_clause_shape _ _ _ hc with ⟨i,hi,rfl | rfl⟩
    · change l ∈ [-act[i]!,out[i]!] at hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · exact (valid_neg _ _).mpr (av i hi)
      · exact ov i hi
    · change l ∈ [act[i]!,-out[i]!] at hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · exact av i hi
      · exact (valid_neg _ _).mpr (ov i hi)
  have hsc : ∀ c ∈ (PH256Encoder.activityClauses act out).toArray.toList, clauseSat v c := by
    intro c hc
    rcases activity_clause_shape _ _ _ hc with ⟨i,hi,rfl | rfl⟩
    · apply pairClause_sat
      rw [lit_neg _ _ (valid_nonzero _ _ (av i hi)),he i hi]
      cases litValue v out[i]! <;> decide
    · apply pairClause_sat
      rw [lit_neg _ _ (valid_nonzero _ _ (ov i hi)),he i hi]
      cases litValue v out[i]! <;> decide
  exact append_bounded_sat f v v f.vars _ (Nat.le_refl _) hb hs
    (agree_refl _ _) hbc hsc



/-- Conversely, satisfying the emitted activity pairs forces identical
Boolean flags. -/
theorem matchActivity_sound (f : Cnf) (v : Assignment) (act out : Array Lit)
    (hact : act.size = 64) (hout : out.size = 64)
    (ha : ∀ l ∈ act.toList, validLit f.vars l)
    (ho : ∀ l ∈ out.toList, validLit f.vars l)
    (hs : satisfied ((PH256Encoder.matchActivity act out).run f).2 v) :
    ∀ i < 64, litValue v act[i]! = litValue v out[i]! := by
  rw [matchActivity_shape] at hs
  intro i hi
  have av : validLit f.vars act[i]! := by
    have hh : i < act.size := by rwa [hact]
    rw [getElem!_pos act i hh]
    exact ha _ (Array.getElem_mem_toList hh)
  have ov : validLit f.vars out[i]! := by
    have hh : i < out.size := by rwa [hout]
    rw [getElem!_pos out i hh]
    exact ho _ (Array.getElem_mem_toList hh)
  have h1 : (#[-act[i]!,out[i]!] : Clause) ∈ PH256Encoder.activityClauses act out :=
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩
  have h2 : (#[act[i]!,-out[i]!] : Clause) ∈ PH256Encoder.activityClauses act out :=
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩
  have e (c : Clause) (hc : c ∈ PH256Encoder.activityClauses act out) : clauseSat v c := by
    apply hs
    change c ∈ (f.clauses ++ (PH256Encoder.activityClauses act out).toArray).toList
    rw [Array.toList_append,List.toList_toArray]
    exact List.mem_append_right _ hc
  have h1' := (clauseSat_list v _).mp (e _ h1)
  have h2' := (clauseSat_list v _).mp (e _ h2)
  simp only [List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false] at h1' h2'
  rw [lit_neg _ _ (valid_nonzero _ _ av)] at h1'
  rw [lit_neg _ _ (valid_nonzero _ _ ov)] at h2'
  cases hA : litValue v act[i]! <;> cases hO : litValue v out[i]! <;> simp_all

theorem matchActivity_exact (f : Cnf) (v : Assignment) (act out : Array Lit)
    (hb : bounded f) (hs : satisfied f v)
    (hact : act.size = 64) (hout : out.size = 64)
    (ha : ∀ l ∈ act.toList, validLit f.vars l)
    (ho : ∀ l ∈ out.toList, validLit f.vars l) :
    satisfied ((PH256Encoder.matchActivity act out).run f).2 v ↔
      ∀ i < 64, litValue v act[i]! = litValue v out[i]! :=
  ⟨matchActivity_sound _ _ _ _ hact hout ha ho,
   fun h => (matchActivity_witness _ _ _ _ hb hs hact hout ha ho h).2⟩



theorem activity_flags (d : S) :
    (List.range 64).map (fun c => active (cellView d (Fin.ofNat 64 c))) =
      List.ofFn (fun i : Fin 64 => active (cellView d i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  have e : Fin.ofNat 64 i = ⟨i,by simpa using hj⟩ := by
    apply Fin.eq_of_val_eq
    have h : i < 64 := by simpa using hj
    simp [Fin.val_ofNat,Nat.mod_eq_of_lt h]
  rw [e]

theorem activity_weight (v : Assignment) (act : Array Lit) (d : S)
    (h : act.toList.map (litValue v) =
      (List.range 64).map fun c => active (cellView d (Fin.ofNat 64 c))) :
    act.toList.countP (litValue v) = PH256Trace.activeReact d := by
  unfold PH256Trace.activeReact
  rw [← activity_flags,← h,List.countP_map]
  rfl


theorem react_charge_weight (v : Assignment) (act : Array Lit) (d : S)
    (h : act.toList.map (litValue v) =
      (List.range 64).map fun c => active (cellView d (Fin.ofNat 64 c))) :
    (act ++ act).toList.countP (litValue v) = 2 * PH256Trace.activeReact d := by
  rw [Array.toList_append,List.countP_append,activity_weight _ _ _ h]
  omega

/-- The witness flags have exactly one literal for each physical cell. -/
theorem activity_size (v : Assignment) (act : Array Lit) (d : S)
    (h : act.toList.map (litValue v) =
      (List.range 64).map fun c => active (cellView d (Fin.ofNat 64 c))) :
    act.size = 64 := by
  have e := congrArg List.length h
  simpa using e

theorem activity_at (v : Assignment) (act : Array Lit) (d : S)
    (h : act.toList.map (litValue v) =
      (List.range 64).map fun c => active (cellView d (Fin.ofNat 64 c)))
    (i : Fin 64) : litValue v act[i.val]! = active (cellView d i) := by
  rw [activity_flags] at h
  have hi : i.val < act.size := by rw [activity_size v act d (h.trans (activity_flags d).symm)]; exact i.isLt
  have e := List.getElem_of_eq h (i := i.val) (by simpa using hi)
  simp only [List.getElem_map,Array.getElem_toList,List.getElem_ofFn] at e
  rw [getElem!_pos act _ hi]
  exact e

theorem represents_agreeThrough (f : Cnf) (v w : Assignment) (s : Sym) (d : S)
    (hb : symBounded f s) (h : represents v s d)
    (he : agreeThrough f.vars v w) : represents w s d := by
  refine ⟨h.1,?_⟩
  intro j p
  have hi := index_valid s h.1 j (cellIndex p)
  have hv : validLit f.vars s[j.val*64+(cellIndex p).val]! := by
    rw [getElem!_pos s _ hi]
    exact hb _ (Array.getElem_mem_toList hi)
  rw [lit_agreeThrough _ _ _ _ he hv]
  exact h.2 j p

theorem activity_agreeThrough (f : Cnf) (v w : Assignment) (act : Array Lit)
    (hb : ∀ l ∈ act.toList, validLit f.vars l)
    (he : agreeThrough f.vars v w) :
    act.toList.map (litValue w) = act.toList.map (litValue v) := by
  apply List.map_congr_left
  intro l hl
  exact lit_agreeThrough _ _ _ _ he (hb l hl)

theorem weight_agreeThrough (f : Cnf) (v w : Assignment) (act : Array Lit)
    (hb : ∀ l ∈ act.toList, validLit f.vars l)
    (he : agreeThrough f.vars v w) :
    act.toList.countP (litValue w) = act.toList.countP (litValue v) := by
  apply List.countP_congr
  intro l hl
  rw [lit_agreeThrough _ _ _ _ he (hb l hl)]

/-- The emitted initial anchor adds a satisfied unit clause without
changing any variable or introducing an extra condition on later rounds. -/
theorem anchor_witness (f : Cnf) (v : Assignment) (act : Array Lit) (d : S)
    (hb : bounded f) (hs : satisfied f v)
    (ha : ∀ l ∈ act.toList, validLit f.vars l)
    (h : act.toList.map (litValue v) =
      (List.range 64).map fun c => active (cellView d (Fin.ofNat 64 c)))
    (ht : active (cellView d 0) = true) :
    bounded ((add #[act[0]!]).run f).2 ∧
      satisfied ((add #[act[0]!]).run f).2 v := by
  have hi : 0 < act.size := by rw [activity_size v act d h]; decide
  apply add_preserves f v _ hb hs
  · intro l hl
    change l ∈ [act[0]!] at hl
    simp only [List.mem_singleton] at hl
    subst l
    rw [getElem!_pos act _ hi]
    exact ha _ (Array.getElem_mem_toList hi)
  · refine ⟨act[0]!,by simp,?_⟩
    exact (activity_at v act d h 0).trans ht

end PheroHash.Security.PH256CnfWitness
