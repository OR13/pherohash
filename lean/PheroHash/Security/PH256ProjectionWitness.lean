import PheroHash.Security.PH256ProjectionEncoder

/-! Witness composition for the concrete five-state projection query. -/
namespace PheroHash.Security.PH256ProjectionWitness
open PheroHash.Encoder
open PheroHash.General
open PheroHash.Security.CnfWitness
open PheroHash.Security.PH256React
open PheroHash.Security.PH256CnfWitness
open PheroHash.Security.PH256LinearWitness
open PheroHash.Security.PH256Exact
open PheroHash.Security.PH256ProjectionEncoder
open PheroHash.Security.PH256Model
open PheroHash.Security.PH256Trace

def decoded (v : Assignment) (a : Sym) : S :=
  fun j p => litValue v a[j.val*64+(cellIndex p).val]!

theorem decoded_rep (v : Assignment) (a : Sym) (h : a.size = 1024) :
    represents v a (decoded v a) := ⟨h,fun _ _ => rfl⟩

theorem decoded_eq (v : Assignment) (a : Sym) (d : S) (h : represents v a d) :
    decoded v a = d := funext fun j => funext (h.2 j)

theorem decoded_agree (f : Cnf) (v w : Assignment) (a : Sym) (ha : a.size = 1024)
    (hb : symBounded f a) (he : agreeThrough f.vars v w) :
    decoded w a = decoded v a :=
  decoded_eq _ _ _ (represents_agreeThrough _ _ _ _ _ hb (decoded_rep _ _ ha) he)

structure UnitWitness (f : Cnf) (v : Assignment) (g : Cnf) where
  w : Assignment
  monotone : f.vars ≤ g.vars
  agreement : agreeThrough f.vars v w
  bounds : bounded g
  sat : satisfied g w

def unitJoin (f g h : Cnf) (v : Assignment)
    (p : UnitWitness f v g) (q : UnitWitness g p.w h) :
    UnitWitness f v h :=
  ⟨q.w,Nat.le_trans p.monotone q.monotone,
    agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement,q.bounds,q.sat⟩

theorem equalPrefix_shape (f : Cnf) (a b : Sym) (n : Nat) :
    (equalPrefix a b n).run f = ((), {f with clauses := f.clauses ++ (equalClauses a b n).toArray}) := rfl

theorem equalPrefix_witness (f : Cnf) (v : Assignment) (a b : Sym) (n : Nat)
    (hb : bounded f) (hs : satisfied f v)
    (ha : ∀ i < n, validLit f.vars a[i]!)
    (hc : ∀ i < n, validLit f.vars b[i]!)
    (he : ∀ i < n, litValue v a[i]! = litValue v b[i]!) :
    Nonempty (UnitWitness f v ((equalPrefix a b n).run f).2) := by
  rw [equalPrefix_shape]
  have clauses (c : Clause) (hc' : c ∈ equalClauses a b n) :
      ∃ i < n, c = #[-a[i]!, b[i]!] ∨ c = #[a[i]!,-b[i]!] := by
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hc'
    exact ⟨i,List.mem_range.mp hi,by simpa using h⟩
  have hbound : ∀ c ∈ (equalClauses a b n).toArray.toList,
      ∀ l ∈ c.toList, validLit f.vars l := by
    intro c hc' l hl
    rcases clauses c hc' with ⟨i,hi,rfl | rfl⟩
    · change l ∈ [-a[i]!, b[i]!] at hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · exact (valid_neg _ _).mpr (ha i hi)
      · exact hc i hi
    · change l ∈ [a[i]!,-b[i]!] at hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · exact ha i hi
      · exact (valid_neg _ _).mpr (hc i hi)
  have hsat : ∀ c ∈ (equalClauses a b n).toArray.toList, clauseSat v c := by
    intro c hc'
    rcases clauses c hc' with ⟨i,hi,rfl | rfl⟩
    · apply pairClause_sat
      rw [lit_neg _ _ (valid_nonzero _ _ (ha i hi)),he i hi]
      cases litValue v b[i]! <;> decide
    · apply pairClause_sat
      rw [lit_neg _ _ (valid_nonzero _ _ (hc i hi)),he i hi]
      cases litValue v b[i]! <;> decide
  have h := append_bounded_sat f v v f.vars _ (Nat.le_refl _) hb hs
    (agree_refl _ _) hbound hsat
  exact ⟨⟨v,Nat.le_refl _,agree_refl _ _,h.1,h.2⟩⟩

theorem nonzero_dtype (v : Assignment) (a : Sym) (d : S)
    (hr : represents v a d) (hn : d ≠ fun _ _ => false) : clauseSat v a := by
  have hex : ∃ j p, d j p = true := by
    apply Classical.byContradiction
    intro h
    apply hn
    funext j p
    cases e : d j p
    · rfl
    · exact False.elim (h ⟨j,p,e⟩)
  obtain ⟨j,p,hp⟩ := hex
  have hi := index_valid a hr.1 j (cellIndex p)
  exact ⟨a[j.val*64+(cellIndex p).val]!,by
    rw [getElem!_pos a _ hi]; exact Array.getElem_mem_toList hi,(hr.2 j p).trans hp⟩

theorem nonzeroAdd_witness (f : Cnf) (v : Assignment) (a : Sym) (d : S)
    (hb : bounded f) (hs : satisfied f v) (ha : symBounded f a)
    (hr : represents v a d) (hn : d ≠ fun _ _ => false) :
    Nonempty (UnitWitness f v ((add a).run f).2) := by
  have h := add_preserves f v a hb hs ha (nonzero_dtype v a d hr hn)
  exact ⟨⟨v,Nat.le_refl _,agree_refl _ _,h.1,h.2⟩⟩

theorem xor_nonzero (x y : S) (h : x ≠ y) : sxor x y ≠ fun _ _ => false := by
  intro e
  apply h
  funext j p
  have he := congrFun (congrFun e j) p
  change (x j p ^^ y j p) = false at he
  cases hx : x j p <;> cases hy : y j p <;> simp_all

theorem distinctStates_shape (f : Cnf) (a b : Sym) :
    (distinctStates a b).run f = let z := (exactXor a b).run f; (add z.1).run z.2 := rfl

theorem distinctStates_witness (f : Cnf) (v : Assignment) (a b : Sym) (x y : S)
    (hb : bounded f) (hs : satisfied f v) (ha : symBounded f a) (hc : symBounded f b)
    (ha' : represents v a x) (hc' : represents v b y) (hne : x ≠ y) :
    Nonempty (UnitWitness f v ((distinctStates a b).run f).2) := by
  have h := exactXor_witness f v a b x y hb hs ha hc ha' hc'
  rw [distinctStates_shape]
  dsimp only
  generalize e : (exactXor a b).run f = z at h ⊢
  obtain ⟨q⟩ := nonzeroAdd_witness z.2 h.w z.1 (sxor x y)
    h.bounds h.sat h.symBound h.repr (xor_nonzero x y hne)
  exact ⟨unitJoin f z.2 _ v ⟨h.w,h.monotone,h.agreement,h.bounds,h.sat⟩ q⟩

def constraintValid (f : Cnf) : Constraint → Prop
  | .equal a b n => n ≤ a.size ∧ n ≤ b.size ∧ symBounded f a ∧ symBounded f b
  | .distinct a b => a.size = 1024 ∧ b.size = 1024 ∧ symBounded f a ∧ symBounded f b
  | .nonzero a => a.size = 1024 ∧ symBounded f a

def constraintHolds (v : Assignment) : Constraint → Prop
  | .equal a b n => ∀ i < n, litValue v a[i]! = litValue v b[i]!
  | .distinct a b => decoded v a ≠ decoded v b
  | .nonzero a => decoded v a ≠ fun _ _ => false

theorem array_valid_at (f : Cnf) (a : Sym) (ha : symBounded f a) (i : Nat) (hi : i < a.size) :
    validLit f.vars a[i]! := by
  rw [getElem!_pos a _ hi]
  exact ha _ (Array.getElem_mem_toList hi)

theorem constraintValid_mono (f g : Cnf) (c : Constraint) (hm : f.vars ≤ g.vars)
    (h : constraintValid f c) : constraintValid g c := by
  cases c with
  | equal a b n => exact ⟨h.1,h.2.1,symBounded_mono _ _ _ hm h.2.2.1,symBounded_mono _ _ _ hm h.2.2.2⟩
  | distinct a b => exact ⟨h.1,h.2.1,symBounded_mono _ _ _ hm h.2.2.1,symBounded_mono _ _ _ hm h.2.2.2⟩
  | nonzero a => exact ⟨h.1,symBounded_mono _ _ _ hm h.2⟩

theorem constraintHolds_agree (f : Cnf) (v w : Assignment) (c : Constraint)
    (hv : constraintValid f c) (hh : constraintHolds v c) (he : agreeThrough f.vars v w) :
    constraintHolds w c := by
  cases c with
  | equal a b n =>
    intro i hi
    rw [lit_agreeThrough _ _ _ _ he (array_valid_at f a hv.2.2.1 i (Nat.lt_of_lt_of_le hi hv.1)),
      lit_agreeThrough _ _ _ _ he (array_valid_at f b hv.2.2.2 i (Nat.lt_of_lt_of_le hi hv.2.1))]
    exact hh i hi
  | distinct a b =>
    change decoded w a ≠ decoded w b
    rwa [decoded_agree f v w a hv.1 hv.2.2.1 he,
      decoded_agree f v w b hv.2.1 hv.2.2.2 he]
  | nonzero a =>
    change decoded w a ≠ fun _ _ => false
    rwa [decoded_agree f v w a hv.1 hv.2 he]

theorem constraint_witness (c : Constraint) (f : Cnf) (v : Assignment)
    (hb : bounded f) (hs : satisfied f v) (hv : constraintValid f c)
    (hh : constraintHolds v c) : Nonempty (UnitWitness f v ((constraint c).run f).2) := by
  cases c with
  | equal a b n =>
    exact equalPrefix_witness f v a b n hb hs
      (fun i hi => array_valid_at f a hv.2.2.1 i (Nat.lt_of_lt_of_le hi hv.1))
      (fun i hi => array_valid_at f b hv.2.2.2 i (Nat.lt_of_lt_of_le hi hv.2.1)) hh
  | distinct a b =>
    exact distinctStates_witness f v a b _ _ hb hs hv.2.2.1 hv.2.2.2
      (decoded_rep v a hv.1) (decoded_rep v b hv.2.1) hh
  | nonzero a =>
    exact nonzeroAdd_witness f v a _ hb hs hv.2 (decoded_rep v a hv.1) hh

theorem constraints_witness (cs : List Constraint) (f : Cnf) (v : Assignment)
    (hb : bounded f) (hs : satisfied f v)
    (hv : ∀ c ∈ cs, constraintValid f c) (hh : ∀ c ∈ cs, constraintHolds v c) :
    Nonempty (UnitWitness f v ((constraints cs).run f).2) := by
  induction cs generalizing f v with
  | nil => exact ⟨⟨v,Nat.le_refl _,agree_refl _ _,hb,hs⟩⟩
  | cons c cs ih =>
    obtain ⟨p⟩ := constraint_witness c f v hb hs (hv c (by simp)) (hh c (by simp))
    let g := ((constraint c).run f).2
    obtain ⟨q⟩ := ih g p.w p.bounds p.sat
      (fun t ht => constraintValid_mono f g t p.monotone (hv t (by simp [ht])))
      (fun t ht => constraintHolds_agree f v p.w t (hv t (by simp [ht])) (hh t (by simp [ht])) p.agreement)
    exact ⟨unitJoin f g _ v p q⟩

def blockBits (ds : Nat → S) : Array Bool :=
  (Array.range 6144).map fun i => (stateBits (ds (i/1024)))[i%1024]!

theorem subState_size (a : Sym) (i : Nat) : (subState a i).size = 1024 := by
  simp [subState]

theorem subState_get (a : Sym) (i j : Nat) (hj : j < 1024) :
    (subState a i)[j]! = a[i*1024+j]! := by
  rw [getElem!_pos (subState a i) j (by rw [subState_size]; exact hj)]
  simp [subState]

theorem blockBits_size (ds : Nat → S) : (blockBits ds).size = 6144 := by
  simp [blockBits]

theorem blockBits_get (ds : Nat → S) (i : Nat) (hi : i < 6) (j : Nat) (hj : j < 1024) :
    (blockBits ds)[i*1024+j]! = (stateBits (ds i))[j]! := by
  have hk : i*1024+j < (blockBits ds).size := by rw [blockBits_size]; omega
  rw [getElem!_pos (blockBits ds) _ hk]
  simp only [blockBits,Array.getElem_map,Array.getElem_range]
  have hdiv : (i*1024+j)/1024 = i := by omega
  have hmod : (i*1024+j)%1024 = j := by omega
  rw [hdiv,hmod]

structure BlockWitness (f : Cnf) (v : Assignment) (a : Sym × Cnf) (ds : Nat → S) where
  w : Assignment
  agreement : agreeThrough f.vars v w
  monotone : f.vars ≤ a.2.vars
  bounds : bounded a.2
  sat : satisfied a.2 w
  symBound : ∀ i < 6, symBounded a.2 (subState a.1 i)
  repr : ∀ i < 6, represents w (subState a.1 i) (ds i)

/-- All six actual inputs are allocated in one contiguous free block. -/
theorem block_witness (f : Cnf) (v : Assignment) (ds : Nat → S)
    (hb : bounded f) (hs : satisfied f v) :
    Nonempty (BlockWitness f v ((freshN 6144).run f) ds) := by
  let bits := blockBits ds
  let w := setBlock v f.vars bits
  have h := freshN_witness f v bits hb hs
  dsimp only at h
  have e : bits.size = 6144 := blockBits_size ds
  rw [← e]
  let a := (freshN bits.size).run f
  have hm : f.vars ≤ a.2.vars := by
    change f.vars ≤ ((freshN bits.size).run f).2.vars
    rw [freshN_vars]; omega
  refine ⟨⟨w,h.1,hm,h.2.1,h.2.2.1,?_,?_⟩⟩
  · intro i hi l hl
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hl
    have hj' : j < 1024 := by simpa only [Array.length_toList,subState_size] using hj
    have hidx : i*1024+j < bits.size := by rw [e]; omega
    have hval := (h.2.2.2 ⟨i*1024+j,hidx⟩).1
    have el : (subState a.1 i)[j]! = l := by
      rw [getElem!_pos _ _ (by rw [subState_size]; exact hj')]
      exact he
    rw [subState_get _ _ _ hj'] at el
    rwa [el] at hval
  · intro i hi
    refine ⟨subState_size _ _,?_⟩
    intro j p
    have hj : j.val*64+(cellIndex p).val < 1024 := by omega
    have hidx : i*1024+(j.val*64+(cellIndex p).val) < bits.size := by rw [e]; omega
    rw [subState_get _ _ _ hj]
    have hval := (h.2.2.2 ⟨i*1024+(j.val*64+(cellIndex p).val),hidx⟩).2
    rw [hval,← getElem!_pos bits _ hidx]
    change (blockBits ds)[i*1024+(j.val*64+(cellIndex p).val)]! = _
    rw [blockBits_get ds _ hi _ hj,stateBits_get]

theorem rep_index (v : Assignment) (a : Sym) (d : S) (h : represents v a d)
    (i : Nat) (hi : i < 1024) :
    litValue v a[i]! = d (Fin.ofNat 16 (i/64)) (indexCell (Fin.ofNat 64 (i%64))) := by
  have e := h.2 (Fin.ofNat 16 (i/64)) (indexCell (Fin.ofNat 64 (i%64)))
  rw [cell_index] at e
  have hrow : i/64 < 16 := by omega
  have hc : i%64 < 64 := by omega
  simp only [Fin.val_ofNat,Nat.mod_eq_of_lt hrow,Nat.mod_eq_of_lt hc] at e
  rwa [show i/64*64+i%64 = i by omega] at e

/-- The first 766 physical row-major coordinates are exactly those
required by the sufficient projection multiplicity criterion. -/
def retainedCoords (i : Fin 766) : Fin 16 × Cell 8 :=
  (Fin.ofNat 16 (i.val/64),indexCell (Fin.ofNat 64 (i.val%64)))

theorem projection_eq_values (v : Assignment) (a b : Sym) (x y : S)
    (ha : represents v a x) (hb : represents v b y)
    (h : PH256Projection.project retainedCoords x = PH256Projection.project retainedCoords y) :
    ∀ i < 766, litValue v a[i]! = litValue v b[i]! := by
  intro i hi
  rw [rep_index _ _ _ ha i (by omega),rep_index _ _ _ hb i (by omega)]
  exact congrFun h ⟨i,hi⟩

theorem equal_state_values (v : Assignment) (a b : Sym) (d : S)
    (ha : represents v a d) (hb : represents v b d) :
    ∀ i < 1024, litValue v a[i]! = litValue v b[i]! := by
  intro i hi
  rw [rep_index _ _ _ ha i hi,rep_index _ _ _ hb i hi]

theorem inputConstraints_valid (f : Cnf) (a : Sym)
    (ha : ∀ i < 6, symBounded f (subState a i)) :
    ∀ c ∈ inputConstraints a, constraintValid f c := by
  intro c hc
  change c ∈ _ :: _ at hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨subState_size _ _,ha 0 (by omega)⟩
  · obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hc
    have hi' := List.mem_range.mp hi
    by_cases hz : i = 0
    · simp [hz] at he
    · rw [ite_eq_right hz] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨by rw [subState_size]; decide,by rw [subState_size]; decide,
          ha 1 (by omega),ha (i+1) (by omega)⟩
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
        have hj' := List.mem_range.mp hj
        exact ⟨subState_size _ _,subState_size _ _,ha (j+1) (by omega),ha (i+1) (by omega)⟩

theorem inputConstraints_holds (v : Assignment) (a : Sym) (ds : Nat → S)
    (hr : ∀ i < 6, represents v (subState a i) (ds i))
    (hn : ds 0 ≠ fun _ _ => false)
    (hp : ∀ i < 5, PH256Projection.project retainedCoords (ds (i+1)) =
      PH256Projection.project retainedCoords (ds 1))
    (hne : ∀ j i, j < i → i < 5 → ds (j+1) ≠ ds (i+1)) :
    ∀ c ∈ inputConstraints a, constraintHolds v c := by
  intro c hc
  change c ∈ _ :: _ at hc
  rcases List.mem_cons.mp hc with rfl | hc
  · change decoded v (subState a 0) ≠ fun _ _ => false
    rwa [decoded_eq _ _ _ (hr 0 (by omega))]
  · obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hc
    have hi' := List.mem_range.mp hi
    by_cases hz : i = 0
    · simp [hz] at he
    · rw [ite_eq_right hz] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact projection_eq_values _ _ _ _ _ (hr 1 (by omega)) (hr (i+1) (by omega)) (hp i hi').symm
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
        have hj' := List.mem_range.mp hj
        change decoded v (subState a (j+1)) ≠ decoded v (subState a (i+1))
        rw [decoded_eq _ _ _ (hr (j+1) (by omega)),decoded_eq _ _ _ (hr (i+1) (by omega))]
        exact hne j i hj' hi'

structure EndpointListWitness (f : Cnf) (v : Assignment) (e : List Sym × Cnf) (b : S) where
  w : Assignment
  monotone : f.vars ≤ e.2.vars
  agreement : agreeThrough f.vars v w
  bounds : bounded e.2
  sat : satisfied e.2 w
  symBound : ∀ s ∈ e.1, symBounded e.2 s
  repr : ∀ s ∈ e.1, represents w s b

theorem endpointProgram_nil (d : Sym) (r n : Nat) (f : Cnf) :
    (endpointProgram d r n []).run f = ([],f) := rfl

theorem endpointProgram_cons (d : Sym) (r n : Nat) (f : Cnf) (x : Sym) (xs : List Sym) :
    (endpointProgram d r n (x::xs)).run f =
      let e := (endpoint d x r n).run f
      let rest := (endpointProgram d r n xs).run e.2
      (e.1::rest.1,rest.2) := by rw [endpointProgram]; simp only [StateT.run]

/-- Every member of the input list has the same known actual
differential endpoint; all generated endpoint states represent it. -/
theorem endpointProgram_witness (xs : List Sym) (f : Cnf) (v : Assignment)
    (d : Sym) (delta b : S) (r n : Nat) (hb : bounded f) (hs : satisfied f v)
    (hd : symBounded f d) (hr : represents v d delta)
    (hx : ∀ s ∈ xs, symBounded f s ∧ ∃ x : S, represents v s x ∧ diffAt r n delta x = b) :
    Nonempty (EndpointListWitness f v ((endpointProgram d r n xs).run f) b) := by
  induction xs generalizing f v with
  | nil =>
    rw [endpointProgram_nil]
    exact ⟨⟨v,Nat.le_refl _,agree_refl _ _,hb,hs,by simp,by simp⟩⟩
  | cons x xs ih =>
    obtain ⟨hxb,base,hxr,hxe⟩ := hx x (by simp)
    have he := endpoint_witness f v d x delta base r n hb hs hd hxb hr hxr
    rw [endpointProgram_cons]
    dsimp only
    generalize ee : (endpoint d x r n).run f = e at he ⊢
    obtain ⟨p⟩ := he
    have hrest : ∀ s ∈ xs, symBounded e.2 s ∧ ∃ base : S, represents p.w s base ∧ diffAt r n delta base = b := by
      intro s hs
      obtain ⟨hb',base',hr',he'⟩ := hx s (by simp [hs])
      exact ⟨symBounded_mono _ _ _ p.monotone hb',base',
        represents_agreeThrough _ _ _ _ _ hb' hr' p.agreement,he'⟩
    have hq := ih e.2 p.w p.bounds p.sat (symBounded_mono _ _ _ p.monotone hd)
      (represents_agreeThrough _ _ _ _ _ hd hr p.agreement) hrest
    generalize er : (endpointProgram d r n xs).run e.2 = rest at hq ⊢
    obtain ⟨q⟩ := hq
    refine ⟨⟨q.w,Nat.le_trans p.monotone q.monotone,
      agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement,q.bounds,q.sat,?_,?_⟩⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact symBounded_mono _ _ _ q.monotone p.symBound
      · exact q.symBound s hs
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · have he := represents_agreeThrough _ _ _ _ _ p.symBound p.repr q.agreement
        exact ⟨he.1,fun j p => (he.2 j p).trans (congrFun (congrFun hxe j) p)⟩
      · exact q.repr s hs

theorem outputConstraints_valid (e : List Sym) (f : Cnf) (v : Assignment) (b : S)
    (hb : ∀ s ∈ e, symBounded f s) (hr : ∀ s ∈ e, represents v s b) :
    ∀ c ∈ outputConstraints e, constraintValid f c := by
  cases e with
  | nil => simp [outputConstraints]
  | cons x xs =>
    intro c hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
    exact ⟨by rw [(hr x (by simp)).1]; exact Nat.le_refl _,by rw [(hr y (by simp [hy])).1]; exact Nat.le_refl _,
      hb x (by simp),hb y (by simp [hy])⟩

theorem outputConstraints_holds (e : List Sym) (v : Assignment) (b : S)
    (hr : ∀ s ∈ e, represents v s b) :
    ∀ c ∈ outputConstraints e, constraintHolds v c := by
  cases e with
  | nil => simp [outputConstraints]
  | cons x xs =>
    intro c hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
    exact equal_state_values v x y b (hr x (by simp)) (hr y (by simp [hy]))

theorem queryCore_shape (inputs : List Constraint) (d : Sym) (bases : List Sym) (r n : Nat) (f : Cnf) :
    (queryCore inputs d bases r n).run f =
      let p := (constraints inputs).run f
      let e := (endpointProgram d r n bases).run p.2
      (constraints (outputConstraints e.1)).run e.2 := rfl

theorem queryCore_witness (inputs : List Constraint) (d : Sym) (bases : List Sym)
    (r n : Nat) (delta b : S) (f : Cnf) (v : Assignment)
    (hb : bounded f) (hs : satisfied f v)
    (hv : ∀ c ∈ inputs, constraintValid f c)
    (hh : ∀ c ∈ inputs, constraintHolds v c)
    (hd : symBounded f d) (hr : represents v d delta)
    (hx : ∀ s ∈ bases, symBounded f s ∧ ∃ x : S, represents v s x ∧ diffAt r n delta x = b) :
    Nonempty (UnitWitness f v ((queryCore inputs d bases r n).run f).2) := by
  have hc := constraints_witness inputs f v hb hs hv hh
  rw [queryCore_shape]
  dsimp only
  generalize ec : (constraints inputs).run f = g at hc ⊢
  obtain ⟨p⟩ := hc
  have hx' : ∀ s ∈ bases, symBounded g.2 s ∧ ∃ x : S, represents p.w s x ∧ diffAt r n delta x = b := by
    intro s hs
    obtain ⟨hb',x,hr',he'⟩ := hx s hs
    exact ⟨symBounded_mono _ _ _ p.monotone hb',x,represents_agreeThrough _ _ _ _ _ hb' hr' p.agreement,he'⟩
  have ht := endpointProgram_witness bases g.2 p.w d delta b r n p.bounds p.sat
    (symBounded_mono _ _ _ p.monotone hd)
    (represents_agreeThrough _ _ _ _ _ hd hr p.agreement) hx'
  generalize ee : (endpointProgram d r n bases).run g.2 = out at ht ⊢
  obtain ⟨q⟩ := ht
  obtain ⟨t⟩ := constraints_witness (outputConstraints out.1) out.2 q.w q.bounds q.sat
    (outputConstraints_valid _ _ _ _ q.symBound q.repr)
    (outputConstraints_holds _ _ _ q.repr)
  exact ⟨unitJoin f g.2 _ v p (unitJoin g.2 out.2 _ p.w
    ⟨q.w,q.monotone,q.agreement,q.bounds,q.sat⟩ t)⟩

/-- All concrete semantic relations between the six inputs compose
through the emitted clauses and all five exact derivative circuits. -/
theorem queryBody_witness (f : Cnf) (v : Assignment) (a : Sym) (ds : Nat → S)
    (r n : Nat) (hb : bounded f) (hs : satisfied f v)
    (ha : ∀ i < 6, symBounded f (subState a i))
    (hr : ∀ i < 6, represents v (subState a i) (ds i))
    (hn : ds 0 ≠ fun _ _ => false)
    (hp : ∀ i < 5, PH256Projection.project retainedCoords (ds (i+1)) =
      PH256Projection.project retainedCoords (ds 1))
    (hne : ∀ j i, j < i → i < 5 → ds (j+1) ≠ ds (i+1))
    (he : ∀ i < 5, diffAt r n (ds 0) (ds (i+1)) = diffAt r n (ds 0) (ds 1)) :
    Nonempty (UnitWitness f v ((queryBody a r n).run f).2) := by
  unfold queryBody
  apply queryCore_witness (inputConstraints a) (subState a 0) (baseStates a) r n (ds 0)
    (diffAt r n (ds 0) (ds 1)) f v hb hs (inputConstraints_valid f a ha)
    (inputConstraints_holds v a ds hr hn hp hne) (ha 0 (by omega)) (hr 0 (by omega))
  intro s hs
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  have hi' := List.mem_range.mp hi
  exact ⟨ha (i+1) (by omega),ds (i+1),hr (i+1) (by omega),he i hi'⟩

theorem allocateQuery_shape (n : Nat) (body : Sym → Build Unit) (f : Cnf) :
    (allocateQuery n body).run f = let a := (freshN n).run f; (body a.1).run a.2 := rfl

def concreteInputs (delta : S) (xs : Fin 5 → S) (i : Nat) : S :=
  if i = 0 then delta else xs (Fin.ofNat 5 (i-1))

theorem concreteInputs_zero (delta : S) (xs : Fin 5 → S) :
    concreteInputs delta xs 0 = delta := rfl

theorem concreteInputs_succ (delta : S) (xs : Fin 5 → S) (i : Nat) (hi : i < 5) :
    concreteInputs delta xs (i+1) = xs ⟨i,hi⟩ := by
  unfold concreteInputs
  simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
  congr 1
  apply Fin.eq_of_val_eq
  simp [Fin.val_ofNat,Nat.mod_eq_of_lt hi]

theorem body_sat_of_block (f : Cnf) (v : Assignment) (a : Sym × Cnf) (r n : Nat) (delta : S) (xs : Fin 5 → S)
    (p : BlockWitness f v a (concreteInputs delta xs))
    (hn : delta ≠ fun _ _ => false)
    (hne : ∀ i j, xs i = xs j → i = j)
    (hp : ∀ i, PH256Projection.project retainedCoords (xs i) =
      PH256Projection.project retainedCoords (xs 0))
    (he : ∀ i, diffAt r n delta (xs i) = diffAt r n delta (xs 0)) :
    ∃ v, Std.Sat.CNF.Sat v (toCNF ((queryBody a.1 r n).run a.2).2) := by
  let ds := concreteInputs delta xs
  have hn' : ds 0 ≠ fun _ _ => false := by exact hn
  have hp' : ∀ i < 5, PH256Projection.project retainedCoords (ds (i+1)) =
      PH256Projection.project retainedCoords (ds 1) := by
    intro i hi
    change PH256Projection.project retainedCoords (concreteInputs delta xs (i+1)) =
      PH256Projection.project retainedCoords (concreteInputs delta xs (0+1))
    rw [concreteInputs_succ _ _ _ hi,concreteInputs_succ _ _ 0 (by decide)]
    exact hp ⟨i,hi⟩
  have hne' : ∀ j i, j < i → i < 5 → ds (j+1) ≠ ds (i+1) := by
    intro j i hj hi e
    have hj' : j < 5 := by omega
    change concreteInputs delta xs (j+1) = concreteInputs delta xs (i+1) at e
    rw [concreteInputs_succ _ _ _ hj',concreteInputs_succ _ _ _ hi] at e
    have e' := congrArg Fin.val (hne ⟨j,hj'⟩ ⟨i,hi⟩ e)
    change j = i at e'
    omega
  have he' : ∀ i < 5, diffAt r n (ds 0) (ds (i+1)) = diffAt r n (ds 0) (ds 1) := by
    intro i hi
    change diffAt r n delta (concreteInputs delta xs (i+1)) =
      diffAt r n delta (concreteInputs delta xs (0+1))
    rw [concreteInputs_succ _ _ _ hi,concreteInputs_succ _ _ 0 (by decide)]
    exact he ⟨i,hi⟩
  obtain ⟨q⟩ := queryBody_witness a.2 p.w a.1 ds r n p.bounds p.sat p.symBound p.repr hn' hp' hne' he'
  exact ⟨satAssignment q.w,witness_toCNF _ _ q.bounds q.sat⟩

theorem allocate_sat (n : Nat) (body : Sym → Build Unit) (f : Cnf)
    (h : ∃ v, Std.Sat.CNF.Sat v (toCNF ((body ((freshN n).run f).1).run ((freshN n).run f).2).2)) :
    ∃ v, Std.Sat.CNF.Sat v (toCNF ((allocateQuery n body).run f).2) := by
  rw [allocateQuery_shape]
  exact h

theorem five_formula_sat (r n : Nat) (delta : S) (xs : Fin 5 → S)
    (hn : delta ≠ fun _ _ => false)
    (hne : ∀ i j, xs i = xs j → i = j)
    (hp : ∀ i, PH256Projection.project retainedCoords (xs i) =
      PH256Projection.project retainedCoords (xs 0))
    (he : ∀ i, diffAt r n delta (xs i) = diffAt r n delta (xs 0)) :
    ∃ v, Std.Sat.CNF.Sat v (formula r n false) := by
  let f : Cnf := {}
  let v : Assignment := fun _ => false
  have hb : bounded f := by simp [bounded,f]
  have hs : satisfied f v := by simp [satisfied,f]
  have h := block_witness f v (concreteInputs delta xs) hb hs
  obtain ⟨p⟩ := h
  have hbody := body_sat_of_block f v _ r n delta xs p hn hne hp he
  have hsat := allocate_sat 6144 (fun a => queryBody a r n) f hbody
  simp only [PH256ProjectionEncoder.formula,PH256ProjectionEncoder.build,query,Bool.false_eq_true,↓reduceIte,queryUnpinned]
  exact hsat

/-- A checked UNSAT certificate for the *unpinned* query proves a
2^-256 upper bound on every nonzero realized endpoint differential.
The premise is not established at full rounds. This theorem does not
establish collision, preimage or second-preimage sponge security. -/
theorem endpoint_target256_certificate (r n : Nat) (cert : String)
    (hc : Std.Tactic.BVDecide.Reflect.verifyCert (formula r n false) cert = true)
    (delta b : S) (hn : delta ≠ fun _ _ => false) :
    PH256Fibers.endpointCount r n delta b ≤ 2^768 := by
  apply PH256Projection.endpoint_target256_if_no_five r n delta b retainedCoords
  intro h
  obtain ⟨xs,hne,he,hp⟩ := h
  obtain ⟨v,hv⟩ := five_formula_sat r n delta xs hn hne hp he
  have hu := Std.Tactic.BVDecide.Reflect.verifyCert_correct _ _ hc v
  change Std.Sat.CNF.eval v (formula r n false) = true at hv
  rw [hu] at hv
  exact Bool.noConfusion hv

end PheroHash.Security.PH256ProjectionWitness
