import PheroHash.Encoder

/-!
# Constructive witnesses for the actual CNF building blocks

Assignments are indexed by positive DIMACS variable numbers, including
an unused index zero. A satisfying extension never changes an allocated
variable. This is a generic bridge for both PH-32 and PH-256 encoders.
-/
namespace PheroHash.Security.CnfWitness
open PheroHash.Encoder

abbrev Assignment := Nat → Bool

def validLit (n : Nat) (l : Lit) : Prop :=
  0 < l.natAbs ∧ l.natAbs ≤ n

def litValue (v : Assignment) (l : Lit) : Bool :=
  v l.natAbs == decide (0 < l)

def clauseSat (v : Assignment) (c : Clause) : Prop :=
  ∃ l ∈ c.toList, litValue v l = true

def bounded (f : Cnf) : Prop :=
  ∀ c ∈ f.clauses.toList, ∀ l ∈ c.toList, validLit f.vars l

def satisfied (f : Cnf) (v : Assignment) : Prop :=
  ∀ c ∈ f.clauses.toList, clauseSat v c

def agreeThrough (n : Nat) (v w : Assignment) : Prop :=
  ∀ i, i ≤ n → w i = v i

def setFresh (v : Assignment) (n : Nat) (b : Bool) : Assignment :=
  fun i => if i = n+1 then b else v i

theorem fresh_agreeThrough (v : Assignment) (n : Nat) (b : Bool) :
    agreeThrough n v (setFresh v n b) := by
  intro i hi
  simp [setFresh, show i ≠ n+1 by omega]

theorem valid_neg (n : Nat) (l : Lit) :
    validLit n (-l) ↔ validLit n l := by simp [validLit]

theorem lit_neg (v : Assignment) (l : Lit) (h : l ≠ 0) :
    litValue v (-l) = !litValue v l := by
  unfold litValue
  rw [Int.natAbs_neg]
  rcases Int.lt_trichotomy l 0 with hn | he | hp
  · have hnp : ¬ (0 : Int) < l := Int.not_lt.mpr (Int.le_of_lt hn)
    simp [hn, hnp]
  · exact False.elim (h he)
  · have hnp : ¬ l < (0 : Int) := Int.not_lt.mpr (Int.le_of_lt hp)
    simp [hp, hnp]

theorem valid_nonzero (n : Nat) (l : Lit) (h : validLit n l) : l ≠ 0 := by
  intro e
  subst l
  exact Nat.lt_irrefl 0 h.1

theorem lit_agreeThrough (n : Nat) (v w : Assignment) (l : Lit)
    (he : agreeThrough n v w) (hl : validLit n l) :
    litValue w l = litValue v l := by
  unfold litValue
  rw [he _ hl.2]

theorem valid_mono (n m : Nat) (h : n ≤ m) (l : Lit) :
    validLit n l → validLit m l := fun hl => ⟨hl.1,Nat.le_trans hl.2 h⟩

theorem satisfied_agreeThrough (f : Cnf) (v w : Assignment)
    (hb : bounded f) (hs : satisfied f v) (he : agreeThrough f.vars v w) :
    satisfied f w := by
  intro c hc
  obtain ⟨l,hl,ht⟩ := hs c hc
  exact ⟨l,hl,(lit_agreeThrough _ _ _ _ he (hb c hc l hl)).trans ht⟩

theorem fresh_shape (f : Cnf) :
    fresh.run f = (Int.ofNat (f.vars+1), { f with vars := f.vars+1 }) := rfl

theorem add_shape (f : Cnf) (c : Clause) :
    (add c).run f = ((), { f with clauses := f.clauses.push c }) := rfl

theorem fresh_literal (n : Nat) :
    validLit (n+1) (Int.ofNat (n+1)) := by
  change 0 < n+1 ∧ n+1 ≤ n+1
  omega

theorem value_fresh (v : Assignment) (n : Nat) (b : Bool) :
    litValue (setFresh v n b) (Int.ofNat (n+1)) = b := by
  change (setFresh v n b (n+1) == decide ((0 : Int) < Int.ofNat (n+1))) = b
  have hp : (0 : Int) < Int.ofNat (n+1) := Int.natCast_pos.mpr (by omega)
  simp [setFresh]

theorem fresh_preserves (f : Cnf) (v : Assignment) (b : Bool)
    (hb : bounded f) (hs : satisfied f v) :
    let (l,f') := fresh.run f
    agreeThrough f.vars v (setFresh v f.vars b) ∧
    bounded f' ∧ satisfied f' (setFresh v f.vars b) ∧
    validLit f'.vars l ∧ litValue (setFresh v f.vars b) l = b := by
  rw [fresh_shape]
  dsimp only
  refine ⟨fresh_agreeThrough _ _ _, ?_, satisfied_agreeThrough f v _ hb hs (fresh_agreeThrough _ _ _),
    fresh_literal _, value_fresh _ _ _⟩
  intro c hc l hl
  exact valid_mono f.vars (f.vars+1) (Nat.le_succ _) l (hb c hc l hl)

theorem add_preserves (f : Cnf) (v : Assignment) (c : Clause)
    (hb : bounded f) (hs : satisfied f v)
    (hc : ∀ l ∈ c.toList, validLit f.vars l) (hsc : clauseSat v c) :
    bounded ((add c).run f).2 ∧ satisfied ((add c).run f).2 v := by
  rw [add_shape]
  constructor
  · intro d hd l hl
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact hb d hd l hl
    · exact hc l hl
  · intro d hd
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact hs d hd
    · exact hsc

theorem agree_refl (n : Nat) (v : Assignment) : agreeThrough n v v :=
  fun _ _ => rfl

theorem agree_trans (n m : Nat) (v w u : Assignment)
    (hm : n ≤ m) (hv : agreeThrough n v w) (hw : agreeThrough m w u) :
    agreeThrough n v u := fun i hi => (hw i (Nat.le_trans hi hm)).trans (hv i hi)

theorem append_bounded_sat (f : Cnf) (v w : Assignment) (n : Nat)
    (cs : Array Clause) (hn : f.vars ≤ n)
    (hb : bounded f) (hs : satisfied f v) (he : agreeThrough f.vars v w)
    (hc : ∀ c ∈ cs.toList, ∀ l ∈ c.toList, validLit n l)
    (hsc : ∀ c ∈ cs.toList, clauseSat w c) :
    bounded {vars := n, clauses := f.clauses ++ cs} ∧
    satisfied {vars := n, clauses := f.clauses ++ cs} w := by
  constructor
  · intro c h l hl
    simp only [Array.toList_append, List.mem_append] at h
    rcases h with h | h
    · exact valid_mono _ _ hn _ (hb c h l hl)
    · exact hc c h l hl
  · intro c h
    simp only [Array.toList_append, List.mem_append] at h
    rcases h with h | h
    · exact satisfied_agreeThrough _ _ _ hb hs he c h
    · exact hsc c h

theorem clauseSat_list (v : Assignment) (c : Clause) :
    clauseSat v c ↔ (c.toList.map (litValue v)).any id = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l,hl,hv⟩
    exact ⟨true,List.mem_map.mpr ⟨l,hl,hv⟩,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact List.mem_map.mp hb

theorem fresh_valid_old (f : Cnf) (l : Lit) (h : validLit f.vars l) :
    validLit (f.vars+1) l := valid_mono _ _ (Nat.le_succ _) _ h

theorem or_shape (f : Cnf) (xs : Array Lit) :
    (orLit xs).run f =
      let y := Int.ofNat (f.vars+1)
      (y, {vars := f.vars+1, clauses := f.clauses ++
        ((xs.map (fun x => #[-x,y])).push (#[-y]++xs))}) := by
  change (Int.ofNat (f.vars+1), ({vars := f.vars+1, clauses := (f.clauses ++ xs.map (fun x => #[-x,Int.ofNat (f.vars+1)])).push (#[-Int.ofNat (f.vars+1)]++xs)} : Cnf)) = _
  rw [Array.push_append]

/-- A new literal can be evaluated under a satisfying extension; all
allocated variables remain unchanged and all clauses stay bounded. -/
structure GateWitness (f : Cnf) (v : Assignment) (result : Lit × Cnf) (b : Bool) where
  w : Assignment
  monotone : f.vars ≤ result.2.vars
  agreement : agreeThrough f.vars v w
  bounds : bounded result.2
  sat : satisfied result.2 w
  result_valid : validLit result.2.vars result.1
  value : litValue w result.1 = b

theorem litValues_agree (f : Cnf) (v w : Assignment) (xs : List Lit)
    (hx : ∀ x ∈ xs, validLit f.vars x) (he : agreeThrough f.vars v w) :
    xs.map (litValue w) = xs.map (litValue v) := by
  apply List.map_congr_left
  intro x hx'
  exact lit_agreeThrough _ _ _ _ he (hx x hx')

/-- Construct an extension of any satisfying partial assignment through
the actual OR builder, for an arbitrary finite array (including empty). -/
def or_witness (f : Cnf) (v : Assignment) (xs : Array Lit)
    (hb : bounded f) (hs : satisfied f v)
    (hx : ∀ x ∈ xs.toList, validLit f.vars x) :
    GateWitness f v ((orLit xs).run f) ((xs.toList.map (litValue v)).any id) := by
  rw [or_shape]
  let y := Int.ofNat (f.vars+1)
  let b := (xs.toList.map (litValue v)).any id
  let w := setFresh v f.vars b
  let cs := (xs.map (fun x => #[-x,y])).push (#[-y] ++ xs)
  have he : agreeThrough f.vars v w := fresh_agreeThrough _ _ _
  have hy : validLit (f.vars+1) y := fresh_literal _
  have hv : litValue w y = b := value_fresh _ _ _
  have old (x : Lit) (h : x ∈ xs.toList) : litValue w x = litValue v x :=
    lit_agreeThrough _ _ _ _ he (hx x h)
  have hny : litValue w (-y) = !b := by
    rw [lit_neg _ _ (valid_nonzero _ _ hy), hv]
  have hbounds : ∀ c ∈ cs.toList, ∀ l ∈ c.toList, validLit (f.vars+1) l := by
    intro c hc l hl
    simp only [cs, Array.toList_push, Array.toList_map, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hc
      change l ∈ [-x,y] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact (valid_neg _ _).mpr (fresh_valid_old _ _ (hx _ hx'))
      · exact hy
    · simp only [Array.toList_append, List.mem_append] at hl
      change l ∈ [-y] ∨ l ∈ xs.toList at hl
      rcases hl with hl | hl
      · rw [List.mem_singleton] at hl
        rw [hl]
        exact (valid_neg _ _).mpr hy
      · exact fresh_valid_old _ _ (hx _ hl)
  have hsat : ∀ c ∈ cs.toList, clauseSat w c := by
    intro c hc
    simp only [cs, Array.toList_push, Array.toList_map, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hc
      cases h : litValue v x
      · refine ⟨-x,by simp,?_⟩
        rw [lit_neg _ _ (valid_nonzero _ _ (hx _ hx')), old x hx', h]
        rfl
      · have htrue : b = true := List.any_eq_true.mpr
          ⟨true, List.mem_map.mpr ⟨x,hx',h⟩,rfl⟩
        exact ⟨y,by simp,hv.trans htrue⟩
    · cases h : b
      · exact ⟨-y,by simp,hny.trans (by rw [h]; rfl)⟩
      · obtain ⟨z,hz,hzt⟩ := List.any_eq_true.mp h
        obtain ⟨x,hx',heq⟩ := List.mem_map.mp hz
        exact ⟨x,by simp [hx'], (old x hx').trans (heq.trans hzt)⟩
  have h := append_bounded_sat f v w (f.vars+1) cs (Nat.le_succ _) hb hs he hbounds hsat
  exact ⟨w,Nat.le_succ _,he,h.1,h.2,hy,hv⟩

theorem maybe_shape (f : Cnf) (xs : Array Lit) :
    (maybe xs).run f =
      let z := Int.ofNat (f.vars+1)
      (z, {vars := f.vars+1, clauses := f.clauses ++ #[#[-z]++xs]}) := by
  rfl

/-- Construct a witness for any permitted value of the relaxed gate. -/
def maybe_witness (f : Cnf) (v : Assignment) (xs : Array Lit) (b : Bool)
    (hb : bounded f) (hs : satisfied f v)
    (hx : ∀ x ∈ xs.toList, validLit f.vars x)
    (hp : b = true → (xs.toList.map (litValue v)).any id = true) :
    GateWitness f v ((maybe xs).run f) b := by
  rw [maybe_shape]
  let z := Int.ofNat (f.vars+1)
  let w := setFresh v f.vars b
  have he : agreeThrough f.vars v w := fresh_agreeThrough _ _ _
  have hz : validLit (f.vars+1) z := fresh_literal _
  have hv : litValue w z = b := value_fresh _ _ _
  have hbounds : ∀ c ∈ (#[#[-z] ++ xs] : Array Clause).toList,
      ∀ l ∈ c.toList, validLit (f.vars+1) l := by
    intro c hc l hl
    change c ∈ [#[-z] ++ xs] at hc
    rw [List.mem_singleton] at hc
    rw [hc, Array.toList_append] at hl
    change l ∈ [-z] ++ xs.toList at hl
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact (valid_neg _ _).mpr hz
    · exact fresh_valid_old _ _ (hx _ hl)
  have hsat : ∀ c ∈ (#[#[-z] ++ xs] : Array Clause).toList, clauseSat w c := by
    intro c hc
    change c ∈ [#[-z] ++ xs] at hc
    rw [List.mem_singleton] at hc
    rw [hc]
    cases h : b
    · refine ⟨-z,by simp,?_⟩
      rw [lit_neg _ _ (valid_nonzero _ _ hz), hv, h]
      rfl
    · obtain ⟨a,ha,ht⟩ := List.any_eq_true.mp (hp h)
      obtain ⟨x,hx',heq⟩ := List.mem_map.mp ha
      exact ⟨x,by simp [hx'],(lit_agreeThrough _ _ _ _ he (hx _ hx')).trans
        (heq.trans ht)⟩
  have h := append_bounded_sat f v w (f.vars+1) _ (Nat.le_succ _) hb hs he hbounds hsat
  exact ⟨w,Nat.le_succ _,he,h.1,h.2,hz,hv⟩

theorem xorPair_shape (f : Cnf) (a b : Lit) :
    (xorPair a b).run f =
      let t := Int.ofNat (f.vars+1)
      (t, {vars := f.vars+1, clauses := f.clauses ++ #[#[-t,a,b],#[-t,-a,-b],#[t,-a,b],#[t,a,-b]]}) := rfl

/-- Each XOR pair allocates exactly one satisfying variable fixed to
the XOR of the signed input literals. -/
def xorPair_witness (f : Cnf) (v : Assignment) (a b : Lit)
    (hb : bounded f) (hs : satisfied f v)
    (ha : validLit f.vars a) (hb' : validLit f.vars b) :
    GateWitness f v ((xorPair a b).run f) (litValue v a ^^ litValue v b) := by
  rw [xorPair_shape]
  let t := Int.ofNat (f.vars+1)
  let va := litValue v a
  let vb := litValue v b
  let w := setFresh v f.vars (va ^^ vb)
  have he : agreeThrough f.vars v w := fresh_agreeThrough _ _ _
  have ht : validLit (f.vars+1) t := fresh_literal _
  have hvt : litValue w t = (va ^^ vb) := value_fresh _ _ _
  have hva : litValue w a = va := lit_agreeThrough _ _ _ _ he ha
  have hvb : litValue w b = vb := lit_agreeThrough _ _ _ _ he hb'
  have hnta : litValue w (-a) = !va := by
    rw [lit_neg _ _ (valid_nonzero _ _ ha), hva]
  have hntb : litValue w (-b) = !vb := by
    rw [lit_neg _ _ (valid_nonzero _ _ hb'), hvb]
  have hnt : litValue w (-t) = !(va ^^ vb) := by
    rw [lit_neg _ _ (valid_nonzero _ _ ht), hvt]
  let cs : Array Clause := #[#[-t,a,b],#[-t,-a,-b],#[t,-a,b],#[t,a,-b]]
  have ha' := fresh_valid_old _ _ ha
  have hb'' := fresh_valid_old _ _ hb'
  have hn := (valid_neg _ _).mpr ht
  have hna := (valid_neg _ _).mpr ha'
  have hnb := (valid_neg _ _).mpr hb''
  have hbounds : ∀ c ∈ cs.toList, ∀ l ∈ c.toList, validLit (f.vars+1) l := by
    intro c hc l hl
    change c ∈ [#[-t,a,b],#[-t,-a,-b],#[t,-a,b],#[t,a,-b]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
      rcases hl with rfl | rfl | rfl <;> assumption
  have hsat : ∀ c ∈ cs.toList, clauseSat w c := by
    intro c hc
    change c ∈ [#[-t,a,b],#[-t,-a,-b],#[t,-a,b],#[t,a,-b]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> rw [clauseSat_list] <;>
      simp only [List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,
        hvt,hva,hvb,hnta,hntb,hnt] <;> cases va <;> cases vb <;> decide
  have hh := append_bounded_sat f v w (f.vars+1) cs (Nat.le_succ _) hb hs he hbounds hsat
  exact ⟨w,Nat.le_succ _,he,hh.1,hh.2,ht,hvt⟩

def xorValue (v : Assignment) (acc : Bool) (xs : List Lit) : Bool :=
  xs.foldl (fun a l => a ^^ litValue v l) acc

/-- The constructor preserves all previously allocated bits, not only
the operands, through an arbitrary chain of XOR gadgets. -/
noncomputable def xorChain_witness (f : Cnf) (v : Assignment) (acc : Lit) (xs : List Lit)
    (hb : bounded f) (hs : satisfied f v)
    (ha : validLit f.vars acc) (hx : ∀ x ∈ xs, validLit f.vars x) :
    GateWitness f v ((xorChain acc xs).run f) (xorValue v (litValue v acc) xs) := by
  induction xs generalizing f v acc with
  | nil =>
    exact ⟨v,Nat.le_refl _,agree_refl _ _,hb,hs,ha,rfl⟩
  | cons x xs ih =>
    let p := xorPair_witness f v acc x hb hs ha (hx x (by simp))
    let r := (xorPair acc x).run f
    let q := ih r.2 p.w r.1 p.bounds p.sat p.result_valid
      (fun z hz => valid_mono _ _ p.monotone _ (hx z (by simp [hz])))
    have he : xorValue p.w (litValue p.w r.1) xs =
        xorValue v (litValue v acc ^^ litValue v x) xs := by
      rw [p.value]
      unfold xorValue
      have fold_eq (l : List Lit) (b : Bool) (h : ∀ a ∈ l, validLit f.vars a) :
          l.foldl (fun a l => a ^^ litValue p.w l) b =
          l.foldl (fun a l => a ^^ litValue v l) b := by
        induction l generalizing b with
        | nil => rfl
        | cons a l hrec =>
          simp only [List.foldl_cons]
          rw [lit_agreeThrough _ _ _ _ p.agreement (h a (by simp))]
          exact hrec _ (fun z hz => h z (by simp [hz]))
      exact fold_eq _ _ (fun z hz => hx z (by simp [hz]))
    have hresult : ((xorChain acc (x::xs)).run f) =
        ((xorChain r.1 xs).run r.2) := rfl
    rw [hresult]
    refine ⟨q.w,Nat.le_trans p.monotone q.monotone,
      agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement,
      q.bounds,q.sat,q.result_valid,?_⟩
    rw [q.value,he]
    rfl

/-- The public nonempty-array XOR entry point allocates a satisfying
witness and agrees with the finite XOR fold used in its definition. -/
noncomputable def xorLit_witness (f : Cnf) (v : Assignment) (xs : Array Lit)
    (hb : bounded f) (hs : satisfied f v) (hn : 0 < xs.size)
    (hx : ∀ x ∈ xs.toList, validLit f.vars x) :
    GateWitness f v ((xorLit xs).run f)
      (xorValue v (litValue v xs[0]!) (xs.extract 1 xs.size).toList) := by
  apply xorChain_witness f v _ _ hb hs
  · rw [getElem!_pos xs 0 hn]
    exact hx _ (Array.getElem_mem_toList hn)
  · intro x h
    rw [Array.toList_extract,List.extract_eq_take_drop] at h
    exact hx _ (List.drop_subset _ _ (List.take_subset _ _ h))

/-- Bridge from positive DIMACS variable numbers to the zero-based
literal semantics used by the actual sound LRAT checker. -/
def satAssignment (v : Assignment) : Nat → Bool := fun i => v (i+1)

def satClause (c : Clause) : Std.Sat.CNF.Clause Nat :=
  Std.Sat.CNF.Clause.ofLiterals (c.toList.map fun l => (l.natAbs-1, decide (0 < l)))

theorem clause_toSat (v : Assignment) (n : Nat) (c : Clause)
    (hb : ∀ l ∈ c.toList, validLit n l) (hs : clauseSat v c) :
    (satClause c).eval (satAssignment v) = true := by
  obtain ⟨l,hl,hv⟩ := hs
  unfold satClause Std.Sat.CNF.Clause.eval
  rw [Std.Sat.CNF.Clause.literals_ofLiterals]
  apply List.any_eq_true.mpr
  refine ⟨(l.natAbs-1,decide (0 < l)), List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
  change (v (l.natAbs-1+1) == decide (0 < l)) = true
  have hp := (hb l hl).1
  rw [show l.natAbs-1+1 = l.natAbs by omega]
  exact hv

theorem fold_toSat (v : Assignment) (n : Nat) (cs : List Clause)
    (base : Std.Sat.CNF Nat) (hbase : base.eval (satAssignment v) = true)
    (hb : ∀ c ∈ cs, ∀ l ∈ c.toList, validLit n l)
    (hs : ∀ c ∈ cs, clauseSat v c) :
    (cs.foldl (fun cnf c => cnf.add (satClause c)) base).eval (satAssignment v) = true := by
  induction cs generalizing base with
  | nil => exact hbase
  | cons c cs ih =>
    rw [List.foldl_cons]
    apply ih
    · rw [Std.Sat.CNF.eval_add, clause_toSat v n c (hb c (by simp)) (hs c (by simp)),hbase]
      rfl
    · exact fun d hd => hb d (by simp [hd])
    · exact fun d hd => hs d (by simp [hd])

/-- A witness of the constructed clauses is a genuine satisfying
assignment of Encoder.toCNF, not just a separate Boolean model. -/
theorem witness_toCNF (f : Cnf) (v : Assignment) (hb : bounded f) (hs : satisfied f v) :
    (toCNF f).Sat (satAssignment v) := by
  unfold Std.Sat.CNF.Sat toCNF
  rw [← Array.foldl_toList]
  exact fold_toSat v f.vars f.clauses.toList _ (Std.Sat.CNF.eval_empty _) hb hs

theorem gate_not_unsat (f : Cnf) (v : Assignment) (res : Lit × Cnf) (b : Bool)
    (h : GateWitness f v res b) : ¬ (toCNF res.2).Unsat := by
  intro hu
  exact Bool.noConfusion ((witness_toCNF _ _ h.bounds h.sat).symm.trans
    (hu (satAssignment h.w)))

/-- Allocate a block of free variables and extend the assignment by
exactly the requested bits. No previous clause is changed. -/
def setBlock (v : Assignment) (n : Nat) (bits : Array Bool) : Assignment :=
  fun i => if n < i ∧ i ≤ n+bits.size then bits[i-n-1]! else v i

theorem block_agree (v : Assignment) (n : Nat) (bits : Array Bool) :
    agreeThrough n v (setBlock v n bits) := by
  intro i hi
  simp [setBlock, show ¬ n < i by omega]

theorem block_value (v : Assignment) (n : Nat) (bits : Array Bool) (i : Fin bits.size) :
    setBlock v n bits (n+i.val+1) = bits[i.val] := by
  have p : n < n+i.val+1 ∧ n+i.val+1 ≤ n+bits.size := by omega
  have e : n+i.val+1-n-1 = i.val := by omega
  simp [setBlock,p,e]

theorem freshN_shape (f : Cnf) (n : Nat) :
    (freshN n).run f = ((Array.range n).map (fun i => Int.ofNat (f.vars+i+1)),
      { f with vars := f.vars+n }) := rfl

theorem freshN_size (f : Cnf) (n : Nat) : ((freshN n).run f).1.size = n := by
  rw [freshN_shape]
  simp

theorem freshN_vars (f : Cnf) (n : Nat) : ((freshN n).run f).2.vars = f.vars+n := by
  rw [freshN_shape]

theorem freshN_index (f : Cnf) (n : Nat) (i : Fin n) :
    ((freshN n).run f).1[i.val]! = Int.ofNat (f.vars+i.val+1) := by
  rw [freshN_shape]
  have hi : i.val < ((Array.range n).map (fun i => Int.ofNat (f.vars+i+1))).size := by simp
  rw [getElem!_pos _ i.val hi]
  simp

theorem freshN_witness (f : Cnf) (v : Assignment) (bits : Array Bool)
    (hb : bounded f) (hs : satisfied f v) :
    let result := (freshN bits.size).run f
    let w := setBlock v f.vars bits
    agreeThrough f.vars v w ∧ bounded result.2 ∧ satisfied result.2 w ∧
      ∀ i : Fin bits.size, validLit result.2.vars result.1[i.val]! ∧
        litValue w result.1[i.val]! = bits[i.val] := by
  dsimp only
  refine ⟨block_agree _ _ _, ?_, ?_, ?_⟩
  · rw [freshN_shape]
    intro c hc l hl
    exact valid_mono f.vars (f.vars+bits.size) (by omega) _ (hb c hc l hl)
  · rw [freshN_shape]
    exact satisfied_agreeThrough f v _ hb hs (block_agree _ _ _)
  · intro i
    rw [freshN_index, freshN_vars]
    constructor
    · change 0 < f.vars+i.val+1 ∧ f.vars+i.val+1 ≤ f.vars+bits.size
      omega
    · change (setBlock v f.vars bits (f.vars+i.val+1) ==
        decide ((0 : Int) < Int.ofNat (f.vars+i.val+1))) = bits[i.val]
      rw [block_value]
      have hp : (0 : Int) < Int.ofNat (f.vars+i.val+1) := Int.natCast_pos.mpr (by omega)
      rw [show decide ((0 : Int) < Int.ofNat (f.vars+i.val+1)) = true from decide_eq_true hp]
      simp

def orValue (v : Assignment) (xs : Array Lit) : Bool :=
  (xs.toList.map (litValue v)).any id

structure ManyWitness (f : Cnf) (v : Assignment) (res : List Lit × Cnf) (values : List Bool) where
  w : Assignment
  monotone : f.vars ≤ res.2.vars
  agreement : agreeThrough f.vars v w
  bounds : bounded res.2
  sat : satisfied res.2 w
  results_valid : ∀ y ∈ res.1, validLit res.2.vars y
  values_agree : res.1.map (litValue w) = values

noncomputable def orMany_witness (f : Cnf) (v : Assignment) (xs : List (Array Lit))
    (hb : bounded f) (hs : satisfied f v)
    (hx : ∀ a ∈ xs, ∀ l ∈ a.toList, validLit f.vars l) :
    ManyWitness f v ((orMany xs).run f) (xs.map (orValue v)) := by
  induction xs generalizing f v with
  | nil =>
    exact ⟨v,Nat.le_refl _,agree_refl _ _,hb,hs,by intro y hy; exact False.elim (List.not_mem_nil hy),rfl⟩
  | cons a rest ih =>
    let p := or_witness f v a hb hs (hx a (by simp))
    let r := (orLit a).run f
    let q := ih r.2 p.w p.bounds p.sat
      (fun b h l hl => valid_mono _ _ p.monotone _ (hx b (by simp [h]) l hl))
    have hshape : (orMany (a::rest)).run f =
        (r.1 :: ((orMany rest).run r.2).1, ((orMany rest).run r.2).2) := rfl
    rw [hshape]
    refine ⟨q.w,Nat.le_trans p.monotone q.monotone,
      agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement,
      q.bounds,q.sat,?_,?_⟩
    · intro y hy
      change y ∈ r.1 :: ((orMany rest).run r.2).1 at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact valid_mono _ _ q.monotone _ p.result_valid
      · exact q.results_valid y hy
    · simp only [List.map_cons]
      rw [lit_agreeThrough _ _ _ _ q.agreement p.result_valid,p.value,q.values_agree]
      congr 1
      apply List.map_congr_left
      intro b h
      unfold orValue
      rw [litValues_agree f v p.w b.toList (hx b (by simp [h])) p.agreement]

theorem orManyArray_witness (f : Cnf) (v : Assignment) (xs : List (Array Lit))
    (hb : bounded f) (hs : satisfied f v)
    (hx : ∀ a ∈ xs, ∀ l ∈ a.toList, validLit f.vars l) :
    let result := (orManyArray xs).run f
    ∃ w, agreeThrough f.vars v w ∧ f.vars ≤ result.2.vars ∧
      bounded result.2 ∧ satisfied result.2 w ∧
      (∀ l ∈ result.1.toList, validLit result.2.vars l) ∧
      result.1.toList.map (litValue w) = xs.map (orValue v) := by
  let p := orMany_witness f v xs hb hs hx
  let r := (orMany xs).run f
  have e : (orManyArray xs).run f = (r.1.toArray,r.2) := rfl
  rw [e]
  exact ⟨p.w,p.agreement,p.monotone,p.bounds,p.sat,p.results_valid,p.values_agree⟩


def composeWitness (f : Cnf) (v : Assignment) (r s : Lit × Cnf) (a b : Bool)
    (p : GateWitness f v r a) (q : GateWitness r.2 p.w s b) :
    GateWitness f v s b :=
  ⟨q.w,Nat.le_trans p.monotone q.monotone,
    agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement,
    q.bounds,q.sat,q.result_valid,q.value⟩

theorem pairClause_sat (v : Assignment) (a b : Lit)
    (h : (litValue v a || litValue v b) = true) : clauseSat v #[a,b] := by
  rw [clauseSat_list]
  simpa only [List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false] using h

/-- The actual tied-reader gadget admits a satisfying extension whenever
its semantic tied-sign condition holds, and returns the reduced charge.
This theorem allows arbitrary signed allocated input literals. -/
noncomputable def tiedCharge_witness (f : Cnf) (v : Assignment)
    (mine theirs theirOther z theirZ charge : Lit) (opposite : Bool)
    (hb : bounded f) (hs : satisfied f v)
    (hm : validLit f.vars mine) (ht : validLit f.vars theirs)
    (hto : validLit f.vars theirOther) (hz : validLit f.vars z)
    (htz : validLit f.vars theirZ) (hc : validLit f.vars charge)
    (hcond : ((litValue v mine || !litValue v theirs || !litValue v theirOther) ||
      (if opposite then litValue v z ^^ litValue v theirZ
       else !(litValue v z ^^ litValue v theirZ))) = true) :
    GateWitness f v ((tiedCharge mine theirs theirOther z theirZ charge opposite).run f)
      (litValue v charge && (litValue v mine || !litValue v theirs || !litValue v theirOther)) := by
  let r1 := (orLit #[mine,-theirs,-theirOther]).run f
  have hin : ∀ l ∈ (#[mine,-theirs,-theirOther] : Array Lit).toList, validLit f.vars l := by
    intro l hl
    change l ∈ [mine,-theirs,-theirOther] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hm
    · exact (valid_neg _ _).mpr ht
    · exact (valid_neg _ _).mpr hto
  let p1 := or_witness f v #[mine,-theirs,-theirOther] hb hs hin
  let nt := litValue v mine || !litValue v theirs || !litValue v theirOther
  have hv1 : litValue p1.w r1.1 = nt := by
    rw [p1.value]
    simp only [List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false]
    rw [← Bool.or_assoc]
    rw [lit_neg _ _ (valid_nonzero _ _ ht),lit_neg _ _ (valid_nonzero _ _ hto)]
  let r2 := (xorPair z theirZ).run r1.2
  let p2 := xorPair_witness r1.2 p1.w z theirZ p1.bounds p1.sat
    (valid_mono _ _ p1.monotone _ hz) (valid_mono _ _ p1.monotone _ htz)
  let p12 := composeWitness f v r1 r2 _ _ p1 p2
  have hv2 : litValue p2.w r2.1 = (litValue v z ^^ litValue v theirZ) := by
    rw [p2.value,lit_agreeThrough _ _ _ _ p1.agreement hz,
      lit_agreeThrough _ _ _ _ p1.agreement htz]
  have hn2 : validLit r2.2.vars r1.1 := valid_mono _ _ p2.monotone _ p1.result_valid
  have hn2v : litValue p2.w r1.1 = nt :=
    (lit_agreeThrough _ _ _ _ p2.agreement p1.result_valid).trans hv1
  let l := if opposite then r2.1 else -r2.1
  have hl : validLit r2.2.vars l := by
    cases opposite
    · exact (valid_neg _ _).mpr p2.result_valid
    · exact p2.result_valid
  have hlv : litValue p2.w l =
      if opposite then litValue v z ^^ litValue v theirZ else !(litValue v z ^^ litValue v theirZ) := by
    cases opposite
    · change litValue p2.w (-r2.1) = _
      rw [lit_neg _ _ (valid_nonzero _ _ p2.result_valid),hv2]
      rfl
    · exact hv2
  let c : Clause := #[r1.1,l]
  have hcb : ∀ a ∈ c.toList, validLit r2.2.vars a := by
    intro a ha
    change a ∈ [r1.1,l] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hn2
    · rw [List.mem_singleton] at ha
      rwa [ha]
  have hcs : clauseSat p2.w c :=
    pairClause_sat _ _ _ (by rw [hn2v,hlv]; exact hcond)
  let f3 := (add c).run r2.2 |>.2
  have h3 := add_preserves r2.2 p2.w c p2.bounds p2.sat hcb hcs
  have h3vars : f3.vars = r2.2.vars := rfl
  let r4 := (orLit #[-charge,-r1.1]).run f3
  have hcharge3 : validLit f3.vars charge := valid_mono _ _ p12.monotone _ hc
  have hn3 : validLit f3.vars r1.1 := hn2
  let p4 := or_witness f3 p2.w #[-charge,-r1.1] h3.1 h3.2 (by
    intro a ha
    change a ∈ [-charge,-r1.1] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact (valid_neg _ _).mpr hcharge3
    · exact (valid_neg _ _).mpr hn3)
  have hv4 : litValue p4.w r4.1 = (!litValue v charge || !nt) := by
    rw [p4.value]
    simp only [List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false]
    rw [lit_neg _ _ (valid_nonzero _ _ hcharge3),lit_neg _ _ (valid_nonzero _ _ hn3),
      lit_agreeThrough f.vars v p2.w charge p12.agreement hc, hn2v]
  let r5 := (orLit #[-r4.1]).run r4.2
  let p5 := or_witness r4.2 p4.w #[-r4.1] p4.bounds p4.sat (by
    intro a ha
    change a ∈ [-r4.1] at ha
    rw [List.mem_singleton] at ha
    rw [ha]
    exact (valid_neg _ _).mpr p4.result_valid)
  have v5 : litValue p5.w r5.1 = (litValue v charge && nt) := by
    rw [p5.value]
    simp only [List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false]
    rw [lit_neg _ _ (valid_nonzero _ _ p4.result_valid),hv4]
    cases litValue v charge <;> cases nt <;> decide
  change GateWitness f v r5 _
  exact ⟨p5.w,Nat.le_trans p12.monotone (Nat.le_trans p4.monotone p5.monotone),
    agree_trans _ _ _ _ _ (Nat.le_trans p12.monotone p4.monotone)
      (agree_trans _ _ _ _ _ p12.monotone p12.agreement p4.agreement) p5.agreement,
    p5.bounds,p5.sat,p5.result_valid,v5⟩



def chainValue (v : Assignment) (spec : Lit × List Lit) : Bool :=
  xorValue v (litValue v spec.1) spec.2

theorem xorValue_agree (n : Nat) (v w : Assignment) (xs : List Lit) (a : Bool)
    (hx : ∀ x ∈ xs, validLit n x) (he : agreeThrough n v w) :
    xorValue w a xs = xorValue v a xs := by
  unfold xorValue
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [lit_agreeThrough _ _ _ _ he (hx x (by simp))]
    exact ih _ (fun y hy => hx y (by simp [hy]))

noncomputable def xorMany_witness (f : Cnf) (v : Assignment) (xs : List (Lit × List Lit))
    (hb : bounded f) (hs : satisfied f v)
    (hx : ∀ spec ∈ xs, validLit f.vars spec.1 ∧ ∀ l ∈ spec.2, validLit f.vars l) :
    ManyWitness f v ((xorMany xs).run f) (xs.map (chainValue v)) := by
  induction xs generalizing f v with
  | nil => exact ⟨v,Nat.le_refl _,agree_refl _ _,hb,hs,by intro y hy; exact False.elim (List.not_mem_nil hy),rfl⟩
  | cons spec rest ih =>
    let p := xorChain_witness f v spec.1 spec.2 hb hs (hx spec (by simp)).1 (hx spec (by simp)).2
    let r := (xorChain spec.1 spec.2).run f
    let q := ih r.2 p.w p.bounds p.sat (fun b h =>
      ⟨valid_mono _ _ p.monotone _ (hx b (by simp [h])).1,
       fun l hl => valid_mono _ _ p.monotone _ ((hx b (by simp [h])).2 l hl)⟩)
    have hshape : (xorMany (spec::rest)).run f =
        (r.1 :: ((xorMany rest).run r.2).1, ((xorMany rest).run r.2).2) := by
      cases spec
      rfl
    rw [hshape]
    refine ⟨q.w,Nat.le_trans p.monotone q.monotone,
      agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement,
      q.bounds,q.sat,?_,?_⟩
    · intro y hy
      change y ∈ r.1 :: ((xorMany rest).run r.2).1 at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact valid_mono _ _ q.monotone _ p.result_valid
      · exact q.results_valid y hy
    · simp only [List.map_cons]
      rw [lit_agreeThrough _ _ _ _ q.agreement p.result_valid,p.value,q.values_agree]
      congr 1
      apply List.map_congr_left
      intro b h
      unfold chainValue
      rw [lit_agreeThrough _ _ _ _ p.agreement (hx b (by simp [h])).1,
        xorValue_agree f.vars v p.w b.2 _ (hx b (by simp [h])).2 p.agreement]


end PheroHash.Security.CnfWitness
