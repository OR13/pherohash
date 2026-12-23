import PheroHash.Research.ModuleSIS

/-! Compact binary-input Module-SIS research reference, following the
n=128, N=256, q=65537 MiNTT parameter row (Vaughn/Borowczak,
IEEE Access 2026, section III-B and Tables 2/3). The exact hardness
premise below is NOT certified by the paper's attack estimates. -/
namespace PheroHash.Research.CompactModule
open ModuleSIS ParameterizedSIS ParameterizedTree ConcreteSecurity
open PheroHash.Security.PH256WorkModel
set_option exponentiation.threshold 50000

abbrev Key := ModuleKey 2 68 128 65537
abbrev Digest := ModuleDigest 2 128 65537
abbrev Block := Coefficients (68*128) 2

def bitCoeff (b : Bool) : Fin 2 := if b then 1 else 0
theorem bitCoeff_inj (a b : Bool) (h : bitCoeff a = bitCoeff b) : a = b := by
  cases a <;> cases b <;> simp_all [bitCoeff]

def blockOf (xs : List Bool) (h : xs.length = 68*128) : Block :=
  fun i => bitCoeff (toBits xs h i)

theorem blockOf_inj (xs ys : List Bool) (hx : xs.length = 68*128)
    (hy : ys.length = 68*128) (h : blockOf xs hx = blockOf ys hy) : xs = ys := by
  apply toBits_inj xs ys hx hy
  funext i
  exact bitCoeff_inj _ _ (congrFun h i)

def initialList : List Bool := List.replicate (68*128) false
def stepList (d : Digest) (b : UInt8) : List Bool :=
  true :: (wordBits 8 b.toFin ++ digestBits 17 d ++ List.replicate 4343 false)

theorem initial_length : initialList.length = 68*128 := by simp only [initialList,List.length_replicate]
theorem step_length (d : Digest) (b : UInt8) : (stepList d b).length = 68*128 := by
  simp only [stepList,List.length_cons,List.length_append,wordBits_length,digestBits_length,List.length_replicate]

def initial : Block := blockOf initialList initial_length
def step (d : Digest) (b : UInt8) : Block := blockOf (stepList d b) (step_length d b)

theorem disjoint (d : Digest) (b : UInt8) : initial ≠ step d b := by
  intro h
  have he := blockOf_inj _ _ _ _ h
  have hh := congrArg List.head? he
  simp only [initialList,stepList,List.head?_replicate,List.head?_cons] at hh
  contradiction

theorem step_inj (d e : Digest) (a b : UInt8) (h : step d a = step e b) :
    d = e ∧ a = b := by
  have he := blockOf_inj _ _ _ _ h
  have ht : wordBits 8 a.toFin ++ digestBits 17 d =
      wordBits 8 b.toFin ++ digestBits 17 e := by
    apply List.append_cancel_right
    simpa only [stepList,List.cons.injEq,true_and] using he
  have hb := congrArg (List.take 8) ht
  rw [List.take_append_of_le_length (by simp [wordBits_length]),
    List.take_append_of_le_length (by simp [wordBits_length]),
    List.take_of_length_le (by simp [wordBits_length]),
    List.take_of_length_le (by simp [wordBits_length])] at hb
  have hfin := wordBits_inj 8 (by decide : 256 ≤ 2^8) _ _ hb
  have hbyte : a = b := UInt8.toNat.inj (congrArg Fin.val hfin)
  subst b
  exact ⟨digestBits_inj 17 (by decide) _ _ (List.append_cancel_left ht),rfl⟩

def encoding : ChainEncoding Digest Block := ⟨initial,step,disjoint,step_inj⟩

def compress (A : Key) (x : Block) : Digest :=
  compressModule A (by decide) (by decide) x

def hash (A : Key) (m : List UInt8) : Digest := chain encoding (compress A) m

def liftPair (A : Key) (a b : List UInt8) : Option (ZVec (68*128)) :=
  letI : DecidableEq Block := coeffDecEq
  (scanTrace (chainTrace encoding (compress A) a).2
    (chainTrace encoding (compress A) b).2).map
    (fun (x,y) => differenceCoeffs x y)

theorem lift_complete (A : Key) (a b : List UInt8) (hne : a ≠ b)
    (he : hash A a = hash A b) :
    ∃ z, liftPair A a b = some z ∧ moduleRelation A (by decide) 1 z := by
  letI : DecidableEq Block := coeffDecEq
  obtain ⟨x,y,hxy,hn,hc⟩ := chain_extract_complete encoding (compress A) a b hne he
  refine ⟨differenceCoeffs x y,?_,module_compression_collision A (by decide) (by decide)
    1 (by decide) x y hn hc⟩
  unfold liftPair
  simp [scan_trace_eq,hxy]

abbrev Finder := Key → Option (List UInt8 × List UInt8)
abbrev RelationFinder := Key → Option (ZVec (68*128))

noncomputable def win (find : Finder) (A : Key) : Bool := by
  classical
  exact match find A with
    | none => false
    | some (a,b) => decide (a ≠ b ∧ hash A a = hash A b)

noncomputable def relationWin (find : RelationFinder) (A : Key) : Bool := by
  classical
  exact match find A with
    | none => false
    | some z => decide (moduleRelation A (by decide) 1 z)

def lift (find : Finder) (A : Key) : Option (ZVec (68*128)) :=
  (find A).bind fun (a,b) => liftPair A a b

theorem lift_success (find : Finder) (A : Key) (h : win find A = true) :
    relationWin (lift find) A = true := by
  classical
  cases he : find A with
  | none => simp [win,he] at h
  | some pair =>
    rcases pair with ⟨a,b⟩
    simp only [win,he,decide_eq_true_eq] at h
    obtain ⟨z,hz,hr⟩ := lift_complete A a b h.1 h.2
    simp [relationWin,lift,he,hz,hr]

theorem uniform_reduction (find : Finder) :
    (moduleKeys 2 68 128 65537).countP (win find) ≤
    (moduleKeys 2 68 128 65537).countP (relationWin (lift find)) :=
  PheroHash.Security.PH256Cut.countP_mono _ _ _ (fun A _ => lift_success find A)

def liftModel (M : PairProgram Program Key) (E : Nat) :
    WorkModel Program Key (ZVec (68*128)) :=
  ⟨fun program A => (M.eval program A).bind fun (pair,cost) =>
    (liftPair A pair.1 pair.2).map (fun z => (z,cost.combine ⟨0,0,E,0⟩))⟩

theorem budget_transfer (M : PairProgram Program Key) (program : Program) (T E : Nat) :
    (moduleKeys 2 68 128 65537).countP (win (budgetedPair M program T)) ≤
    (moduleKeys 2 68 128 65537).countP
      (relationWin (budgetedRelation (liftModel M E) program (T+E))) := by
  apply PheroHash.Security.PH256Cut.countP_mono _ _ _
  intro A _ hw
  classical
  cases he : M.eval program A with
  | none => simp [budgetedPair,win,he] at hw
  | some result =>
    rcases result with ⟨⟨a,b⟩,cost⟩
    by_cases hc : cost.total ≤ T
    · have hb := hw
      simp [budgetedPair,win,he,hc] at hb
      obtain ⟨z,hz,hr⟩ := lift_complete A a b hb.1 hb.2
      have hbudget : (cost.combine ⟨0,0,E,0⟩).total ≤ T+E := by
        rw [Usage.combine_total]
        simpa [Usage.total] using Nat.add_le_add_right hc E
      simp [budgetedRelation,liftModel,relationWin,he,hz,hbudget,hr]
    · simp [budgetedPair,win,he,hc] at hw

theorem conditional_256 (M : PairProgram Program Key) (program : Program) (T E : Nat)
    (hoverhead : E ≤ T)
    (hardness : 2^257 * (moduleKeys 2 68 128 65537).countP
      (relationWin (budgetedRelation (liftModel M E) program (T+E))) ≤
      (T+E)*(moduleKeys 2 68 128 65537).length) :
    2^256 * (moduleKeys 2 68 128 65537).countP (win (budgetedPair M program T)) ≤
      T*(moduleKeys 2 68 128 65537).length :=
  work_success_transfer 256 T E _ _ _ (budget_transfer M program T E) hoverhead hardness

theorem sizes :
    2*128*17 = 544*8 ∧ 2*68*128*17 = 36992*8 ∧ 68*128 = 1088*8 := by decide

/-- Cardinality of the full digest alphabet; a fixed 512-bit wire
truncation cannot encode every possible residue vector injectively. -/
theorem digest_cardinality :
    2^4096 < 65537^256 ∧ 65537^256 < 2^4104 := by decide

/-- Exact relation norm in the published binary input dimensions. -/
theorem norm_bound (A : Key) (z : ZVec (68*128))
    (h : moduleRelation A (by decide) 1 z) : squaredNorm z ≤ 8704 := by
  unfold squaredNorm
  have he := sum_le_length (List.finRange (68*128)) (fun j => z j*z j) (by
    intro j _
    obtain ⟨hl,hr⟩ := h.2.1 j
    have hc : z j = -1 ∨ z j = 0 ∨ z j = 1 := by omega
    rcases hc with h'|h'|h' <;> simp [h'])
  simpa using he

open ParameterizedGames PheroHash.Security.LocalCounts PheroHash.Security.PH256React
open PheroHash.Security.PH256SecurityScope

theorem random_preimage (invert : Key → Digest → List UInt8) (A : Key) (L : Nat) :
    (messages L).countP (inversionWin (hash A) (invert A)) ≤
      65537^256 + (messages L).countP (fun x => relationWin
        (lift (fun B => some (invert B (hash B x),x))) A) := by
  have h := inversion_partition_bound (hash A) (invert A) (messages L)
    (rows 256 65537) (messages_nodup L)
    (fun x _ => assignments_complete _ (fun v => List.mem_finRange v) _ (hash A x))
  have hr : (rows 256 65537).length = 65537^256 := by simp [rows,assignments_length]
  rw [hr] at h
  refine Nat.le_trans h (Nat.add_le_add_left (PheroHash.Security.PH256Cut.countP_mono _ _ _ ?_) _)
  intro x _ hx
  classical
  simp only [inversionCollision,decide_eq_true_eq] at hx
  apply lift_success (fun B => some (invert B (hash B x),x)) A
  simp [win,hx]

noncomputable def secondWin (find : Key → List UInt8 → List UInt8)
    (A : Key) (x : List UInt8) : Bool := by
  classical
  exact decide (find A x ≠ x ∧ hash A (find A x) = hash A x)

theorem random_second (find : Key → List UInt8 → List UInt8)
    (A : Key) (L : Nat) :
    (messages L).countP (secondWin find A) ≤
    (messages L).countP (fun x => relationWin (lift (fun B => some (find B x,x))) A) := by
  apply PheroHash.Security.PH256Cut.countP_mono _ _ _
  intro x _ h
  classical
  simp [secondWin] at h
  apply lift_success (fun B => some (find B x,x)) A
  simp [win,h]

theorem original_bound (L : Nat) (hL : 545 ≤ L) :
    2^256 * 65537^256 ≤ 256^L := by
  have h := Nat.mul_le_mul_left (2^256) (Nat.le_of_lt digest_cardinality.2)
  apply Nat.le_trans h
  rw [← Nat.pow_add,show 256 = 2^8 by decide,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end PheroHash.Research.CompactModule
