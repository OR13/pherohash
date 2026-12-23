import PheroHash.Research.ConcreteSecurity
import PheroHash.Research.PublicSampling

/-! A distinct literature-anchored research profile. The structured
module has several output polynomials and wider input coefficients,
so the current balanced binary-input Ring-SIS profile is unchanged.
No assumption about lattice hardness is introduced as a Lean axiom. -/
namespace PheroHash.Research.ModuleSIS
set_option exponentiation.threshold 50000
open ParameterizedSIS ParameterizedRing
open PheroHash.Security.PH256React
open PheroHash.Security.LocalCounts

abbrev ModuleKey (s r n q : Nat) := Fin s → PolyKey r n q
abbrev Coefficients (m b : Nat) := Fin m → Fin b
abbrev ModuleDigest (s n q : Nat) := Fin (s*n) → Fin q

def row (hn : n > 0) (i : Fin (s*n)) : Fin s :=
  ⟨i.val/n,(Nat.div_lt_iff_lt_mul hn).mpr i.isLt⟩
def coefficient (hn : n > 0) (i : Fin (s*n)) : Fin n :=
  ⟨i.val%n,Nat.mod_lt _ hn⟩

def moduleDot (A : ModuleKey s r n q) (hn : n > 0) (z : ZVec (r*n))
    (i : Fin (s*n)) : Int :=
  ringDot (A (row hn i)) hn rfl z (coefficient hn i)

def differenceCoeffs (x y : Coefficients m b) : ZVec m :=
  fun i => (x i).val - (y i).val

theorem moduleDot_difference (A : ModuleKey s r n q) (hn : n > 0)
    (x y : Coefficients (r*n) b) (i : Fin (s*n)) :
    moduleDot A hn (differenceCoeffs x y) i =
      moduleDot A hn (fun j => (x j).val) i -
      moduleDot A hn (fun j => (y j).val) i := by
  simp only [moduleDot,ringDot,differenceCoeffs,Int.mul_sub,sum_sub]

def compressModule (A : ModuleKey s r n q) (hn : n > 0) (hq : q > 0)
    (x : Coefficients (r*n) b) : ModuleDigest s n q :=
  fun i => ⟨(moduleDot A hn (fun j => (x j).val) i % (q : Int)).toNat,by
    have hl := Int.emod_nonneg (moduleDot A hn (fun j => (x j).val) i) (by omega : (q : Int) ≠ 0)
    have hu := Int.emod_lt_of_pos (moduleDot A hn (fun j => (x j).val) i) (by omega : (0 : Int) < q)
    omega⟩

/-- Exact homogeneous Module-SIS search assumption with an explicit
infinity-norm bound. The key distribution is independent polynomial
entries, not an independently sampled expanded dense matrix. -/
def moduleRelation (A : ModuleKey s r n q) (hn : n > 0) (beta : Nat)
    (z : ZVec (r*n)) : Prop :=
  (∃ j,z j ≠ 0) ∧ (∀ j,-(beta : Int) ≤ z j ∧ z j ≤ (beta : Int)) ∧
  (∀ i,moduleDot A hn z i % (q : Int) = 0)

theorem module_compression_collision (A : ModuleKey s r n q) (hn : n > 0) (hq : q > 0)
    (beta : Nat) (hb : b ≤ beta+1) (x y : Coefficients (r*n) b)
    (hne : x ≠ y) (he : compressModule A hn hq x = compressModule A hn hq y) :
    moduleRelation A hn beta (differenceCoeffs x y) := by
  classical
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction
    intro hc
    apply hne
    funext i
    apply Fin.ext
    have h : differenceCoeffs x y i = 0 := by
      apply Classical.byContradiction
      intro hne'
      exact hc ⟨i,hne'⟩
    unfold differenceCoeffs at h
    omega
  · intro j
    have hx := (x j).isLt
    have hy := (y j).isLt
    unfold differenceCoeffs
    omega
  · intro i
    rw [moduleDot_difference]
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    have h := congrArg Fin.val (congrFun he i)
    change (moduleDot A hn (fun j => (x j).val) i % (q : Int)).toNat =
      (moduleDot A hn (fun j => (y j).val) i % (q : Int)).toNat at h
    have hx := Int.emod_nonneg (moduleDot A hn (fun j => (x j).val) i) (by omega : (q : Int) ≠ 0)
    have hy := Int.emod_nonneg (moduleDot A hn (fun j => (y j).val) i) (by omega : (q : Int) ≠ 0)
    omega

def moduleKeys (s r n q : Nat) : List (ModuleKey s r n q) :=
  assignments (keys r n q) s

theorem moduleKeys_length (s r n q : Nat) :
    (moduleKeys s r n q).length = q^(n*r*s) := by
  rw [moduleKeys,assignments_length,keys_length,← Nat.pow_mul]

theorem moduleKeys_nd (s r n q : Nat) : (moduleKeys s r n q).Nodup :=
  assignments_nodup _ (keys_nd r n q) s

theorem moduleKeys_complete (A : ModuleKey s r n q) : A ∈ moduleKeys s r n q :=
  assignments_complete _ (fun x => keys_complete x) s A

/-! A chain with an injective initial/continuation encoding, not two
full digests per node. This permits compression at the published
module dimensions even though a binary tree cannot fit. Evaluating
one byte per step is a simple security reference, not an efficient
production implementation. No length limit or assumed random IV. -/
structure ChainEncoding (D Block : Type) where
  initial : Block
  step : D → UInt8 → Block
  disjoint : ∀ d b, initial ≠ step d b
  injective : ∀ d e a b, step d a = step e b → d = e ∧ a = b

def chain (enc : ChainEncoding D Block) (C : Block → D) : List UInt8 → D
  | [] => C enc.initial
  | a::as => C (enc.step (chain enc C as) a)

def chainTop (enc : ChainEncoding D Block) (C : Block → D) : List UInt8 → Block
  | [] => enc.initial
  | a::as => enc.step (chain enc C as) a

theorem chain_top (enc : ChainEncoding D Block) (C : Block → D) (a : List UInt8) :
    chain enc C a = C (chainTop enc C a) := by cases a <;> rfl

def chainExtract [DecidableEq Block] (enc : ChainEncoding D Block) (C : Block → D) :
    List UInt8 → List UInt8 → Option (Block × Block)
  | [],b =>
    let x := enc.initial
    let y := chainTop enc C b
    if x = y then none else some (x,y)
  | a::as,[] =>
    let x := enc.step (chain enc C as) a
    let y := enc.initial
    if x = y then none else some (x,y)
  | a::as,b::bs =>
    let x := enc.step (chain enc C as) a
    let y := enc.step (chain enc C bs) b
    if x = y then chainExtract enc C as bs else some (x,y)

theorem chain_extract_complete [DecidableEq Block] (enc : ChainEncoding D Block) (C : Block → D)
    (a b : List UInt8) (hne : a ≠ b) (he : chain enc C a = chain enc C b) :
    ∃ x y, chainExtract enc C a b = some (x,y) ∧ x ≠ y ∧ C x = C y := by
  classical
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact False.elim (hne rfl)
    | cons b bs =>
      have h := enc.disjoint (chain enc C bs) b
      exact ⟨_,_,by simp [chainExtract,chainTop,h],h,he⟩
  | cons a as ih =>
    cases b with
    | nil =>
      have h := (enc.disjoint (chain enc C as) a).symm
      exact ⟨_,_,by simp [chainExtract,h],h,he⟩
    | cons b bs =>
      by_cases h : enc.step (chain enc C as) a = enc.step (chain enc C bs) b
      · obtain ⟨hd,hb⟩ := enc.injective _ _ _ _ h
        have hn : as ≠ bs := by intro e; exact hne (by rw [hb,e])
        obtain ⟨x,y,hxy,hn',hc⟩ := ih bs hn hd
        exact ⟨x,y,by simp [chainExtract,h,hxy],hn',hc⟩
      · exact ⟨_,_,by simp [chainExtract,h],h,he⟩

/-! Cache a digest and its compression inputs in one traversal, so
the reduction need not repeatedly recompute suffix hashes. The proof
counts compression calls, not machine instructions. -/
def chainTrace (enc : ChainEncoding D Block) (C : Block → D) :
    List UInt8 → D × List Block
  | [] => (C enc.initial,[enc.initial])
  | a::as =>
    let result := chainTrace enc C as
    let x := enc.step result.1 a
    (C x,x::result.2)

theorem chainTrace_root (enc : ChainEncoding D Block) (C : Block → D) (a : List UInt8) :
    (chainTrace enc C a).1 = chain enc C a := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [chainTrace,chain,ih]

theorem chainTrace_length (enc : ChainEncoding D Block) (C : Block → D) (a : List UInt8) :
    (chainTrace enc C a).2.length = a.length+1 := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [chainTrace,ih]

def scanTrace [DecidableEq Block] : List Block → List Block → Option (Block × Block)
  | x::xs,y::ys => if x = y then scanTrace xs ys else some (x,y)
  | _,_ => none

theorem scan_trace_eq [DecidableEq Block] (enc : ChainEncoding D Block) (C : Block → D)
    (a b : List UInt8) :
    scanTrace (chainTrace enc C a).2 (chainTrace enc C b).2 =
      chainExtract enc C a b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [chainTrace,chainExtract,chainTop,scanTrace]
    | cons b bs => simp [chainTrace,chainTrace_root,chainExtract,chainTop,scanTrace,enc.disjoint]
  | cons a as ih =>
    cases b with
    | nil => simp [chainTrace,chainTrace_root,chainExtract,scanTrace,(enc.disjoint _ _).symm]
    | cons b bs => simp [chainTrace,chainTrace_root,chainExtract,scanTrace,ih]

/-- Count each invocation of C in the recursive trace definition. -/
def traceCalls : List UInt8 → Nat
  | [] => 1
  | _::as => 1 + traceCalls as

theorem trace_calls_eq (a : List UInt8) : traceCalls a = a.length+1 := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [traceCalls,ih,Nat.add_comm]

def scanCalls [DecidableEq Block] : List Block → List Block → Nat
  | x::xs,y::ys => 1 + if x = y then scanCalls xs ys else 0
  | _,_ => 0

theorem scan_calls_bound [DecidableEq Block] (xs ys : List Block) :
    scanCalls xs ys ≤ min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [scanCalls]
  | cons x xs ih =>
    cases ys with
    | nil => simp [scanCalls]
    | cons y ys =>
      simp only [scanCalls,List.length_cons]
      have h := ih ys
      split <;> omega

theorem cached_reduction_calls [DecidableEq Block] (enc : ChainEncoding D Block) (C : Block → D)
    (a b : List UInt8) :
    traceCalls a + traceCalls b = a.length+b.length+2 ∧
      scanCalls (chainTrace enc C a).2 (chainTrace enc C b).2 ≤ min a.length b.length+1 := by
  constructor
  · rw [trace_calls_eq,trace_calls_eq]; omega
  · have h := scan_calls_bound (chainTrace enc C a).2 (chainTrace enc C b).2
    rw [chainTrace_length,chainTrace_length] at h
    omega

/-- Published GCKSign module-SIS parameter set 3 (2024 paper, Table 2).
We use a *smaller* infinity norm bound for collision differences.
The published heuristic estimate is not an unconditional theorem. -/
abbrev ProfileKey := ModuleKey 7 17 256 134217649
abbrev ProfileDigest := ModuleDigest 7 256 134217649
abbrev ProfileBlock := Coefficients (17*256) 262144

def profileInitial : ProfileBlock := fun _ => 0

def profileStep (d : ProfileDigest) (b : UInt8) : ProfileBlock :=
  fun i =>
    if i.val = 0 then ⟨b.toNat+1,by have := b.toNat_lt; omega⟩
    else if h : i.val < 1793 then
      ⟨(d ⟨i.val-1,by omega⟩).val%262144,by omega⟩
    else if h : i.val < 3585 then
      ⟨(d ⟨i.val-1793,by omega⟩).val/262144,by
        have hv := (d ⟨i.val-1793,by omega⟩).isLt
        omega⟩
    else 0

theorem profile_disjoint (d : ProfileDigest) (b : UInt8) :
    profileInitial ≠ profileStep d b := by
  intro h
  have e := congrArg Fin.val (congrFun h ⟨0,by decide⟩)
  simp [profileInitial,profileStep] at e

theorem step_byte (d : ProfileDigest) (b : UInt8) :
    (profileStep d b 0).val = b.toNat+1 := by simp [profileStep]

theorem step_low (d : ProfileDigest) (b : UInt8) (i : Fin (7*256)) :
    (profileStep d b ⟨i.val+1,by have := i.isLt; omega⟩).val = (d i).val%262144 := by
  unfold profileStep
  simp [show i.val+1 < 1793 by have := i.isLt; omega]

theorem step_high (d : ProfileDigest) (b : UInt8) (i : Fin (7*256)) :
    (profileStep d b ⟨i.val+1793,by have := i.isLt; omega⟩).val = (d i).val/262144 := by
  unfold profileStep
  simp [show ¬ i.val+1793 < 1793 by omega,
    show i.val+1793 < 3585 by have := i.isLt; omega]

theorem profile_step_inj (d e : ProfileDigest) (a b : UInt8)
    (h : profileStep d a = profileStep e b) : d = e ∧ a = b := by
  constructor
  · funext i
    apply Fin.ext
    have hlo := congrArg Fin.val (congrFun h ⟨i.val+1,by have := i.isLt; omega⟩)
    have hhi := congrArg Fin.val (congrFun h ⟨i.val+1793,by have := i.isLt; omega⟩)
    rw [step_low,step_low] at hlo
    rw [step_high,step_high] at hhi
    omega
  · have hb := congrArg Fin.val (congrFun h 0)
    rw [step_byte,step_byte] at hb
    exact UInt8.toNat.inj (by omega)

def profileEncoding : ChainEncoding ProfileDigest ProfileBlock :=
  ⟨profileInitial,profileStep,profile_disjoint,profile_step_inj⟩

def profileCompress (A : ProfileKey) (x : ProfileBlock) : ProfileDigest :=
    compressModule A (by decide) (by decide) x

def profileHash (A : ProfileKey) (m : List UInt8) : ProfileDigest :=
  chain profileEncoding (profileCompress A) m

/-- Same exact published module tuple; bound 524138 = 2(B-Ls).
Our actual bounded input differences are at most 262143. -/
theorem profile_collision (A : ProfileKey) (a b : List UInt8)
    (hne : a ≠ b) (he : profileHash A a = profileHash A b) :
    ∃ z, moduleRelation A (by decide) 524138 z := by
  classical
  obtain ⟨x,y,_,hn,hc⟩ := chain_extract_complete profileEncoding (profileCompress A) a b hne he
  exact ⟨_,module_compression_collision A (by decide) (by decide) 524138 (by decide) x y hn hc⟩

def coeffDecEq (x y : Coefficients m b) : Decidable (x = y) :=
  match decEq (List.ofFn x) (List.ofFn y) with
  | isTrue h => isTrue (PheroHash.Security.PH256SecurityScope.ofFn_inj x y h)
  | isFalse h => isFalse (fun e => h (congrArg List.ofFn e))

def profileLiftPair (A : ProfileKey) (a b : List UInt8) : Option (ZVec (17*256)) :=
  letI : DecidableEq ProfileBlock := coeffDecEq
  (scanTrace (chainTrace profileEncoding (profileCompress A) a).2
    (chainTrace profileEncoding (profileCompress A) b).2).map
    (fun (x,y) => differenceCoeffs x y)

theorem profile_lift_tight (A : ProfileKey) (a b : List UInt8)
    (hne : a ≠ b) (he : profileHash A a = profileHash A b) :
    ∃ z, profileLiftPair A a b = some z ∧ moduleRelation A (by decide) 262143 z := by
  letI : DecidableEq ProfileBlock := coeffDecEq
  obtain ⟨x,y,hxy,hn,hc⟩ := chain_extract_complete profileEncoding (profileCompress A) a b hne he
  refine ⟨differenceCoeffs x y,?_,module_compression_collision A (by decide) (by decide)
    262143 (by decide) x y hn hc⟩
  unfold profileLiftPair
  simp [scan_trace_eq,hxy]

theorem profile_lift_complete (A : ProfileKey) (a b : List UInt8)
    (hne : a ≠ b) (he : profileHash A a = profileHash A b) :
    ∃ z, profileLiftPair A a b = some z ∧ moduleRelation A (by decide) 524138 z := by
  obtain ⟨z,hz,hn,hm,hq⟩ := profile_lift_tight A a b hne he
  refine ⟨z,hz,hn,?_,hq⟩
  intro j
  have h := hm j
  omega

abbrev ProfileFinder := ProfileKey → Option (List UInt8 × List UInt8)
abbrev ProfileRelationFinder := ProfileKey → Option (ZVec (17*256))

noncomputable def profileWin (find : ProfileFinder) (A : ProfileKey) : Bool := by
  classical
  exact match find A with
    | none => false
    | some (a,b) => decide (a ≠ b ∧ profileHash A a = profileHash A b)

noncomputable def profileRelationWin (find : ProfileRelationFinder) (A : ProfileKey) : Bool := by
  classical
  exact match find A with
    | none => false
    | some z => decide (moduleRelation A (by decide) 524138 z)

def profileLift (find : ProfileFinder) (A : ProfileKey) : Option (ZVec (17*256)) :=
  (find A).bind (fun (a,b) => profileLiftPair A a b)

theorem profile_lift_success (find : ProfileFinder) (A : ProfileKey)
    (h : profileWin find A = true) :
    profileRelationWin (profileLift find) A = true := by
  classical
  cases he : find A with
  | none => simp [profileWin,he] at h
  | some pair =>
    rcases pair with ⟨a,b⟩
    simp only [profileWin,he,decide_eq_true_eq] at h
    obtain ⟨z,hz,hr⟩ := profile_lift_complete A a b h.1 h.2
    simp [profileRelationWin,profileLift,he,hz,hr]

theorem profile_uniform_reduction (find : ProfileFinder) :
    (moduleKeys 7 17 256 134217649).countP (profileWin find) ≤
    (moduleKeys 7 17 256 134217649).countP (profileRelationWin (profileLift find)) :=
  PheroHash.Security.PH256Cut.countP_mono _ _ _ (fun A _ => profile_lift_success find A)

open ParameterizedGames
open PheroHash.Security.PH256SecurityScope

def profilePreimageLift (invert : ProfileKey → ProfileDigest → List UInt8)
    (challenge : List UInt8) : ProfileRelationFinder :=
  profileLift (fun A => some (invert A (profileHash A challenge),challenge))

theorem profile_random_preimage (invert : ProfileKey → ProfileDigest → List UInt8)
    (A : ProfileKey) (L : Nat) :
    (messages L).countP (inversionWin (profileHash A) (invert A)) ≤
      134217649^1792 + (messages L).countP (fun x => profileRelationWin
        (profilePreimageLift invert x) A) := by
  have h := inversion_partition_bound (profileHash A) (invert A) (messages L)
    (rows 1792 134217649) (messages_nodup L)
    (fun x _ => assignments_complete _ (fun v => List.mem_finRange v) _ (profileHash A x))
  have hr : (rows 1792 134217649).length = 134217649^1792 := by simp [rows,assignments_length]
  rw [hr] at h
  refine Nat.le_trans h (Nat.add_le_add_left (PheroHash.Security.PH256Cut.countP_mono _ _ _ ?_) _)
  intro x _ hx
  classical
  simp only [inversionCollision,decide_eq_true_eq] at hx
  apply profile_lift_success (fun B => some (invert B (profileHash B x),x)) A
  simp [profileWin,hx]

def profileSecondLift (find : ProfileKey → List UInt8 → List UInt8)
    (challenge : List UInt8) : ProfileRelationFinder :=
  profileLift (fun A => some (find A challenge,challenge))

noncomputable def profileSecondWin (find : ProfileKey → List UInt8 → List UInt8)
    (A : ProfileKey) (x : List UInt8) : Bool := by
  classical
  exact decide (find A x ≠ x ∧ profileHash A (find A x) = profileHash A x)

theorem profile_random_second (find : ProfileKey → List UInt8 → List UInt8)
    (A : ProfileKey) (L : Nat) :
    (messages L).countP (profileSecondWin find A) ≤
    (messages L).countP (fun x => profileRelationWin (profileSecondLift find x) A) := by
  apply PheroHash.Security.PH256Cut.countP_mono _ _ _
  intro x _ h
  classical
  simp [profileSecondWin] at h
  apply profile_lift_success (fun B => some (find B x,x)) A
  simp [profileWin,h]

open ConcreteSecurity
open PheroHash.Security.PH256WorkModel

def profileLiftModel (M : PairProgram Program ProfileKey) (E : Nat) :
    WorkModel Program ProfileKey (ZVec (17*256)) :=
  ⟨fun program A => (M.eval program A).bind fun (pair,cost) =>
    (profileLiftPair A pair.1 pair.2).map (fun z => (z,cost.combine ⟨0,0,E,0⟩))⟩

theorem profile_budget_transfer (M : PairProgram Program ProfileKey)
    (program : Program) (T E : Nat) :
    (moduleKeys 7 17 256 134217649).countP (profileWin (budgetedPair M program T)) ≤
    (moduleKeys 7 17 256 134217649).countP
      (profileRelationWin (budgetedRelation (profileLiftModel M E) program (T+E))) := by
  apply PheroHash.Security.PH256Cut.countP_mono _ _ _
  intro A _ hw
  classical
  cases he : M.eval program A with
  | none => simp [budgetedPair,profileWin,he] at hw
  | some result =>
    rcases result with ⟨⟨a,b⟩,cost⟩
    by_cases hc : cost.total ≤ T
    · have hb := hw
      simp [budgetedPair,profileWin,he,hc] at hb
      obtain ⟨z,hz,hr⟩ := profile_lift_complete A a b hb.1 hb.2
      have hbudget : (cost.combine ⟨0,0,E,0⟩).total ≤ T+E := by
        rw [Usage.combine_total]
        simpa [Usage.total] using Nat.add_le_add_right hc E
      simp [budgetedRelation,profileLiftModel,profileRelationWin,he,hz,hbudget,hr]
    · simp [budgetedPair,profileWin,he,hc] at hw

/-- Conditional 256-bit concrete work/success target for the exact
literature-anchored module tuple. Neither the published estimate nor
the assumption E<=T is certified by this theorem. -/
theorem profile_256_conditional (M : PairProgram Program ProfileKey)
    (program : Program) (T E : Nat) (hoverhead : E ≤ T)
    (hardness : 2^257 * (moduleKeys 7 17 256 134217649).countP
      (profileRelationWin (budgetedRelation (profileLiftModel M E) program (T+E))) ≤
      (T+E)*(moduleKeys 7 17 256 134217649).length) :
    2^256 * (moduleKeys 7 17 256 134217649).countP
      (profileWin (budgetedPair M program T)) ≤ T*(moduleKeys 7 17 256 134217649).length :=
  work_success_transfer 256 T E _ _ _
    (profile_budget_transfer M program T E) hoverhead hardness

/-- The published estimate suggests a 35-bit *nominal* allowance for
reduction overhead. This theorem only uses a hypothetical exact
291-bit work/success premise; it does not turn an estimate into a lower
bound. The real cost convention must justify both premises. -/
theorem profile_291_margin_conditional (M : PairProgram Program ProfileKey)
    (program : Program) (T E : Nat) (hoverhead : T+E ≤ 2^35*T)
    (hardness : 2^291 * (moduleKeys 7 17 256 134217649).countP
      (profileRelationWin (budgetedRelation (profileLiftModel M E) program (T+E))) ≤
      (T+E)*(moduleKeys 7 17 256 134217649).length) :
    2^256 * (moduleKeys 7 17 256 134217649).countP
      (profileWin (budgetedPair M program T)) ≤ T*(moduleKeys 7 17 256 134217649).length := by
  have h1 := Nat.mul_le_mul_left (2^291) (profile_budget_transfer M program T E)
  have h2 := Nat.mul_le_mul_right (moduleKeys 7 17 256 134217649).length hoverhead
  have h := Nat.le_trans (Nat.le_trans h1 hardness) h2
  change _ ≤ _ at h
  rw [show 2^291 = 2^35*2^256 by rw [← Nat.pow_add]] at h
  simp only [Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

/-- For sufficiently long uniform original messages, the extra
original-guess term in the preimage reduction is <= 2^-256. This
does not apply to arbitrary targets or low-entropy messages. -/
theorem profile_original_bound (L : Nat) (hL : 6080 ≤ L) :
    2^256 * 134217649^1792 ≤ 256^L := by
  have hq : 134217649 ≤ 2^27 := by decide
  have h := Nat.mul_le_mul_left (2^256) (Nat.pow_le_pow_left hq 1792)
  apply Nat.le_trans h
  rw [← Nat.pow_mul,← Nat.pow_add,show 256 = 2^8 by decide,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Exact fixed-width coefficient encoding and key size of this
profile. A full digest is retained; truncation does not follow from
the Module-SIS reduction. -/
theorem profile_sizes :
    7*256*27 = 6048*8 ∧ 7*17*256*27 = 102816*8 ∧
    17*256*18 = 9792*8 ∧ 262144-1 ≤ 524138 := by decide

end PheroHash.Research.ModuleSIS
