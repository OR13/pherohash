import PheroHash.Research.ParameterizedGames

/-!
# Alternative research candidate: negacyclic Ring-SIS

A tuple of independently uniform public polynomials in
R_q = (Z/qZ)[X]/(X^n+1) replaces a dense independent matrix.
Its expansion is a structured matrix, NOT uniform over dense
matrices. This is a separate hardness assumption. No lattice
solver, hardness estimate or production parameters are implied.
-/
namespace PheroHash.Research.ParameterizedRing
open ParameterizedSIS ParameterizedTree ParameterizedGames
open PheroHash.Security.PH256React
open PheroHash.Security.LocalCounts

abbrev PolyKey (r n q : Nat) := Fin r → Fin n → Fin q

def signedCoefficient (A : PolyKey r n q) (hn : n > 0)
    (hm : m = r*n) (i : Fin n) (j : Fin m) : Int :=
  let b : Fin r := ⟨j.val/n, (Nat.div_lt_iff_lt_mul hn).mpr (hm ▸ j.isLt)⟩
  let c := j.val%n
  let a : Fin n := ⟨(i.val+n-c)%n,Nat.mod_lt _ hn⟩
  if c ≤ i.val then (A b a).val else -((A b a).val : Int)

def expand (A : PolyKey r n q) (hn : n > 0) (hq : q > 0) (hm : m = r*n) : Matrix n m q :=
  fun i j => ⟨((signedCoefficient A hn hm i j) % (q : Int)).toNat,by
    have hl := Int.emod_nonneg (signedCoefficient A hn hm i j) (by omega : (q : Int) ≠ 0)
    have hu := Int.emod_lt_of_pos (signedCoefficient A hn hm i j) (by omega : (0 : Int) < q)
    omega⟩

theorem expand_coeff (A : PolyKey r n q) (hn : n > 0) (hq : q > 0)
    (hm : m = r*n) (i : Fin n) (j : Fin m) :
    ((expand A hn hq hm i j).val : Int) = signedCoefficient A hn hm i j % (q : Int) := by
  unfold expand
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

/-- Coefficients of the sum A_j(X) z_j(X) modulo X^n+1, before
reduction modulo q. The wraparound terms change sign. -/
def ringDot (A : PolyKey r n q) (hn : n > 0) (hm : m = r*n)
    (z : ZVec m) (i : Fin n) : Int :=
  ((List.finRange m).map (fun j => signedCoefficient A hn hm i j * z j)).sum

theorem sum_mod_congr (xs : List α) (f g : α → Int) (q : Int)
    (h : ∀ x ∈ xs, f x % q = g x % q) :
    (xs.map f).sum % q = (xs.map g).sum % q := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Int.add_emod (f a), Int.add_emod (g a), h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

/-- The dense expansion computes precisely the negacyclic polynomial
map, coefficient by coefficient modulo q. -/
theorem expand_dot (A : PolyKey r n q) (hn : n > 0) (hq : q > 0)
    (hm : m = r*n) (z : ZVec m) (i : Fin n) :
    ParameterizedSIS.dot (expand A hn hq hm) z i % (q : Int) = ringDot A hn hm z i % (q : Int) := by
  unfold ParameterizedSIS.dot ringDot
  apply sum_mod_congr
  intro j _
  rw [expand_coeff,Int.mul_emod (signedCoefficient A hn hm i j % (q : Int)),
    Int.mul_emod (signedCoefficient A hn hm i j),Int.emod_emod]

def ringRelation (A : PolyKey r n q) (hn : n > 0) (hm : m = r*n) (z : ZVec m) : Prop :=
  (∃ j, z j ≠ 0) ∧ (∀ j, -1 ≤ z j ∧ z j ≤ 1) ∧
    (∀ i, ringDot A hn hm z i % (q : Int) = 0)

theorem expansion_relation (A : PolyKey r n q) (hn : n > 0) (hq : q > 0)
    (hm : m = r*n) (z : ZVec m) :
    validRelation (expand A hn hq hm) z ↔ ringRelation A hn hm z := by
  unfold validRelation ringRelation
  simp only [expand_dot A hn hq hm z]

def ringCompression (A : PolyKey r n q) (hn : n > 0) (hm : m = r*n)
    (P : Bits m → Bits m) (x : Bits m) : Fin n → Int :=
  fun i => ringDot A hn hm (fun j => memberInt (P x j)) i % (q : Int)

theorem ringCompression_eq (A : PolyKey r n q) (hn : n > 0) (hq : q > 0)
    (hm : m = r*n) (P : Bits m → Bits m) (x : Bits m) :
    transformed (expand A hn hq hm) P x = ringCompression A hn hm P x := by
  funext i
  exact expand_dot A hn hq hm _ i

theorem ring_compression_reduction (A : PolyKey r n q) (hn : n > 0) (hq : q > 0)
    (hm : m = r*n) (P : Bits m → Bits m) (hi : ∀ a b, P a = P b → a = b)
    (x y : Bits m) (hne : x ≠ y) (he : ringCompression A hn hm P x = ringCompression A hn hm P y) :
    ringRelation A hn hm (difference (P x) (P y)) := by
  apply (expansion_relation A hn hq hm _).mp
  apply transformed_collision_relation _ P hi x y hne
  simpa only [ringCompression_eq A hn hq hm] using he

/-! Public polynomial keys are sampled uniformly and independently.
There are q^(n*r) possibilities, not q^(n*m) independent entries. -/
def keys (r n q : Nat) : List (PolyKey r n q) := matrices r n q

theorem keys_length (r n q : Nat) : (keys r n q).length = q^(n*r) :=
  matrices_length r n q

theorem keys_complete (A : PolyKey r n q) : A ∈ keys r n q := matrices_complete A
theorem keys_nd (r n q : Nat) : (keys r n q).Nodup := matrices_nd r n q

/-- Same framed, domain-separated byte hash as the dense candidate,
but with the structured public parameter. The dimensions must fit
both the PH-256 preprocessing block width and ring polynomial width. -/
def ringHash (p : Params n k q) (A : PolyKey r n q) (hn : n > 0)
    (hm : k*1024 = r*n) (x : List UInt8) : Digest n q :=
  p.hash (expand A hn p.qpos hm) x

abbrev RingByteFinder (r n q : Nat) :=
  PolyKey r n q → Option (List UInt8 × List UInt8)

def ringLift (p : Params n k q) (hn : n > 0) (hm : k*1024 = r*n)
    (find : RingByteFinder r n q) (A : PolyKey r n q) : Option (ZVec (k*1024)) :=
  (find A).bind (fun (a,b) => liftBytePair (expand A hn p.qpos hm) p.qpos p.w p.kpos p.fits p.qbits a b)

noncomputable def byteWin (p : Params n k q) (hn : n > 0) (hm : k*1024 = r*n)
    (find : RingByteFinder r n q) (A : PolyKey r n q) : Bool := by
  classical
  exact match find A with
  | none => false
  | some (a,b) => decide (a ≠ b ∧ ringHash p A hn hm a = ringHash p A hn hm b)

noncomputable def ringWin (hn : n > 0) (hm : k*1024 = r*n)
    (find : PolyKey r n q → Option (ZVec (k*1024))) (A : PolyKey r n q) : Bool := by
  classical
  exact match find A with
  | none => false
  | some z => decide (ringRelation A hn hm z)

theorem ring_lift_success (p : Params n k q) (hn : n > 0) (hm : k*1024 = r*n)
    (find : RingByteFinder r n q) (A : PolyKey r n q)
    (h : byteWin p hn hm find A = true) :
    ringWin hn hm (ringLift p hn hm find) A = true := by
  classical
  cases hf : find A with
  | none => simp [byteWin,hf] at h
  | some pair =>
    rcases pair with ⟨a,b⟩
    simp [byteWin,hf,ringHash,Params.hash] at h
    have hh := @of_decide_eq_true _ _ h
    obtain ⟨z,hz,hv⟩ := liftBytePair_complete (expand A hn p.qpos hm) p.qpos p.w p.kpos p.fits p.qbits a b hh.1 hh.2
    have hr := (expansion_relation A hn p.qpos hm z).mp hv
    simp [ringWin,ringLift,hf,hz,hr]

/-- Exact same-key success-count reduction over independently uniform
ring parameters. It does not imply Ring-SIS hardness follows from
dense SIS hardness. -/
theorem ring_bytes_uniform_reduction (p : Params n k q) (hn : n > 0)
    (hm : k*1024 = r*n) (find : RingByteFinder r n q) :
    (keys r n q).countP (byteWin p hn hm find) ≤
      (keys r n q).countP (ringWin hn hm (ringLift p hn hm find)) :=
  PheroHash.Security.PH256Cut.countP_mono _ _ _ (fun A _ => ring_lift_success p hn hm find A)

end PheroHash.Research.ParameterizedRing
