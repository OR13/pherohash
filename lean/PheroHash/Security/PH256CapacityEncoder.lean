import PheroHash.Security.PH256ProjectionWitness
import PheroHash.Security.PH256CapacitySupport
import PheroHash.Security.PH256CachedPrefix

/-! Exact CNF for the anchored first-block capacity map: a nonzero
rate input in a declared coordinate slice, all other bits fixed to
zero, reaching the same capacity as the zero input. A checked UNSAT
certificate rules out this attack only on that specific slice and
round count, not arbitrary capacity collisions or hash attacks. -/
namespace PheroHash.Security.PH256CapacityEncoder
open PheroHash.Encoder
open PheroHash.Security.CnfWitness
open PheroHash.Security.PH256React
open PheroHash.Security.PH256CnfWitness
open PheroHash.Security.PH256Exact
open PheroHash.Security.PH256ProjectionWitness
open PheroHash.Security.PH256ProjectionEncoder
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256Transcript
open PheroHash.General
open PheroHash.General.PH256

def stateBit (s : S) (i : Nat) : Bool :=
    s (Fin.ofNat 16 (i/64)) (indexCell (Fin.ofNat 64 (i%64)))

/-- Constant target computed with the already verified finite table
semantics, avoiding expansion of nested function-valued rounds. -/
@[noinline] def zeroTarget (n : Nat) : S :=
  unpackTable (PH256CachedPrefix.cachedPrefix n (packTable PH256.initial))

theorem zeroTarget_eq (n : Nat) : zeroTarget n = runPrefix 0 n PH256.initial := by
  simp only [zeroTarget,PH256CachedPrefix.cachedPrefix_eq,unpack_pack]

@[noinline] def zeroTargetBits (n : Nat) : Array Bool :=
  let a := PH256CachedPrefix.cachedPrefix n (packTable PH256.initial)
  (Array.range 1024).map fun i =>
    unpackTable a (Fin.ofNat 16 (i/64)) (indexCell (Fin.ofNat 64 (i%64)))

theorem zeroTargetBits_get (n i : Nat) (hi : i < 1024) :
    (zeroTargetBits n)[i]! = stateBit (zeroTarget n) i := by
  rw [getElem!_pos _ _ (by simpa [zeroTargetBits] using hi)]
  simp [zeroTargetBits,stateBit,zeroTarget]

def pinLit (s : Sym) (value : Nat → Bool) (i : Nat) : Lit :=
  if value i then s[i]! else -s[i]!

def pinIndices (s : Sym) (value : Nat → Bool) (indices : List Nat) : Build Unit :=
  fun f => ((),{f with clauses := f.clauses ++ (indices.map fun i => #[pinLit s value i]).toArray})

theorem pinIndices_witness (f : Cnf) (v : Assignment) (s : Sym)
    (value : Nat → Bool) (indices : List Nat)
    (hb : bounded f) (hs : satisfied f v) (hv : ∀ i ∈ indices, validLit f.vars s[i]!)
    (he : ∀ i ∈ indices, litValue v s[i]! = value i) :
    Nonempty (UnitWitness f v ((pinIndices s value indices).run f).2) := by
  have hbound : ∀ c ∈ (indices.map fun i => #[pinLit s value i]).toArray.toList,
      ∀ l ∈ c.toList, validLit f.vars l := by
    intro c hc l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    have hl' : l = pinLit s value i := by simpa using hl
    subst l
    unfold pinLit
    cases h : value i
    · simpa [h,valid_neg] using hv i hi
    · simpa [h] using hv i hi
  have hsat : ∀ c ∈ (indices.map fun i => #[pinLit s value i]).toArray.toList, clauseSat v c := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    refine ⟨pinLit s value i,by simp,?_⟩
    unfold pinLit
    cases h : value i
    · simp only [Bool.false_eq_true,ite_false]
      rw [lit_neg _ _ (valid_nonzero _ _ (hv i hi)),he i hi,h]
      rfl
    · simpa [h] using he i hi
  have h := append_bounded_sat f v v f.vars _ (Nat.le_refl _) hb hs
    (agree_refl _ _) hbound hsat
  exact ⟨⟨v,Nat.le_refl _,agree_refl _ _,h.1,h.2⟩⟩

def fixedIndices (lo hi : Nat) : List Nat :=
  (List.range 1024).filter fun i => i < lo || hi ≤ i

def capacityIndices : List Nat := (List.range 512).map (·+512)

def slice (lo hi : Nat) (x : S) : Prop :=
  ∀ i < 1024, (i < lo ∨ hi ≤ i) → stateBit x i = false

def body (s : Sym) (lo hi n : Nat) : Build Unit := fun f =>
  let p := (pinIndices s (fun _ => false) (fixedIndices lo hi)).run f
  let a := (add s).run p.2
  let e := (exactPrefix 0 s n).run a.2
  let bits := zeroTargetBits n
  (pinIndices e.1 (fun i => bits[i]!) capacityIndices).run e.2

def query (lo hi n : Nat) : Build Unit := allocateQuery 1024 (fun s => body s lo hi n)
def build (lo hi n : Nat) : Cnf := ((query lo hi n).run {}).2
def formula (lo hi n : Nat) : Std.Sat.CNF Nat := toCNF (build lo hi n)
def cnfText (lo hi n : Nat) : String := dimacs (build lo hi n)

theorem capacityIndex_bound (i : Nat) (h : i ∈ capacityIndices) : 512 ≤ i ∧ i < 1024 := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have h' := List.mem_range.mp hj
  omega

theorem cap_eq_stateBit (s t : S) (h : PH256.capacity s = PH256.capacity t)
    (i : Nat) (hi : 512 ≤ i) (hj : i < 1024) : stateBit s i = stateBit t i := by
  apply partEq_capacity s t h
  unfold selected
  have he : ¬ (Fin.ofNat 16 (i/64) : Fin 16).val < 8 := by
    simp [Fin.val_ofNat,Nat.mod_eq_of_lt (show i/64 < 16 by omega)]
    omega
  simp [Fin.val_ofNat] at he ⊢
  omega

theorem body_witness (f : Cnf) (v : Assignment) (s : Sym) (x : S) (lo hi n : Nat)
    (hb : bounded f) (hs : satisfied f v) (hv : symBounded f s) (hr : represents v s x)
    (hx : slice lo hi x) (hne : x ≠ PH256.initial)
    (hc : PH256.capacity (runPrefix 0 n x) = PH256.capacity (runPrefix 0 n PH256.initial)) :
    Nonempty (UnitWitness f v ((body s lo hi n).run f).2) := by
  have hfix (i : Nat) (hi' : i ∈ fixedIndices lo hi) : i < 1024 ∧ (i < lo ∨ hi ≤ i) := by
    simpa [fixedIndices,List.mem_filter,List.mem_range,Bool.or_eq_true_iff] using hi'
  obtain ⟨p⟩ := pinIndices_witness f v s (fun _ => false) (fixedIndices lo hi) hb hs
    (fun i h => array_valid_at f s hv i (by rw [hr.1]; exact (hfix i h).1))
    (fun i h => (rep_index v s x hr i (hfix i h).1).trans (hx i (hfix i h).1 (hfix i h).2))
  let f1 := ((pinIndices s (fun _ => false) (fixedIndices lo hi)).run f).2
  have hv1 := symBounded_mono f f1 s p.monotone hv
  have hr1 := represents_agreeThrough f v p.w s x hv hr p.agreement
  obtain ⟨a⟩ := nonzeroAdd_witness f1 p.w s x p.bounds p.sat hv1 hr1 hne
  let f2 := ((add s).run f1).2
  have hv2 := symBounded_mono f1 f2 s a.monotone hv1
  have hr2 := represents_agreeThrough f1 p.w a.w s x hv1 hr1 a.agreement
  obtain ⟨e⟩ := exactPrefix_witness f2 a.w s x 0 n a.bounds a.sat hv2 hr2
  let out := (exactPrefix 0 s n).run f2
  obtain ⟨q⟩ := pinIndices_witness out.2 e.w out.1 (fun i => (zeroTargetBits n)[i]!) capacityIndices e.bounds e.sat
    (fun i h => array_valid_at out.2 out.1 e.symBound i (by rw [e.repr.1]; exact (capacityIndex_bound i h).2))
    (fun i h => by
      rw [rep_index e.w out.1 _ e.repr i (capacityIndex_bound i h).2]
      rw [zeroTargetBits_get n i (capacityIndex_bound i h).2,zeroTarget_eq]
      change stateBit (runPrefix 0 n x) i = stateBit (runPrefix 0 n PH256.initial) i
      exact cap_eq_stateBit _ _ hc i (capacityIndex_bound i h).1 (capacityIndex_bound i h).2)
  exact ⟨unitJoin f f1 _ v p (unitJoin f1 f2 _ p.w a
    (unitJoin f2 out.2 _ a.w ⟨e.w,e.monotone,e.agreement,e.bounds,e.sat⟩ q))⟩

theorem capacity_formula_sat (lo hi n : Nat) (x : S)
    (hx : slice lo hi x) (hne : x ≠ PH256.initial)
    (hc : PH256.capacity (runPrefix 0 n x) = PH256.capacity (runPrefix 0 n PH256.initial)) :
    ∃ v, Std.Sat.CNF.Sat v (formula lo hi n) := by
  let f : Cnf := {}
  let v : Assignment := fun _ => false
  have hb : bounded f := by simp [bounded,f]
  have hs : satisfied f v := by simp [satisfied,f]
  obtain ⟨w,_,hbound,hsat,hvalid,hrepr⟩ := initial_witness f v x hb hs
  let a := (freshN 1024).run f
  obtain ⟨p⟩ := body_witness a.2 w a.1 x lo hi n hbound hsat hvalid hrepr hx hne hc
  exact ⟨satAssignment p.w,witness_toCNF _ _ p.bounds p.sat⟩

theorem capacity_certificate (lo hi n : Nat) (cert : String)
    (hc : Std.Tactic.BVDecide.Reflect.verifyCert (formula lo hi n) cert = true)
    (x : S) (hx : slice lo hi x) (hne : x ≠ PH256.initial) :
    PH256.capacity (runPrefix 0 n x) ≠ PH256.capacity (runPrefix 0 n PH256.initial) := by
  intro h
  obtain ⟨v,hv⟩ := capacity_formula_sat lo hi n x hx hne h
  have hu := Std.Tactic.BVDecide.Reflect.verifyCert_correct _ _ hc v
  change Std.Sat.CNF.eval v (formula lo hi n) = true at hv
  rw [hu] at hv
  exact Bool.noConfusion hv

theorem prefix_range (n : Nat) (x : S) :
    runPrefix 0 n x = (List.range n).foldl
      (fun s r => PheroHash.General.round PH256.design r s) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runPrefix,Nat.zero_add,List.range_succ,List.foldl_append,ih]
    rfl

theorem prefix_full (x : S) : runPrefix 0 44 x = PH256.permutation x := by
  rw [prefix_range]
  rfl

/-- Use a checked 44-round certificate directly on the actual fixed
permutation, restricted to the stated zero-anchored input slice. -/
theorem actual_capacity_certificate (lo hi : Nat) (cert : String)
    (hc : Std.Tactic.BVDecide.Reflect.verifyCert (formula lo hi 44) cert = true)
    (x : S) (hx : slice lo hi x) (hne : x ≠ PH256.initial) :
    PH256.capacity (PH256.permutation x) ≠ PH256.capacity (PH256.permutation PH256.initial) := by
  have h := capacity_certificate lo hi 44 cert hc x hx hne
  simpa only [prefix_full] using h

theorem row6_slice (f : Row 8) : slice 384 448 (PH256CapacitySupport.row6 f) := by
  intro i hi h
  unfold stateBit PH256CapacitySupport.row6
  have hn : (Fin.ofNat 16 (i/64) : Fin 16) ≠ 6 := by
    intro he
    have hval := congrArg Fin.val he
    simp [Fin.val_ofNat,Nat.mod_eq_of_lt (show i/64 < 16 by omega)] at hval
    omega
  simp [hn]

/-- The full row-6 plane contains no other preimage of the zero
anchor's capacity whenever the corresponding CNF has a checked
UNSAT certificate. This is not injectivity between arbitrary pairs. -/
theorem row6_anchor_certificate (n : Nat) (cert : String)
    (hc : Std.Tactic.BVDecide.Reflect.verifyCert (formula 384 448 n) cert = true)
    (f : Row 8) (hne : f ≠ fun _ => false) :
    PH256.capacity (runPrefix 0 n (PH256CapacitySupport.row6 f)) ≠
      PH256.capacity (runPrefix 0 n PH256.initial) := by
  apply capacity_certificate 384 448 n cert hc _ (row6_slice f)
  intro h
  apply hne
  funext p
  have e := congrFun (congrFun h 6) p
  simpa [PH256CapacitySupport.row6,PH256.initial] using e

end PheroHash.Security.PH256CapacityEncoder
