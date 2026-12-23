import PheroHash.Security.PH256CapacityEncoder

/-! Exact collision query for two arbitrary, distinct first-block
states on declared slices, with no fixed zero anchor. The output
constraint is equality of all 512 capacity bits (not the rate).
A checked UNSAT certificate proves separation over those slices,
and if they are identical gives injectivity on that slice. -/
namespace PheroHash.Security.PH256CapacityPair
open PheroHash.Encoder
open PheroHash.Security.CnfWitness
open PheroHash.Security.PH256React
open PheroHash.Security.PH256CnfWitness
open PheroHash.Security.PH256Exact
open PheroHash.Security.PH256ProjectionWitness
open PheroHash.Security.PH256ProjectionEncoder
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256CapacityEncoder
open PheroHash.Security.PH256Transcript
open PheroHash.Security.PH256LinearWitness
open PheroHash.General

def capSym (s : Sym) : Sym := (Array.range 512).map fun i => s[i+512]!

theorem capSym_get (s : Sym) (j : Nat) (hj : j < 512) :
    (capSym s)[j]! = s[j+512]! := by
  rw [getElem!_pos _ _ (by simpa [capSym] using hj)]
  simp [capSym]

theorem capSym_valid (f : Cnf) (s : Sym) (hs : s.size = 1024)
    (hv : symBounded f s) (i : Nat) (hi : i < 512) :
    validLit f.vars (capSym s)[i]! := by
  rw [capSym_get _ _ hi]
  exact array_valid_at f s hv _ (by omega)

theorem capSym_equal (v : Assignment) (s t : Sym) (x y : S)
    (hs : represents v s x) (ht : represents v t y)
    (hc : PH256.capacity x = PH256.capacity y) :
    ∀ i < 512, litValue v (capSym s)[i]! = litValue v (capSym t)[i]! := by
  intro i hi
  rw [capSym_get _ _ hi,capSym_get _ _ hi,
    rep_index v s x hs _ (by omega),rep_index v t y ht _ (by omega)]
  exact cap_eq_stateBit x y hc _ (by omega) (by omega)

theorem fixedIndices_mem (lo hi i : Nat) (h : i ∈ fixedIndices lo hi) :
    i < 1024 ∧ (i < lo ∨ hi ≤ i) := by
  simpa [fixedIndices,List.mem_filter,List.mem_range,Bool.or_eq_true_iff] using h

theorem pinSlice (f : Cnf) (v : Assignment) (a : Sym) (x : S) (lo hi : Nat)
    (hb : bounded f) (hs : satisfied f v) (hv : symBounded f a) (hr : represents v a x)
    (hx : slice lo hi x) :
    Nonempty (UnitWitness f v ((pinIndices a (fun _ => false) (fixedIndices lo hi)).run f).2) :=
  pinIndices_witness f v a (fun _ => false) (fixedIndices lo hi) hb hs
    (fun i h => array_valid_at f a hv i (by rw [hr.1]; exact (fixedIndices_mem lo hi i h).1))
    (fun i h => (rep_index v a x hr i (fixedIndices_mem lo hi i h).1).trans
      (hx i (fixedIndices_mem lo hi i h).1 (fixedIndices_mem lo hi i h).2))

def bodyWith (eval : Sym → Build Sym) (a b : Sym) (lo1 hi1 lo2 hi2 : Nat) : Build Unit := fun f =>
  let p := (pinIndices a (fun _ => false) (fixedIndices lo1 hi1)).run f
  let q := (pinIndices b (fun _ => false) (fixedIndices lo2 hi2)).run p.2
  let d := (distinctStates a b).run q.2
  let x := (eval a).run d.2
  let y := (eval b).run x.2
  (equalPrefix (capSym x.1) (capSym y.1) 512).run y.2

def queryWith (eval : Sym → Build Sym) (lo1 hi1 lo2 hi2 : Nat) : Build Unit := fun f =>
  let a := (freshN 1024).run f
  let b := (freshN 1024).run a.2
  (bodyWith eval a.1 b.1 lo1 hi1 lo2 hi2).run b.2

def formulaWith (eval : Sym → Build Sym) (lo1 hi1 lo2 hi2 : Nat) : Std.Sat.CNF Nat :=
  toCNF ((queryWith eval lo1 hi1 lo2 hi2).run {}).2

def query (lo1 hi1 lo2 hi2 n : Nat) : Build Unit :=
  queryWith (fun s => exactPrefix 0 s n) lo1 hi1 lo2 hi2

def build (lo1 hi1 lo2 hi2 n : Nat) : Cnf := ((query lo1 hi1 lo2 hi2 n).run {}).2
def formula (lo1 hi1 lo2 hi2 n : Nat) : Std.Sat.CNF Nat := toCNF (build lo1 hi1 lo2 hi2 n)
def cnfText (lo1 hi1 lo2 hi2 n : Nat) : String := dimacs (build lo1 hi1 lo2 hi2 n)

/-- Lift a witnessed unit step, preserving representations of both
input symbols without assuming anything about newly allocated gates. -/
theorem unitPreserves (f g : Cnf) (v : Assignment) (u : UnitWitness f v g)
    (s : Sym) (x : S) (hv : symBounded f s) (hr : represents v s x) :
    symBounded g s ∧ represents u.w s x :=
  ⟨symBounded_mono f g s u.monotone hv,represents_agreeThrough f v u.w s x hv hr u.agreement⟩

theorem body_witnessWith (eval : Sym → Build Sym) (sem : S → S)
    (heval : ∀ f v s x, bounded f → satisfied f v → symBounded f s → represents v s x →
      Nonempty (SymWitness f v ((eval s).run f) (sem x)))
    (f : Cnf) (v : Assignment) (a b : Sym) (x y : S)
    (lo1 hi1 lo2 hi2 : Nat)
    (hb : bounded f) (hs : satisfied f v)
    (hva : symBounded f a) (hvb : symBounded f b)
    (hra : represents v a x) (hrb : represents v b y)
    (hx : slice lo1 hi1 x) (hy : slice lo2 hi2 y) (hne : x ≠ y)
    (hc : PH256.capacity (sem x) = PH256.capacity (sem y)) :
    Nonempty (UnitWitness f v ((bodyWith eval a b lo1 hi1 lo2 hi2).run f).2) := by
  obtain ⟨p⟩ := pinSlice f v a x lo1 hi1 hb hs hva hra hx
  let f1 := ((pinIndices a (fun _ => false) (fixedIndices lo1 hi1)).run f).2
  obtain ⟨hav1,har1⟩ := unitPreserves f f1 v p a x hva hra
  obtain ⟨hbv1,hbr1⟩ := unitPreserves f f1 v p b y hvb hrb
  obtain ⟨q⟩ := pinSlice f1 p.w b y lo2 hi2 p.bounds p.sat hbv1 hbr1 hy
  let f2 := ((pinIndices b (fun _ => false) (fixedIndices lo2 hi2)).run f1).2
  obtain ⟨hav2,har2⟩ := unitPreserves f1 f2 p.w q a x hav1 har1
  obtain ⟨hbv2,hbr2⟩ := unitPreserves f1 f2 p.w q b y hbv1 hbr1
  obtain ⟨d⟩ := distinctStates_witness f2 q.w a b x y q.bounds q.sat hav2 hbv2 har2 hbr2 hne
  let f3 := ((distinctStates a b).run f2).2
  obtain ⟨hav3,har3⟩ := unitPreserves f2 f3 q.w d a x hav2 har2
  obtain ⟨hbv3,hbr3⟩ := unitPreserves f2 f3 q.w d b y hbv2 hbr2
  obtain ⟨ex⟩ := heval f3 d.w a x d.bounds d.sat hav3 har3
  let o1 := (eval a).run f3
  have hbv4 := symBounded_mono f3 o1.2 b ex.monotone hbv3
  have hbr4 := represents_agreeThrough f3 d.w ex.w b y hbv3 hbr3 ex.agreement
  obtain ⟨ey⟩ := heval o1.2 ex.w b y ex.bounds ex.sat hbv4 hbr4
  let o2 := (eval b).run o1.2
  have hoxv := symBounded_mono o1.2 o2.2 o1.1 ey.monotone ex.symBound
  have hoxr := represents_agreeThrough o1.2 ex.w ey.w o1.1 _ ex.symBound ex.repr ey.agreement
  obtain ⟨e⟩ := equalPrefix_witness o2.2 ey.w (capSym o1.1) (capSym o2.1) 512
    ey.bounds ey.sat
    (fun i hi => capSym_valid o2.2 o1.1 hoxr.1 hoxv i hi)
    (fun i hi => capSym_valid o2.2 o2.1 ey.repr.1 ey.symBound i hi)
    (capSym_equal _ _ _ _ _ hoxr ey.repr hc)
  exact ⟨unitJoin f f1 _ v p (unitJoin f1 f2 _ p.w q
    (unitJoin f2 f3 _ q.w d
      (unitJoin f3 o1.2 _ d.w ⟨ex.w,ex.monotone,ex.agreement,ex.bounds,ex.sat⟩
        (unitJoin o1.2 o2.2 _ ex.w ⟨ey.w,ey.monotone,ey.agreement,ey.bounds,ey.sat⟩ e))))⟩

theorem pair_formula_satWith (eval : Sym → Build Sym) (sem : S → S)
    (heval : ∀ f v s x, bounded f → satisfied f v → symBounded f s → represents v s x →
      Nonempty (SymWitness f v ((eval s).run f) (sem x)))
    (lo1 hi1 lo2 hi2 : Nat) (x y : S)
    (hx : slice lo1 hi1 x) (hy : slice lo2 hi2 y) (hne : x ≠ y)
    (hc : PH256.capacity (sem x) = PH256.capacity (sem y)) :
    ∃ v, Std.Sat.CNF.Sat v (formulaWith eval lo1 hi1 lo2 hi2) := by
  let f : Cnf := {}
  let v : Assignment := fun _ => false
  have hb : bounded f := by simp [bounded,f]
  have hs : satisfied f v := by simp [satisfied,f]
  obtain ⟨vx,_,hbx,hsx,hvx,hrx⟩ := initial_witness f v x hb hs
  let a := (freshN 1024).run f
  obtain ⟨vy,ha,hby,hsy,hvy,hry⟩ := initial_witness a.2 vx y hbx hsx
  let b := (freshN 1024).run a.2
  have hm : a.2.vars ≤ b.2.vars := by change a.2.vars ≤ ((freshN 1024).run a.2).2.vars; rw [freshN_vars a.2 1024]; exact Nat.le_add_right _ _
  have hvx' := symBounded_mono a.2 b.2 a.1 hm hvx
  have hrx' := represents_agreeThrough a.2 vx vy a.1 x hvx hrx ha
  obtain ⟨p⟩ := body_witnessWith eval sem heval b.2 vy a.1 b.1 x y lo1 hi1 lo2 hi2
    hby hsy hvx' hvy hrx' hry hx hy hne hc
  exact ⟨satAssignment p.w,witness_toCNF _ _ p.bounds p.sat⟩

theorem pair_formula_sat (lo1 hi1 lo2 hi2 n : Nat) (x y : S)
    (hx : slice lo1 hi1 x) (hy : slice lo2 hi2 y) (hne : x ≠ y)
    (hc : PH256.capacity (runPrefix 0 n x) = PH256.capacity (runPrefix 0 n y)) :
    ∃ v, Std.Sat.CNF.Sat v (formula lo1 hi1 lo2 hi2 n) :=
  pair_formula_satWith (fun s => exactPrefix 0 s n) (runPrefix 0 n)
    (fun f v s x => exactPrefix_witness f v s x 0 n) lo1 hi1 lo2 hi2 x y hx hy hne hc

/-- A checked proof certifies arbitrary-pair separation, not just the
zero anchor. No claim of an unpinned full-rate certificate is made. -/
theorem pair_certificate (lo1 hi1 lo2 hi2 n : Nat) (cert : String)
    (hc : Std.Tactic.BVDecide.Reflect.verifyCert (formula lo1 hi1 lo2 hi2 n) cert = true)
    (x y : S) (hx : slice lo1 hi1 x) (hy : slice lo2 hi2 y)
    (he : PH256.capacity (runPrefix 0 n x) = PH256.capacity (runPrefix 0 n y)) : x = y := by
  by_cases h : x = y
  · exact h
  · obtain ⟨v,hv⟩ := pair_formula_sat lo1 hi1 lo2 hi2 n x y hx hy h he
    have hu := Std.Tactic.BVDecide.Reflect.verifyCert_correct _ _ hc v
    change Std.Sat.CNF.eval v (formula lo1 hi1 lo2 hi2 n) = true at hv
    rw [hu] at hv
    exact False.elim (Bool.noConfusion hv)

theorem actual_pair_certificate (lo1 hi1 lo2 hi2 : Nat) (cert : String)
    (hc : Std.Tactic.BVDecide.Reflect.verifyCert (formula lo1 hi1 lo2 hi2 44) cert = true)
    (x y : S) (hx : slice lo1 hi1 x) (hy : slice lo2 hi2 y)
    (he : PH256.capacity (PH256.permutation x) = PH256.capacity (PH256.permutation y)) : x = y :=
  pair_certificate lo1 hi1 lo2 hi2 44 cert hc x y hx hy (by simpa only [prefix_full] using he)

end PheroHash.Security.PH256CapacityPair
