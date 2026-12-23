import PheroHash.Security.PH256Folded
import PheroHash.Security.PH256Batched

/-! Constant-folded arbitrary-pair capacity query. Preserve the
original two 1024-bit model input blocks for independent validation;
fixed inputs additionally share the distinguished false literal in
the computation. The last-tail cut remains exact. -/
namespace PheroHash.Security.PH256FoldedPair
open PheroHash.Encoder
open PheroHash.Security.CnfWitness
open PheroHash.Security.PH256React
open PheroHash.Security.PH256CnfWitness
open PheroHash.Security.PH256ProjectionWitness
open PheroHash.Security.PH256ProjectionEncoder
open PheroHash.Security.PH256CapacityEncoder
open PheroHash.Security.PH256CapacityPair
open PheroHash.Security.PH256CapacityTail
open PheroHash.Security.PH256Folded
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256LinearWitness
open PheroHash.Security.PH256Batched
open PheroHash.General

def aliasSlice (c : Lit) (s : Sym) (lo hi : Nat) : Sym :=
  (Array.range 1024).map fun i => if lo ≤ i ∧ i < hi then s[i]! else c

theorem aliasSlice_get (c : Lit) (s : Sym) (lo hi i : Nat) (h : i < 1024) :
    (aliasSlice c s lo hi)[i]! = if lo ≤ i ∧ i < hi then s[i]! else c := by
  rw [getElem!_pos _ _ (by simpa [aliasSlice] using h)]
  simp [aliasSlice]

theorem aliasSlice_valid (c : Lit) (f : Cnf) (s : Sym) (lo hi : Nat)
    (hc : validLit f.vars c) (hs : s.size = 1024) (hv : symBounded f s) :
    symBounded f (aliasSlice c s lo hi) := by
  intro l hl
  obtain ⟨i,hmem,he⟩ := List.mem_iff_getElem.mp hl
  have hi' : i < 1024 := by simpa [aliasSlice] using hmem
  have e : (aliasSlice c s lo hi)[i]! = l := by
    rw [getElem!_pos _ _ (by simpa [aliasSlice] using hi')]
    exact he
  rw [aliasSlice_get _ _ _ _ _ hi'] at e
  rw [← e]
  split
  · exact array_valid_at f s hv i (by omega)
  · exact hc

theorem aliasSlice_rep (c : Lit) (v : Assignment) (s : Sym) (x : S) (lo hi : Nat)
    (hz : litValue v c = false) (hr : represents v s x) (hx : slice lo hi x) :
    represents v (aliasSlice c s lo hi) x := by
  refine ⟨by simp [aliasSlice],?_⟩
  intro j p
  let i := j.val*64+(cellIndex p).val
  have hi' : i < 1024 := by dsimp [i]; omega
  change litValue v (aliasSlice c s lo hi)[i]! = _
  rw [aliasSlice_get _ _ _ _ _ hi']
  split
  · exact hr.2 j p
  · rename_i h
    rw [hz]
    have he := hx i hi' (by omega)
    rw [stateBit_coordinate] at he
    exact he.symm

theorem unitConst (f g : Cnf) (v : Assignment) (u : UnitWitness f v g) (c : Lit)
    (hc : validLit f.vars c) (hz : litValue v c = false) :
    validLit g.vars c ∧ litValue u.w c = false :=
  ⟨valid_mono _ _ u.monotone _ hc,(lit_agreeThrough _ _ _ _ u.agreement hc).trans hz⟩

def body (c : Lit) (a b : Sym) (lo1 hi1 lo2 hi2 n : Nat) : Build Unit := fun f =>
  let p := (pinIndices a (fun _ => false) (fixedIndices lo1 hi1)).run f
  let q := (pinIndices b (fun _ => false) (fixedIndices lo2 hi2)).run p.2
  let d := (distinctStates a b).run q.2
  let x := (foldedCut c n (aliasSlice c a lo1 hi1)).run d.2
  let y := (foldedCut c n (aliasSlice c b lo2 hi2)).run x.2
  (equalPrefix (capSym x.1) (capSym y.1) 512).run y.2

def query (lo1 hi1 lo2 hi2 n : Nat) : Build Unit := fun f =>
  let a := (freshN 1024).run f
  let b := (freshN 1024).run a.2
  let c := fresh.run b.2
  let p := (add #[-c.1]).run c.2
  (body c.1 a.1 b.1 lo1 hi1 lo2 hi2 n).run p.2

theorem query_shape (lo1 hi1 lo2 hi2 n : Nat) (f : Cnf) :
    (query lo1 hi1 lo2 hi2 n).run f =
      let a := (freshN 1024).run f
      let b := (freshN 1024).run a.2
      let c := fresh.run b.2
      let p := (add #[-c.1]).run c.2
      (body c.1 a.1 b.1 lo1 hi1 lo2 hi2 n).run p.2 := rfl

def build (lo1 hi1 lo2 hi2 n : Nat) : Cnf := ((query lo1 hi1 lo2 hi2 n).run {}).2
def formula (lo1 hi1 lo2 hi2 n : Nat) : Std.Sat.CNF Nat := toCNF (build lo1 hi1 lo2 hi2 n)
def cnfText (lo1 hi1 lo2 hi2 n : Nat) : String := dimacs (build lo1 hi1 lo2 hi2 n)

theorem body_witness (c : Lit) (f : Cnf) (v : Assignment) (a b : Sym) (x y : S)
    (lo1 hi1 lo2 hi2 n : Nat)
    (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c) (hz : litValue v c = false)
    (hva : symBounded f a) (hvb : symBounded f b)
    (hra : represents v a x) (hrb : represents v b y)
    (hx : slice lo1 hi1 x) (hy : slice lo2 hi2 y) (hne : x ≠ y)
    (he : PH256.capacity (lastCut n x) = PH256.capacity (lastCut n y)) :
    Nonempty (UnitWitness f v ((body c a b lo1 hi1 lo2 hi2 n).run f).2) := by
  obtain ⟨p⟩ := pinSlice f v a x lo1 hi1 hb hs hva hra hx
  let f1 := ((pinIndices a (fun _ => false) (fixedIndices lo1 hi1)).run f).2
  obtain ⟨hav1,har1⟩ := unitPreserves f f1 v p a x hva hra
  obtain ⟨hbv1,hbr1⟩ := unitPreserves f f1 v p b y hvb hrb
  obtain ⟨hc1,hz1⟩ := unitConst f f1 v p c hc hz
  obtain ⟨q⟩ := pinSlice f1 p.w b y lo2 hi2 p.bounds p.sat hbv1 hbr1 hy
  let f2 := ((pinIndices b (fun _ => false) (fixedIndices lo2 hi2)).run f1).2
  obtain ⟨hav2,har2⟩ := unitPreserves f1 f2 p.w q a x hav1 har1
  obtain ⟨hbv2,hbr2⟩ := unitPreserves f1 f2 p.w q b y hbv1 hbr1
  obtain ⟨hc2,hz2⟩ := unitConst f1 f2 p.w q c hc1 hz1
  obtain ⟨d⟩ := distinctStates_witness f2 q.w a b x y q.bounds q.sat hav2 hbv2 har2 hbr2 hne
  let f3 := ((distinctStates a b).run f2).2
  obtain ⟨hav3,har3⟩ := unitPreserves f2 f3 q.w d a x hav2 har2
  obtain ⟨hbv3,hbr3⟩ := unitPreserves f2 f3 q.w d b y hbv2 hbr2
  obtain ⟨hc3,hz3⟩ := unitConst f2 f3 q.w d c hc2 hz2
  let aa := aliasSlice c a lo1 hi1
  let bb := aliasSlice c b lo2 hi2
  have hava := aliasSlice_valid c f3 a lo1 hi1 hc3 har3.1 hav3
  have hara := aliasSlice_rep c d.w a x lo1 hi1 hz3 har3 hx
  have hbvb := aliasSlice_valid c f3 b lo2 hi2 hc3 hbr3.1 hbv3
  have hbrb := aliasSlice_rep c d.w b y lo2 hi2 hz3 hbr3 hy
  obtain ⟨ex⟩ := foldedCut_witness c n f3 d.w aa x d.bounds d.sat hc3 hz3 hava hara
  let o1 := (foldedCut c n aa).run f3
  have hbv4 := symBounded_mono f3 o1.2 bb ex.monotone hbvb
  have hbr4 := represents_agreeThrough f3 d.w ex.w bb y hbvb hbrb ex.agreement
  obtain ⟨hc4,hz4⟩ := const_preserved c f3 d.w o1 _ ex hc3 hz3
  obtain ⟨ey⟩ := foldedCut_witness c n o1.2 ex.w bb y ex.bounds ex.sat hc4 hz4 hbv4 hbr4
  let o2 := (foldedCut c n bb).run o1.2
  have hoxv := symBounded_mono o1.2 o2.2 o1.1 ey.monotone ex.symBound
  have hoxr := represents_agreeThrough o1.2 ex.w ey.w o1.1 _ ex.symBound ex.repr ey.agreement
  obtain ⟨e⟩ := equalPrefix_witness o2.2 ey.w (capSym o1.1) (capSym o2.1) 512
    ey.bounds ey.sat
    (fun i hi => capSym_valid o2.2 o1.1 hoxr.1 hoxv i hi)
    (fun i hi => capSym_valid o2.2 o2.1 ey.repr.1 ey.symBound i hi)
    (capSym_equal _ _ _ _ _ hoxr ey.repr he)
  exact ⟨unitJoin f f1 _ v p (unitJoin f1 f2 _ p.w q
    (unitJoin f2 f3 _ q.w d
      (unitJoin f3 o1.2 _ d.w ⟨ex.w,ex.monotone,ex.agreement,ex.bounds,ex.sat⟩
        (unitJoin o1.2 o2.2 _ ex.w ⟨ey.w,ey.monotone,ey.agreement,ey.bounds,ey.sat⟩ e))))⟩

theorem folded_formula_sat (lo1 hi1 lo2 hi2 n : Nat) (hn : n > 0) (x y : S)
    (hx : slice lo1 hi1 x) (hy : slice lo2 hi2 y) (hne : x ≠ y)
    (he : PH256.capacity (runPrefix 0 n x) = PH256.capacity (runPrefix 0 n y)) :
    ∃ v, Std.Sat.CNF.Sat v (formula lo1 hi1 lo2 hi2 n) := by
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
  let c := fresh.run b.2
  let w := setFresh vy b.2.vars false
  obtain ⟨ha2,hcb,hcs,hcv,hcz⟩ := fresh_preserves b.2 vy false hby hsy
  have hm2 : b.2.vars ≤ c.2.vars := by rw [show c = _ from fresh_shape b.2]; simp
  have hcv2 : validLit c.2.vars c.1 := hcv
  have hcz2 : litValue w c.1 = false := hcz
  have hnegBound : ∀ l ∈ (#[-c.1] : Clause).toList, validLit c.2.vars l := by
    intro l hl
    have he' : l = -c.1 := by simpa using hl
    subst l
    exact (valid_neg _ _).mpr hcv2
  have hnegSat : clauseSat w #[-c.1] := by
    refine ⟨-c.1,by simp,?_⟩
    rw [lit_neg _ _ (valid_nonzero _ _ hcv2),hcz2]
    rfl
  have hp := add_preserves c.2 w #[-c.1] hcb hcs hnegBound hnegSat
  let z := ((add #[-c.1]).run c.2).2
  have hm3 : c.2.vars = z.vars := rfl
  have hvx'' := symBounded_mono b.2 z a.1 (by rw [← hm3]; exact hm2) hvx'
  have hvy' := symBounded_mono b.2 z b.1 (by rw [← hm3]; exact hm2) hvy
  have hrx'' := represents_agreeThrough b.2 vy w a.1 x hvx' hrx' ha2
  have hry' := represents_agreeThrough b.2 vy w b.1 y hvy hry ha2
  have hcv' : validLit z.vars c.1 := by rw [← hm3]; exact hcv2
  obtain ⟨p⟩ := body_witness c.1 z w a.1 b.1 x y lo1 hi1 lo2 hi2 n
    hp.1 hp.2 hcv' hcz2 hvx'' hvy' hrx'' hry' hx hy hne ((lastCut_equiv n hn x y).mp he)
  have result := witness_toCNF _ _ p.bounds p.sat
  refine ⟨satAssignment p.w,?_⟩
  unfold formula build
  rw [query_shape]
  dsimp only
  exact result

theorem folded_certificate (lo1 hi1 lo2 hi2 n : Nat) (hn : n > 0) (cert : String)
    (hc : Std.Tactic.BVDecide.Reflect.verifyCert (formula lo1 hi1 lo2 hi2 n) cert = true)
    (x y : S) (hx : slice lo1 hi1 x) (hy : slice lo2 hi2 y)
    (he : PH256.capacity (runPrefix 0 n x) = PH256.capacity (runPrefix 0 n y)) : x = y := by
  by_cases h : x = y
  · exact h
  · obtain ⟨v,hv⟩ := folded_formula_sat lo1 hi1 lo2 hi2 n hn x y hx hy h he
    have hu := Std.Tactic.BVDecide.Reflect.verifyCert_correct _ _ hc v
    change Std.Sat.CNF.eval v (formula lo1 hi1 lo2 hi2 n) = true at hv
    rw [hu] at hv
    exact False.elim (Bool.noConfusion hv)

end PheroHash.Security.PH256FoldedPair
