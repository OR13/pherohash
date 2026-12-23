import PheroHash.Security.PH256FoldedPair

/-! Exact capacity differential query with an arbitrary base on a
declared rate slice and its companion obtained by flipping a
specified set of physical state bits. Both computations reuse the same
base variables; each changed bit is a signed alias.
No independence or fixed anchor is assumed. -/
namespace PheroHash.Security.PH256FoldedDiff
open PheroHash.Encoder
open PheroHash.Security.CnfWitness
open PheroHash.Security.PH256React
open PheroHash.Security.PH256CnfWitness
open PheroHash.Security.PH256LinearWitness
open PheroHash.Security.PH256ProjectionWitness
open PheroHash.Security.PH256ProjectionEncoder
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256Hunt
open PheroHash.Security.PH256CapacityEncoder
open PheroHash.Security.PH256CapacityPair
open PheroHash.Security.PH256CapacityTail
open PheroHash.Security.PH256Folded
open PheroHash.Security.PH256FoldedPair
open PheroHash.General

namespace Mask

def flipState (bits : List Nat) (s : S) : S :=
  fun j p => s j p ^^ (bits.contains (j.val*64+(cellIndex p).val))

def flipSym (bits : List Nat) (s : Sym) : Sym :=
  (Array.range 1024).map fun i => if bits.contains i = true then -s[i]! else s[i]!

theorem flipSym_get (bits : List Nat) (s : Sym) (i : Nat) (hi : i < 1024) :
    (flipSym bits s)[i]! = if bits.contains i = true then -s[i]! else s[i]! := by
  rw [getElem!_pos _ _ (by simpa [flipSym] using hi)]
  simp [flipSym]

theorem flipSym_valid (bits : List Nat) (f : Cnf) (s : Sym) (hs : s.size = 1024) (hv : symBounded f s) :
    symBounded f (flipSym bits s) := by
  intro l hl
  obtain ⟨i,hmem,he⟩ := List.mem_iff_getElem.mp hl
  have hi : i < 1024 := by simpa [flipSym] using hmem
  have e : (flipSym bits s)[i]! = l := by
    rw [getElem!_pos _ _ (by simpa [flipSym] using hi)]
    exact he
  rw [flipSym_get _ _ _ hi] at e
  rw [← e]
  have h := array_valid_at f s hv i (by omega)
  split
  · exact (valid_neg _ _).mpr h
  · exact h

theorem flipSym_rep (bits : List Nat) (f : Cnf) (v : Assignment) (s : Sym) (x : S)
    (hv : symBounded f s) (hr : represents v s x) :
    represents v (flipSym bits s) (flipState bits x) := by
  refine ⟨by simp [flipSym],?_⟩
  intro j p
  let i := j.val*64+(cellIndex p).val
  have hi : i < 1024 := by dsimp [i]; omega
  change litValue v (flipSym bits s)[i]! = (x j p ^^ bits.contains i)
  rw [flipSym_get _ _ _ hi]
  by_cases h : bits.contains i = true
  · rw [ite_eq_left h,lit_neg _ _ (valid_nonzero _ _ (array_valid_at f s hv i (by rw [hr.1]; exact hi))),
      hr.2 j p]
    change (! (x j p)) = (x j p ^^ bits.contains i)
    rw [h]
    cases x j p <;> rfl
  · rw [ite_eq_right h]
    change litValue v s[i]! = (x j p ^^ bits.contains i)
    have he : bits.contains i = false := by cases e : bits.contains i <;> simp_all
    rw [he,hr.2 j p]
    exact (Bool.xor_false _).symm

def body (c : Lit) (a : Sym) (lo hi : Nat) (bits : List Nat) (n : Nat) : Build Unit := fun f =>
  let p := (pinIndices a (fun _ => false) (fixedIndices lo hi)).run f
  let aa := aliasSlice c a lo hi
  let bb := flipSym bits aa
  let x := (foldedCut c n aa).run p.2
  let y := (foldedCut c n bb).run x.2
  (equalPrefix (capSym x.1) (capSym y.1) 512).run y.2

def query (lo hi : Nat) (bits : List Nat) (n : Nat) : Build Unit := fun f =>
  let a := (freshN 1024).run f
  let c := fresh.run a.2
  let p := (add #[-c.1]).run c.2
  (body c.1 a.1 lo hi bits n).run p.2

theorem query_shape (lo hi : Nat) (bits : List Nat) (n : Nat) (f : Cnf) :
    (query lo hi bits n).run f =
      let a := (freshN 1024).run f
      let c := fresh.run a.2
      let p := (add #[-c.1]).run c.2
      (body c.1 a.1 lo hi bits n).run p.2 := rfl

def build (lo hi : Nat) (bits : List Nat) (n : Nat) : Cnf := ((query lo hi bits n).run {}).2
def formula (lo hi : Nat) (bits : List Nat) (n : Nat) : Std.Sat.CNF Nat := toCNF (build lo hi bits n)
def cnfText (lo hi : Nat) (bits : List Nat) (n : Nat) : String := dimacs (build lo hi bits n)

theorem body_witness (c : Lit) (f : Cnf) (v : Assignment) (a : Sym) (x : S)
    (lo hi : Nat) (bits : List Nat) (n : Nat)
    (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c) (hz : litValue v c = false)
    (hv : symBounded f a) (hr : represents v a x) (hx : slice lo hi x)
    (he : PH256.capacity (lastCut n x) = PH256.capacity (lastCut n (flipState bits x))) :
    Nonempty (UnitWitness f v ((body c a lo hi bits n).run f).2) := by
  obtain ⟨p⟩ := pinSlice f v a x lo hi hb hs hv hr hx
  let f1 := ((pinIndices a (fun _ => false) (fixedIndices lo hi)).run f).2
  obtain ⟨hv1,hr1⟩ := unitPreserves f f1 v p a x hv hr
  obtain ⟨hc1,hz1⟩ := unitConst f f1 v p c hc hz
  let aa := aliasSlice c a lo hi
  let bb := flipSym bits aa
  have hva := aliasSlice_valid c f1 a lo hi hc1 hr1.1 hv1
  have hra := aliasSlice_rep c p.w a x lo hi hz1 hr1 hx
  have hvb := flipSym_valid bits f1 aa hra.1 hva
  have hrb := flipSym_rep bits f1 p.w aa x hva hra
  obtain ⟨ex⟩ := foldedCut_witness c n f1 p.w aa x p.bounds p.sat hc1 hz1 hva hra
  let o1 := (foldedCut c n aa).run f1
  have hvb' := symBounded_mono f1 o1.2 bb ex.monotone hvb
  have hrb' := represents_agreeThrough f1 p.w ex.w bb _ hvb hrb ex.agreement
  obtain ⟨hc2,hz2⟩ := const_preserved c f1 p.w o1 _ ex hc1 hz1
  obtain ⟨ey⟩ := foldedCut_witness c n o1.2 ex.w bb _ ex.bounds ex.sat hc2 hz2 hvb' hrb'
  let o2 := (foldedCut c n bb).run o1.2
  have hoxv := symBounded_mono o1.2 o2.2 o1.1 ey.monotone ex.symBound
  have hoxr := represents_agreeThrough o1.2 ex.w ey.w o1.1 _ ex.symBound ex.repr ey.agreement
  obtain ⟨e⟩ := equalPrefix_witness o2.2 ey.w (capSym o1.1) (capSym o2.1) 512
    ey.bounds ey.sat (fun i hi => capSym_valid o2.2 o1.1 hoxr.1 hoxv i hi)
    (fun i hi => capSym_valid o2.2 o2.1 ey.repr.1 ey.symBound i hi)
    (capSym_equal _ _ _ _ _ hoxr ey.repr he)
  exact ⟨unitJoin f f1 _ v p
    (unitJoin f1 o1.2 _ p.w ⟨ex.w,ex.monotone,ex.agreement,ex.bounds,ex.sat⟩
      (unitJoin o1.2 o2.2 _ ex.w ⟨ey.w,ey.monotone,ey.agreement,ey.bounds,ey.sat⟩ e))⟩

theorem diff_formula_sat (lo hi : Nat) (bits : List Nat) (n : Nat) (hn : n > 0) (x : S)
    (hx : slice lo hi x)
    (he : PH256.capacity (runPrefix 0 n x) = PH256.capacity (runPrefix 0 n (flipState bits x))) :
    ∃ v, Std.Sat.CNF.Sat v (formula lo hi bits n) := by
  let f : Cnf := {}
  let v : Assignment := fun _ => false
  have hb : bounded f := by simp [bounded,f]
  have hs : satisfied f v := by simp [satisfied,f]
  obtain ⟨vx,_,hbx,hsx,hvx,hrx⟩ := initial_witness f v x hb hs
  let a := (freshN 1024).run f
  let c := fresh.run a.2
  let w := setFresh vx a.2.vars false
  obtain ⟨ha2,hcb,hcs,hcv,hcz⟩ := fresh_preserves a.2 vx false hbx hsx
  have hm2 : a.2.vars ≤ c.2.vars := by rw [show c = _ from fresh_shape a.2]; simp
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
  have hvx' := symBounded_mono a.2 z a.1 (by rw [← hm3]; exact hm2) hvx
  have hrx' := represents_agreeThrough a.2 vx w a.1 x hvx hrx ha2
  have hcv' : validLit z.vars c.1 := by rw [← hm3]; exact hcv2
  obtain ⟨p⟩ := body_witness c.1 z w a.1 x lo hi bits n hp.1 hp.2 hcv' hcz2 hvx' hrx' hx
    ((lastCut_equiv n hn x (flipState bits x)).mp he)
  have result := witness_toCNF _ _ p.bounds p.sat
  refine ⟨satAssignment p.w,?_⟩
  unfold formula build
  rw [query_shape]
  dsimp only
  exact result

theorem diff_certificate (lo hi : Nat) (bits : List Nat) (n : Nat) (hn : n > 0) (cert : String)
    (hc : Std.Tactic.BVDecide.Reflect.verifyCert (formula lo hi bits n) cert = true)
    (x : S) (hx : slice lo hi x) :
    PH256.capacity (runPrefix 0 n x) ≠ PH256.capacity (runPrefix 0 n (flipState bits x)) := by
  intro he
  obtain ⟨v,hv⟩ := diff_formula_sat lo hi bits n hn x hx he
  have hu := Std.Tactic.BVDecide.Reflect.verifyCert_correct _ _ hc v
  change Std.Sat.CNF.eval v (formula lo hi bits n) = true at hv
  rw [hu] at hv
  exact Bool.noConfusion hv


/-- Reordering the specified bit indices leaves the exact CNF unchanged. -/
theorem formula_perm (lo hi n : Nat) (a b : List Nat) (h : a.Perm b) :
    formula lo hi a n = formula lo hi b n := by
  have hf : flipSym a = flipSym b := by
    funext s
    unfold flipSym
    congr 1
    funext i
    rw [h.contains_eq]
  have hb : ∀ c s, body c s lo hi a n = body c s lo hi b n := by
    intro c s
    unfold body
    rw [hf]
  unfold formula build
  rw [query_shape,query_shape]
  dsimp only
  rw [hb]

end Mask

-- Preserve the original single-bit interface using a singleton mask.
def flipState (b : Nat) (s : S) : S := Mask.flipState [b] s
def formula (lo hi bit n : Nat) := Mask.formula lo hi [bit] n
def cnfText (lo hi bit n : Nat) := Mask.cnfText lo hi [bit] n

theorem diff_formula_sat (lo hi bit n : Nat) (hn : n > 0) (x : S)
    (hx : slice lo hi x)
    (he : PH256.capacity (runPrefix 0 n x) = PH256.capacity (runPrefix 0 n (flipState bit x))) :
    ∃ v, Std.Sat.CNF.Sat v (formula lo hi bit n) :=
  Mask.diff_formula_sat lo hi [bit] n hn x hx he

theorem diff_certificate (lo hi bit n : Nat) (hn : n > 0) (cert : String)
    (hc : Std.Tactic.BVDecide.Reflect.verifyCert (formula lo hi bit n) cert = true)
    (x : S) (hx : slice lo hi x) :
    PH256.capacity (runPrefix 0 n x) ≠ PH256.capacity (runPrefix 0 n (flipState bit x)) :=
  Mask.diff_certificate lo hi [bit] n hn cert hc x hx

/-- A complete set of direction-specific certificates transfers to
every base of the 64-dimensional row-6 plane and every one-bit
neighbor. The statement covers all bases, not just the zero anchor. -/
theorem row6_onebit_certificates (certs : Fin 64 → String)
    (h : ∀ i : Fin 64, Std.Tactic.BVDecide.Reflect.verifyCert
      (formula 384 448 (384+i.val) 2) (certs i) = true)
    (f : Row 8) (i : Fin 64) :
    PH256.capacity (runPrefix 0 2 (PH256CapacitySupport.row6 f)) ≠
      PH256.capacity (runPrefix 0 2 (flipState (384+i.val) (PH256CapacitySupport.row6 f))) :=
  diff_certificate 384 448 (384+i.val) 2 (by decide) (certs i) (h i)
    (PH256CapacitySupport.row6 f) (row6_slice f)

theorem actual_diff_certificate (lo hi bit : Nat) (cert : String)
    (hc : Std.Tactic.BVDecide.Reflect.verifyCert (formula lo hi bit 44) cert = true)
    (x : S) (hx : slice lo hi x) :
    PH256.capacity (PH256.permutation x) ≠ PH256.capacity (PH256.permutation (flipState bit x)) := by
  simpa only [prefix_full] using diff_certificate lo hi bit 44 (by decide) cert hc x hx

end PheroHash.Security.PH256FoldedDiff
