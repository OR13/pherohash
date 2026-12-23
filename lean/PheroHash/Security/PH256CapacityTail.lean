import PheroHash.Security.PH256CapacityPair

/-! The last linear tail can be removed from a capacity equality
query, except for the first leak (row 0 into row 15). This is an
exact equivalence, not a relaxation. The ordered leak schedule
matters: the final source row 15 has already been changed by k=0. -/
namespace PheroHash.Security.PH256CapacityTail
open PheroHash.General
open PheroHash.Security.PH256React
open PheroHash.Security.PH256LinearWitness
open PheroHash.Security.PH256Trace
open PheroHash.Encoder
open PheroHash.Security.CnfWitness
open PheroHash.Security.PH256CnfWitness
open PheroHash.Security.PH256Exact
open PheroHash.Security.PH256CapacityEncoder
open PheroHash.Security.PH256CapacityPair
open PheroHash.Security.PH256Encoder

def adjust (r : Nat) (s : S) : Row 8 :=
  PheroHash.General.xr (s 15) (PheroHash.General.moved (PH256.design.leak r 0) (s 0))

def cutState (r : Nat) (s : S) : S := rowOp s 15 0 (PH256.design.leak r 0)

theorem cut_at15 (r : Nat) (s : S) : cutState r s 15 = adjust r s := rfl

theorem cut_at_other (r : Nat) (s : S) (i : Fin 16) (hi : i ≠ 15) :
    cutState r s i = s i := by
  simp [cutState,rowOp,PheroHash.General.setRow,hi]

private theorem range16 : List.range 16 =
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide

/-- Explicit capacity-row formula of the ordered leak. -/
theorem leak_capacity_row (r : Nat) (s : S) (i : Fin 8) :
    PheroHash.General.leakStep PH256.design r s ⟨8+i.val,by omega⟩ =
      if i.val < 7 then PheroHash.General.xr (cutState r s ⟨8+i.val,by omega⟩)
        (PheroHash.General.moved (PH256.design.leak r (9+i.val)) (cutState r s (Fin.ofNat 16 (9+i.val))))
      else cutState r s 15 := by
  -- Use well-typed successor modulo 16 (row 15 case is discarded).
  rcases i with ⟨i,hi⟩
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [PheroHash.General.leakStep,range16,List.foldl_cons,PheroHash.General.setRow,
      PheroHash.General.row,PH256.design,cutState,rowOp,Fin.ofNat]

theorem spread_capacity_row (r : Nat) (s : S) (i : Fin 8) :
    PheroHash.General.spreadStep PH256.design r s ⟨8+i.val,by omega⟩ =
      PheroHash.General.spreadRow (PH256.design.spread r (8+i.val)) (s ⟨8+i.val,by omega⟩) := by
  rcases i with ⟨i,hi⟩
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [PheroHash.General.spreadStep,range16,List.foldl_cons,PheroHash.General.setRow,
      PheroHash.General.row,Fin.ofNat]

def tailState (r : Nat) (s : S) : S :=
  PheroHash.General.addConstant PH256.design r
    (PheroHash.General.spreadStep PH256.design r (PheroHash.General.leakStep PH256.design r s))

theorem capacity_tail_to_leak (r : Nat) (s t : S)
    (h : PH256.capacity (tailState r s) = PH256.capacity (tailState r t)) :
    PH256.capacity (PheroHash.General.leakStep PH256.design r s) =
      PH256.capacity (PheroHash.General.leakStep PH256.design r t) := by
  funext i
  have hrow := congrFun h i
  change PheroHash.General.xr (PheroHash.General.spreadStep PH256.design r
      (PheroHash.General.leakStep PH256.design r s) ⟨8+i.val,by omega⟩)
    (PH256.design.rc r (8+i.val)) =
    PheroHash.General.xr (PheroHash.General.spreadStep PH256.design r
      (PheroHash.General.leakStep PH256.design r t) ⟨8+i.val,by omega⟩)
    (PH256.design.rc r (8+i.val)) at hrow
  have e := congrArg (fun a => PheroHash.General.xr a (PH256.design.rc r (8+i.val))) hrow
  simp only [PheroHash.General.xr_cancel] at e
  rw [spread_capacity_row,spread_capacity_row] at e
  exact PheroHash.General.spreadRow_injective 3 (by decide) _
    (by simp only [PH256.design,List.length_map]; exact PH256.spread_lengths _) _ _ e

theorem capacity_leak_to_cut (r : Nat) (s t : S)
    (h : PH256.capacity (PheroHash.General.leakStep PH256.design r s) =
      PH256.capacity (PheroHash.General.leakStep PH256.design r t)) :
    PH256.capacity (cutState r s) = PH256.capacity (cutState r t) := by
  let a := cutState r s
  let b := cutState r t
  have last : a 15 = b 15 := by
    have e := congrFun h (7 : Fin 8)
    change PheroHash.General.leakStep PH256.design r s (15 : Fin 16) =
      PheroHash.General.leakStep PH256.design r t (15 : Fin 16) at e
    have e' := congrFun h (7 : Fin 8)
    change PheroHash.General.leakStep PH256.design r s ⟨8+((7:Fin 8).val),by omega⟩ =
      PheroHash.General.leakStep PH256.design r t ⟨8+((7:Fin 8).val),by omega⟩ at e'
    rw [leak_capacity_row,leak_capacity_row] at e'
    exact e'
  have step (i : Fin 8) (hi : i.val < 7)
      (he : a (Fin.ofNat 16 (9+i.val)) = b (Fin.ofNat 16 (9+i.val))) :
      a ⟨8+i.val,by omega⟩ = b ⟨8+i.val,by omega⟩ := by
    have e := congrFun h i
    change PheroHash.General.leakStep PH256.design r s ⟨8+i.val,by omega⟩ =
      PheroHash.General.leakStep PH256.design r t ⟨8+i.val,by omega⟩ at e
    rw [leak_capacity_row,leak_capacity_row,ite_eq_left hi,ite_eq_left hi] at e
    change PheroHash.General.xr (a _) (PheroHash.General.moved _ (a _)) =
      PheroHash.General.xr (b _) (PheroHash.General.moved _ (b _)) at e
    rw [he] at e
    have e' := congrArg (fun x => PheroHash.General.xr x
      (PheroHash.General.moved (PH256.design.leak r (9+i.val)) (b (Fin.ofNat 16 (9+i.val))))) e
    simpa only [PheroHash.General.xr_cancel] using e'
  have h6 := step 6 (by decide) last
  have h5 := step 5 (by decide) h6
  have h4 := step 4 (by decide) h5
  have h3 := step 3 (by decide) h4
  have h2 := step 2 (by decide) h3
  have h1 := step 1 (by decide) h2
  have h0 := step 0 (by decide) h1
  funext i
  rcases i with ⟨i,hi⟩
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact last

theorem capacity_cut_to_leak (r : Nat) (s t : S)
    (h : PH256.capacity (cutState r s) = PH256.capacity (cutState r t)) :
    PH256.capacity (PheroHash.General.leakStep PH256.design r s) =
      PH256.capacity (PheroHash.General.leakStep PH256.design r t) := by
  funext i
  change PheroHash.General.leakStep PH256.design r s ⟨8+i.val,by omega⟩ =
      PheroHash.General.leakStep PH256.design r t ⟨8+i.val,by omega⟩
  rw [leak_capacity_row,leak_capacity_row]
  split
  · rename_i hi
    have e := congrFun h i
    have en := congrFun h (⟨i.val+1,by omega⟩ : Fin 8)
    change cutState r s ⟨8+i.val,by omega⟩ = cutState r t ⟨8+i.val,by omega⟩ at e
    have hi' : Fin.ofNat 16 (9+i.val) = ⟨8+(i.val+1),by omega⟩ := by
      apply Fin.eq_of_val_eq
      simp [Fin.val_ofNat,Nat.mod_eq_of_lt (show 9+i.val < 16 by omega)]
      omega
    change cutState r s ⟨8+(i.val+1),by omega⟩ = cutState r t ⟨8+(i.val+1),by omega⟩ at en
    rw [e,hi',en]
  · exact congrFun h (7 : Fin 8)

theorem capacity_leak_to_tail (r : Nat) (s t : S)
    (h : PH256.capacity (PheroHash.General.leakStep PH256.design r s) =
      PH256.capacity (PheroHash.General.leakStep PH256.design r t)) :
    PH256.capacity (tailState r s) = PH256.capacity (tailState r t) := by
  funext i
  have hrow := congrFun h i
  change PheroHash.General.leakStep PH256.design r s ⟨8+i.val,by omega⟩ =
      PheroHash.General.leakStep PH256.design r t ⟨8+i.val,by omega⟩ at hrow
  change PheroHash.General.xr (PheroHash.General.spreadStep PH256.design r
      (PheroHash.General.leakStep PH256.design r s) ⟨8+i.val,by omega⟩)
    (PH256.design.rc r (8+i.val)) =
    PheroHash.General.xr (PheroHash.General.spreadStep PH256.design r
      (PheroHash.General.leakStep PH256.design r t) ⟨8+i.val,by omega⟩)
    (PH256.design.rc r (8+i.val))
  rw [spread_capacity_row,spread_capacity_row,hrow]

/-- Equality of final capacities is equivalent to equality before
the last tail except for one explicit update, independent of state
values and round constants. -/
theorem capacity_tail_iff (r : Nat) (s t : S) :
    PH256.capacity (tailState r s) = PH256.capacity (tailState r t) ↔
      PH256.capacity (cutState r s) = PH256.capacity (cutState r t) :=
  ⟨fun h => capacity_leak_to_cut r s t (capacity_tail_to_leak r s t h),
    fun h => capacity_leak_to_tail r s t (capacity_cut_to_leak r s t h)⟩

/-! Exact prefix through all but the last linear tail. The remaining
single row update is the existing verified linearRow implementation. -/

def lastCut (n : Nat) (s : S) : S :=
  cutState (n-1) (PheroHash.General.hunt PH256.design
    (PheroHash.General.react (runPrefix 0 (n-1) s)))

def cutPrefix (n : Nat) (s : Sym) : Build Sym := fun f =>
  let p := (exactPrefix 0 s (n-1)).run f
  let a := (exactReact p.1).run p.2
  let h := (exactHunt a.1).run a.2
  (linearRow h.1 15 0 (PH256.design.leak (n-1) 0)).run h.2

theorem cutPrefix_shape (n : Nat) (s : Sym) (f : Cnf) :
    (cutPrefix n s).run f =
      let p := (exactPrefix 0 s (n-1)).run f
      let a := (exactReact p.1).run p.2
      let h := (exactHunt a.1).run a.2
      (linearRow h.1 15 0 (PH256.design.leak (n-1) 0)).run h.2 := rfl

noncomputable def joinSym (f : Cnf) (v : Assignment) (z z' : Sym × Cnf) (x y : S)
    (p : SymWitness f v z x) (q : SymWitness z.2 p.w z' y) :
    SymWitness f v z' y :=
  ⟨q.w,agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement,
    Nat.le_trans p.monotone q.monotone,q.bounds,q.sat,q.symBound,q.repr⟩

theorem cutPrefix_witness (n : Nat) (f : Cnf) (v : Assignment) (s : Sym) (x : S)
    (hb : bounded f) (hs : satisfied f v) (hv : symBounded f s) (hr : represents v s x) :
    Nonempty (SymWitness f v ((cutPrefix n s).run f) (lastCut n x)) := by
  have hp := exactPrefix_witness f v s x 0 (n-1) hb hs hv hr
  rw [cutPrefix_shape]
  unfold lastCut cutState
  dsimp only
  generalize ep : (exactPrefix 0 s (n-1)).run f = z at hp ⊢
  obtain ⟨p⟩ := hp
  have a := exactReact_witness z.2 p.w z.1 _ p.bounds p.sat p.symBound p.repr
  generalize ea : (exactReact z.1).run z.2 = z1 at a ⊢
  have h := exactHunt_witness z1.2 a.w z1.1 _ a.bounds a.sat a.symBound a.repr
  generalize eh : (exactHunt z1.1).run z1.2 = z2 at h ⊢
  have c := linearRow_witness z2.2 h.w z2.1 _ 15 0 (by decide) (by decide)
    (PH256.design.leak (n-1) 0) h.bounds h.sat h.symBound h.repr
  generalize ec : (linearRow z2.1 15 0 (PH256.design.leak (n-1) 0)).run z2.2 = z3 at c ⊢
  exact ⟨joinSym f v z z3 _ _ p
    (joinSym z.2 p.w z1 z3 _ _ a (joinSym z1.2 a.w z2 z3 _ _ h c))⟩

set_option maxHeartbeats 200000 in
theorem lastCut_equiv (n : Nat) (hn : n > 0) (s t : S) :
    PH256.capacity (runPrefix 0 n s) = PH256.capacity (runPrefix 0 n t) ↔
      PH256.capacity (lastCut n s) = PH256.capacity (lastCut n t) := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [runPrefix,Nat.zero_add]
    change PH256.capacity (tailState n (PheroHash.General.hunt PH256.design
      (PheroHash.General.react (runPrefix 0 n s)))) =
      PH256.capacity (tailState n (PheroHash.General.hunt PH256.design
        (PheroHash.General.react (runPrefix 0 n t)))) ↔ _
    simpa only [lastCut,Nat.add_sub_cancel] using capacity_tail_iff n
      (PheroHash.General.hunt PH256.design (PheroHash.General.react (runPrefix 0 n s)))
      (PheroHash.General.hunt PH256.design (PheroHash.General.react (runPrefix 0 n t)))

def cutFormula (lo1 hi1 lo2 hi2 n : Nat) : Std.Sat.CNF Nat :=
  formulaWith (cutPrefix n) lo1 hi1 lo2 hi2

def cutCnfText (lo1 hi1 lo2 hi2 n : Nat) : String :=
  dimacs ((queryWith (cutPrefix n) lo1 hi1 lo2 hi2).run {}).2

theorem cut_formula_sat (lo1 hi1 lo2 hi2 n : Nat) (hn : n > 0) (s t : S)
    (hs : slice lo1 hi1 s) (ht : slice lo2 hi2 t) (hne : s ≠ t)
    (he : PH256.capacity (runPrefix 0 n s) = PH256.capacity (runPrefix 0 n t)) :
    ∃ v, Std.Sat.CNF.Sat v (cutFormula lo1 hi1 lo2 hi2 n) :=
  pair_formula_satWith (cutPrefix n) (lastCut n) (cutPrefix_witness n)
    lo1 hi1 lo2 hi2 s t hs ht hne ((lastCut_equiv n hn s t).mp he)

theorem cut_certificate (lo1 hi1 lo2 hi2 n : Nat) (hn : n > 0) (cert : String)
    (hc : Std.Tactic.BVDecide.Reflect.verifyCert (cutFormula lo1 hi1 lo2 hi2 n) cert = true)
    (s t : S) (hs : slice lo1 hi1 s) (ht : slice lo2 hi2 t)
    (he : PH256.capacity (runPrefix 0 n s) = PH256.capacity (runPrefix 0 n t)) :
    s = t := by
  by_cases h : s = t
  · exact h
  · obtain ⟨v,hv⟩ := cut_formula_sat lo1 hi1 lo2 hi2 n hn s t hs ht h he
    have hu := Std.Tactic.BVDecide.Reflect.verifyCert_correct _ _ hc v
    change Std.Sat.CNF.eval v (cutFormula lo1 hi1 lo2 hi2 n) = true at hv
    rw [hu] at hv
    exact False.elim (Bool.noConfusion hv)

end PheroHash.Security.PH256CapacityTail
