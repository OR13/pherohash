import PheroHash.Security.ExactCircuit
import PheroHash.Security.PH256LinearWitness
import PheroHash.Security.PH256Trace

/-! Exact state-value circuits for PH-256. This encoder is separate
from the differential relaxation: each compiled expression is the
actual state bit at that layer, not a freely chosen difference. -/
namespace PheroHash.Security.PH256Exact
open PheroHash.Encoder
open PheroHash.General
open PheroHash.Security.CnfWitness
open PheroHash.Security.ExactCircuit
open PheroHash.Security.PH256React
open PheroHash.Security.PH256CnfWitness
open PheroHash.Security.PH256LinearWitness
open PheroHash.Security.PH256Encoder

def compileArray (xs : List Expr) : Build Sym := fun f =>
  let r := (compileMany xs).run f
  (r.1.toArray,r.2)

theorem compileArray_shape (xs : List Expr) (f : Cnf) :
    (compileArray xs).run f = (((compileMany xs).run f).1.toArray,((compileMany xs).run f).2) := rfl

/-- Assemble a complete symbolic state from a row-major expression
list, using its value and allocation proofs. -/
noncomputable def compileState_witness (xs : List Expr) (f : Cnf) (v : Assignment)
    (d : S) (hb : bounded f) (hs : satisfied f v)
    (hl : xs.length = 1024) (hv : ∀ a ∈ xs, a.valid f.vars)
    (he : ∀ j : Fin 16, ∀ p : Cell 8,
      (xs[j.val*64+(cellIndex p).val]!).eval v = d j p) :
    SymWitness f v ((compileArray xs).run f) d := by
  have q := compileMany_witness xs f v hb hs hv
  let r := (compileMany xs).run f
  have hr : r.1.length = 1024 := by
    have h := congrArg List.length q.values_agree
    simpa only [List.length_map,hl] using h
  rw [compileArray_shape]
  refine ⟨q.w,q.agreement,q.monotone,q.bounds,q.sat,?_,?_,?_⟩
  · intro l hl
    exact q.results_valid l hl
  · simpa using hr
  · intro j p
    have hi : j.val*64+(cellIndex p).val < xs.length := by rw [hl]; omega
    have hri : j.val*64+(cellIndex p).val < r.1.length := by rw [hr]; omega
    have h := List.getElem_of_eq q.values_agree (i := j.val*64+(cellIndex p).val) (by simpa using hri)
    simp only [List.getElem_map] at h
    change litValue q.w r.1.toArray[j.val*64+(cellIndex p).val]! = _
    rw [getElem!_pos _ _ (by simpa using hri),List.getElem_toArray,h,← getElem!_pos xs _ hi]
    exact he j p

def reactExpr (s : Sym) (idx : Nat) : Expr :=
  let r := fun k => Expr.leaf s[(((idx/64)+k)%16)*64+idx%64]!
  .xor (.xor (r 0) (.conj (.neg (r 1)) (r 2)))
    (.conj (.conj (.neg (r 1)) (.neg (r 3))) (r 4))

def reactSpecs (s : Sym) : List Expr := (List.range 1024).map (reactExpr s)

def exactReact (s : Sym) : Build Sym := compileArray (reactSpecs s)

theorem reactExpr_valid (f : Cnf) (s : Sym) (hsize : s.size = 1024)
    (hb : symBounded f s) (idx : Nat) : (reactExpr s idx).valid f.vars := by
  have h (k : Nat) : validLit f.vars s[(((idx/64)+k)%16)*64+idx%64]! :=
    literal_index_valid f s hsize hb _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  exact ⟨⟨h 0,⟨h 1,h 2⟩⟩,⟨⟨h 1,h 3⟩,h 4⟩⟩

theorem reactExpr_value (v : Assignment) (s : Sym) (d : S) (hr : represents v s d)
    (j : Fin 16) (p : Cell 8) :
    (reactExpr s (j.val*64+(cellIndex p).val)).eval v = PheroHash.General.react d j p := by
  let c := (cellIndex p).val
  have hc : c < 64 := (cellIndex p).isLt
  have hdiv : (j.val*64+c)/64 = j.val := by omega
  have hmod : (j.val*64+c)%64 = c := by omega
  change (reactExpr s (j.val*64+c)).eval v = _
  unfold reactExpr
  simp only [Expr.eval,hdiv,hmod]
  have h (k : Nat) : litValue v s[((j.val+k)%16)*64+c]! = d (Fin.ofNat 16 (j.val+k)) p := by
    exact hr.2 (Fin.ofNat 16 (j.val+k)) p
  rw [h 0,h 1,h 2,h 3,h 4]
  rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
/-- All 1024 actual React output bits have a satisfying CNF witness. -/
noncomputable def exactReact_witness (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (hb : bounded f) (hs : satisfied f v) (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((exactReact s).run f) (PheroHash.General.react d) := by
  unfold exactReact
  apply compileState_witness (reactSpecs s) f v _ hb hs
  · simp [reactSpecs]
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact reactExpr_valid f s hr.1 hv i
  · intro j p
    have hi : j.val*64+(cellIndex p).val < (reactSpecs s).length := by simp [reactSpecs]; omega
    rw [getElem!_pos (reactSpecs s) _ hi]
    simp only [reactSpecs,List.getElem_map,List.getElem_range]
    exact reactExpr_value v s d hr j p

def huntExpr (s : Sym) (h : PheroHash.General.Hunt 8) (idx : Nat) : Expr :=
  if idx/64 = h.prey%16 then
    .xor (.leaf s[idx]!)
      (.conj (.leaf s[(h.pred%16)*64+srcCell (idx%64) h.pm]!)
         (.neg (.leaf s[(h.other%16)*64+srcCell (idx%64) h.om]!)))
  else .leaf s[idx]!

def huntSpecs (s : Sym) (h : PheroHash.General.Hunt 8) : List Expr :=
  (List.range 1024).map (huntExpr s h)

def exactHuntRow (s : Sym) (h : PheroHash.General.Hunt 8) : Build Sym :=
  compileArray (huntSpecs s h)

theorem huntExpr_valid (f : Cnf) (s : Sym) (h : PheroHash.General.Hunt 8) (hsize : s.size = 1024)
    (hb : symBounded f s) (idx : Nat) (hi : idx < 1024) : (huntExpr s h idx).valid f.vars := by
  have hh : idx < s.size := by rw [hsize]; exact hi
  have base : validLit f.vars s[idx]! := by
    rw [getElem!_pos s _ hh]
    exact hb _ (Array.getElem_mem_toList hh)
  unfold huntExpr
  split
  · exact ⟨base,⟨literal_index_valid f s hsize hb _ _ (Nat.mod_lt _ (by decide)) (srcCell_lt _ _),
                 literal_index_valid f s hsize hb _ _ (Nat.mod_lt _ (by decide)) (srcCell_lt _ _)⟩⟩
  · exact base

theorem huntExpr_value (v : Assignment) (s : Sym) (d : S) (hr : represents v s d)
    (h : PheroHash.General.Hunt 8) (j : Fin 16) (p : Cell 8) :
    (huntExpr s h (j.val*64+(cellIndex p).val)).eval v =
      PheroHash.General.huntStep d h j p := by
  let c := (cellIndex p).val
  have hc : c < 64 := (cellIndex p).isLt
  have hdiv : (j.val*64+c)/64 = j.val := by omega
  have hmod : (j.val*64+c)%64 = c := by omega
  change (huntExpr s h (j.val*64+c)).eval v = _
  unfold huntExpr
  rw [hdiv]
  by_cases hj : j.val = h.prey%16
  · have hj' : j = Fin.ofNat 16 h.prey := by
      apply Fin.eq_of_val_eq
      simpa [Fin.val_ofNat] using hj
    rw [ite_eq_left hj]
    simp only [Expr.eval,hmod]
    dsimp only [c]
    rw [srcCell_index,srcCell_index]
    have hp := hr.2 (Fin.ofNat 16 h.pred) (cadd p h.pm)
    have ho := hr.2 (Fin.ofNat 16 h.other) (cadd p h.om)
    change litValue v s[(h.pred%16)*64+(cellIndex (cadd p h.pm)).val]! = _ at hp
    change litValue v s[(h.other%16)*64+(cellIndex (cadd p h.om)).val]! = _ at ho
    rw [hr.2 j p,hp,ho,hj']
    simp [PheroHash.General.huntStep,PheroHash.General.setRow,PheroHash.General.row,PheroHash.General.xr,PheroHash.General.an,PheroHash.General.nt,PheroHash.General.shift]
  · have hj' : j ≠ Fin.ofNat 16 h.prey := by
      intro e
      apply hj
      simpa [Fin.val_ofNat] using congrArg Fin.val e
    rw [ite_eq_right hj]
    change litValue v s[j.val*64+c]! = _
    rw [hr.2 j p]
    simp [PheroHash.General.huntStep,PheroHash.General.setRow,hj']

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
noncomputable def exactHuntRow_witness (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (h : PheroHash.General.Hunt 8) (hb : bounded f) (hs : satisfied f v) (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((exactHuntRow s h).run f) (PheroHash.General.huntStep d h) := by
  unfold exactHuntRow
  apply compileState_witness (huntSpecs s h) f v _ hb hs
  · simp [huntSpecs]
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact huntExpr_valid f s h hr.1 hv i (List.mem_range.mp hi)
  · intro j p
    have hi : j.val*64+(cellIndex p).val < (huntSpecs s h).length := by simp [huntSpecs]; omega
    rw [getElem!_pos (huntSpecs s h) _ hi]
    simp only [huntSpecs,List.getElem_map,List.getElem_range]
    exact huntExpr_value v s d hr h j p

def exactHuntProgram (s : Sym) : List (PheroHash.General.Hunt 8) → Build Sym
  | [] => pure s
  | h::hs => fun f =>
    let p := (exactHuntRow s h).run f
    (exactHuntProgram p.1 hs).run p.2

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
noncomputable def exactHuntProgram_witness (hs : List (PheroHash.General.Hunt 8))
    (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (hb : bounded f) (hsa : satisfied f v) (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((exactHuntProgram s hs).run f) (hs.foldl PheroHash.General.huntStep d) := by
  induction hs generalizing f v s d with
  | nil => exact ⟨v,agree_refl _ _,Nat.le_refl _,hb,hsa,hv,hr⟩
  | cons h hs ih =>
    have p := exactHuntRow_witness f v s d h hb hsa hv hr
    let r := (exactHuntRow s h).run f
    have q := ih r.2 p.w r.1 _ p.bounds p.sat p.symBound p.repr
    exact ⟨q.w,agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement,
      Nat.le_trans p.monotone q.monotone,q.bounds,q.sat,q.symBound,q.repr⟩

def exactHunt (s : Sym) : Build Sym := exactHuntProgram s D.hunts

noncomputable def exactHunt_witness (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (hb : bounded f) (hs : satisfied f v) (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((exactHunt s).run f) (PheroHash.General.hunt D d) :=
  exactHuntProgram_witness D.hunts f v s d hb hs hv hr

def constantExpr (s : Sym) (r idx : Nat) : Expr :=
  if D.rc r (idx/64) (indexCell (Fin.ofNat 64 (idx%64))) then .neg (.leaf s[idx]!)
  else .leaf s[idx]!

def constantSpecs (s : Sym) (r : Nat) : List Expr :=
  (List.range 1024).map (constantExpr s r)

def exactConstant (s : Sym) (r : Nat) : Build Sym :=
  compileArray (constantSpecs s r)

theorem constantExpr_valid (f : Cnf) (s : Sym) (r idx : Nat) (hs : s.size = 1024)
    (hv : symBounded f s) (hi : idx < 1024) : (constantExpr s r idx).valid f.vars := by
  have hi' : idx < s.size := by rwa [hs]
  have h : validLit f.vars s[idx]! := by
    rw [getElem!_pos s _ hi']
    exact hv _ (Array.getElem_mem_toList hi')
  unfold constantExpr
  split <;> exact h

theorem constantExpr_value (v : Assignment) (s : Sym) (d : S) (hr : represents v s d)
    (r : Nat) (j : Fin 16) (p : Cell 8) :
    (constantExpr s r (j.val*64+(cellIndex p).val)).eval v =
      PheroHash.General.addConstant D r d j p := by
  let c := (cellIndex p).val
  have hc : c < 64 := (cellIndex p).isLt
  have hdiv : (j.val*64+c)/64 = j.val := by omega
  have hmod : (j.val*64+c)%64 = c := by omega
  have hf : Fin.ofNat 64 (c : Nat) = cellIndex p := by
    apply Fin.eq_of_val_eq
    simp [c]
  change (constantExpr s r (j.val*64+c)).eval v = _
  unfold constantExpr
  rw [hdiv,hmod,hf,index_cell]
  have he : litValue v s[j.val*64+c]! = d j p := hr.2 j p
  cases h : D.rc r j.val p <;>
    simp only [h, Bool.false_eq_true, ↓reduceIte,Expr.eval,he,
      PheroHash.General.addConstant,PheroHash.General.xr,Bool.xor_false,Bool.xor_true]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
noncomputable def exactConstant_witness (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (r : Nat) (hb : bounded f) (hs : satisfied f v) (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((exactConstant s r).run f) (PheroHash.General.addConstant D r d) := by
  unfold exactConstant
  apply compileState_witness (constantSpecs s r) f v _ hb hs
  · simp [constantSpecs]
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact constantExpr_valid f s r i hr.1 hv (List.mem_range.mp hi)
  · intro j p
    have hi : j.val*64+(cellIndex p).val < (constantSpecs s r).length := by simp [constantSpecs]; omega
    rw [getElem!_pos (constantSpecs s r) _ hi]
    simp only [constantSpecs,List.getElem_map,List.getElem_range]
    exact constantExpr_value v s d hr r j p

def exactRound (s : Sym) (r : Nat) : Build Sym := fun f =>
  let a := (exactReact s).run f
  let h := (exactHunt a.1).run a.2
  let l := (linearTail h.1 r).run h.2
  (exactConstant l.1 r).run l.2

theorem exactRound_shape (s : Sym) (r : Nat) (f : Cnf) :
    (exactRound s r).run f =
      let a := (exactReact s).run f
      let h := (exactHunt a.1).run a.2
      let l := (linearTail h.1 r).run h.2
      (exactConstant l.1 r).run l.2 := rfl

/-- Every actual full-state round, including constants, has a
constructive satisfying-extension witness in the exact CNF. -/
noncomputable def exactRound_witness (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (r : Nat) (hb : bounded f) (hs : satisfied f v) (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((exactRound s r).run f) (PheroHash.General.round D r d) := by
  have pa := exactReact_witness f v s d hb hs hv hr
  rw [exactRound_shape]
  dsimp only
  generalize ea : (exactReact s).run f = a at pa ⊢
  have ph := exactHunt_witness a.2 pa.w a.1 _ pa.bounds pa.sat pa.symBound pa.repr
  generalize eh : (exactHunt a.1).run a.2 = h at ph ⊢
  have pl := linearTail_witness h.2 ph.w h.1 _ r ph.bounds ph.sat ph.symBound ph.repr
  generalize el : (linearTail h.1 r).run h.2 = l at pl ⊢
  have pc := exactConstant_witness l.2 pl.w l.1 _ r pl.bounds pl.sat pl.symBound pl.repr
  exact ⟨pc.w,agree_trans _ _ _ _ _ (Nat.le_trans (Nat.le_trans pa.monotone ph.monotone) pl.monotone)
    (agree_trans _ _ _ _ _ (Nat.le_trans pa.monotone ph.monotone)
      (agree_trans _ _ _ _ _ pa.monotone pa.agreement ph.agreement) pl.agreement) pc.agreement,
    Nat.le_trans (Nat.le_trans (Nat.le_trans pa.monotone ph.monotone) pl.monotone) pc.monotone,
    pc.bounds,pc.sat,pc.symBound,pc.repr⟩

def exactPrefix (r : Nat) (s : Sym) : Nat → Build Sym
  | 0 => pure s
  | n+1 => fun f =>
    let prev := (exactPrefix r s n).run f
    (exactRound prev.1 (r+n)).run prev.2

theorem exactPrefix_zero (r : Nat) (s : Sym) (f : Cnf) :
    (exactPrefix r s 0).run f = (s,f) := rfl

theorem exactPrefix_succ (r n : Nat) (s : Sym) (f : Cnf) :
    (exactPrefix r s (n+1)).run f =
      let prev := (exactPrefix r s n).run f
      (exactRound prev.1 (r+n)).run prev.2 := by rw [exactPrefix]; simp only [StateT.run]

set_option maxHeartbeats 20000 in
theorem exactPrefix_witness (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (r n : Nat) (hb : bounded f) (hs : satisfied f v) (hv : symBounded f s)
    (hr : represents v s d) :
    Nonempty (SymWitness f v ((exactPrefix r s n).run f) (PH256Trace.runPrefix r n d)) := by
  induction n with
  | zero => rw [exactPrefix_zero]; exact ⟨⟨v,agree_refl _ _,Nat.le_refl _,hb,hs,hv,hr⟩⟩
  | succ n ih =>
    rw [exactPrefix_succ,PH256Trace.runPrefix]
    dsimp only
    generalize e : (exactPrefix r s n).run f = prev at ih ⊢
    obtain ⟨q⟩ := ih
    have p := exactRound_witness prev.2 q.w prev.1 _ (r+n) q.bounds q.sat q.symBound q.repr
    generalize en : (exactRound prev.1 (r+n)).run prev.2 = nxt at p ⊢
    exact ⟨⟨p.w,agree_trans _ _ _ _ _ q.monotone q.agreement p.agreement,
      Nat.le_trans q.monotone p.monotone,p.bounds,p.sat,p.symBound,p.repr⟩⟩

/-- A state-wise XOR, used to make the companion input and form the
actual endpoint difference. -/
def stateXorSpecs (a b : Sym) : List Expr :=
  (List.range 1024).map fun i => .xor (.leaf a[i]!) (.leaf b[i]!)

def exactXor (a b : Sym) : Build Sym := compileArray (stateXorSpecs a b)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
noncomputable def exactXor_witness (f : Cnf) (v : Assignment) (a b : Sym) (x y : S)
    (hb : bounded f) (hs : satisfied f v) (ha : symBounded f a) (hc : symBounded f b)
    (hx : represents v a x) (hy : represents v b y) :
    SymWitness f v ((exactXor a b).run f) (sxor x y) := by
  unfold exactXor
  apply compileState_witness (stateXorSpecs a b) f v _ hb hs
  · simp [stateXorSpecs]
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi' := List.mem_range.mp hi
    have ia : i < a.size := by rw [hx.1]; exact hi'
    have ib : i < b.size := by rw [hy.1]; exact hi'
    change validLit f.vars a[i]! ∧ validLit f.vars b[i]!
    rw [getElem!_pos a _ ia,getElem!_pos b _ ib]
    exact ⟨ha _ (Array.getElem_mem_toList ia),hc _ (Array.getElem_mem_toList ib)⟩
  · intro j p
    have hi : j.val*64+(cellIndex p).val < (stateXorSpecs a b).length := by simp [stateXorSpecs]; omega
    rw [getElem!_pos (stateXorSpecs a b) _ hi]
    simp only [stateXorSpecs,List.getElem_map,List.getElem_range,Expr.eval,hx.2,hy.2]
    rfl

end PheroHash.Security.PH256Exact
