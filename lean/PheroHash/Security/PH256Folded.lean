import PheroHash.Security.FoldedCircuit
import PheroHash.Security.PH256CapacityTail

/-! Constant-folded compilation of the actual PH-256 round. Reuse
the exact Boolean React/Hunt/constant expressions and the existing
verified row-update semantics. A shared false literal allows a
restricted input's fixed bits to propagate across round boundaries. -/
namespace PheroHash.Security.PH256Folded
open PheroHash.Encoder
open PheroHash.General
open PheroHash.Security.CnfWitness
open PheroHash.Security.ExactCircuit
open PheroHash.Security.PH256React
open PheroHash.Security.PH256CnfWitness
open PheroHash.Security.PH256LinearWitness
open PheroHash.Security.PH256Encoder
open PheroHash.Security.PH256Exact
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256CapacityTail

def compileArray (c : Lit) (xs : List Expr) : Build Sym := fun f =>
  let r := (FoldedCircuit.compileMany c xs).run f
  (r.1.toArray,r.2)

noncomputable def compileState_witness (c : Lit) (xs : List Expr) (f : Cnf) (v : Assignment)
    (d : S) (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c)
    (hz : litValue v c = false) (hl : xs.length = 1024) (hv : ∀ a ∈ xs, a.valid f.vars)
    (he : ∀ j : Fin 16, ∀ p : Cell 8,
      (xs[j.val*64+(cellIndex p).val]!).eval v = d j p) :
    SymWitness f v ((compileArray c xs).run f) d := by
  have q := FoldedCircuit.compileMany_witness c xs f v hb hs hv hc hz
  let r := (FoldedCircuit.compileMany c xs).run f
  have hr : r.1.length = 1024 := by
    have h := congrArg List.length q.values_agree
    simpa only [List.length_map,hl] using h
  change SymWitness f v (r.1.toArray,r.2) d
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

def foldedReact (c : Lit) (s : Sym) : Build Sym := compileArray c (reactSpecs s)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
noncomputable def foldedReact_witness (c : Lit) (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c) (hz : litValue v c = false)
    (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((foldedReact c s).run f) (PheroHash.General.react d) := by
  unfold foldedReact
  apply compileState_witness c (reactSpecs s) f v _ hb hs hc hz
  · simp [reactSpecs]
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact reactExpr_valid f s hr.1 hv i
  · intro j p
    have hi : j.val*64+(cellIndex p).val < (reactSpecs s).length := by simp [reactSpecs]; omega
    rw [getElem!_pos (reactSpecs s) _ hi]
    simp only [reactSpecs,List.getElem_map,List.getElem_range]
    exact reactExpr_value v s d hr j p

def foldedHuntRow (c : Lit) (s : Sym) (h : PheroHash.General.Hunt 8) : Build Sym :=
  compileArray c (huntSpecs s h)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
noncomputable def foldedHuntRow_witness (c : Lit) (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (h : PheroHash.General.Hunt 8) (hb : bounded f) (hs : satisfied f v)
    (hc : validLit f.vars c) (hz : litValue v c = false) (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((foldedHuntRow c s h).run f) (PheroHash.General.huntStep d h) := by
  unfold foldedHuntRow
  apply compileState_witness c (huntSpecs s h) f v _ hb hs hc hz
  · simp [huntSpecs]
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact huntExpr_valid f s h hr.1 hv i (List.mem_range.mp hi)
  · intro j p
    have hi : j.val*64+(cellIndex p).val < (huntSpecs s h).length := by simp [huntSpecs]; omega
    rw [getElem!_pos (huntSpecs s h) _ hi]
    simp only [huntSpecs,List.getElem_map,List.getElem_range]
    exact huntExpr_value v s d hr h j p

def foldedHuntProgram (c : Lit) (s : Sym) : List (PheroHash.General.Hunt 8) → Build Sym
  | [] => pure s
  | h::hs => fun f =>
    let p := (foldedHuntRow c s h).run f
    (foldedHuntProgram c p.1 hs).run p.2

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
noncomputable def foldedHuntProgram_witness (c : Lit) (hs : List (PheroHash.General.Hunt 8))
    (f : Cnf) (v : Assignment) (s : Sym) (d : S) (hb : bounded f) (hsa : satisfied f v)
    (hc : validLit f.vars c) (hz : litValue v c = false) (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((foldedHuntProgram c s hs).run f) (hs.foldl PheroHash.General.huntStep d) := by
  induction hs generalizing f v s d with
  | nil => exact ⟨v,agree_refl _ _,Nat.le_refl _,hb,hsa,hv,hr⟩
  | cons h hs ih =>
    have p := foldedHuntRow_witness c f v s d h hb hsa hc hz hv hr
    let r := (foldedHuntRow c s h).run f
    have q := ih r.2 p.w r.1 _ p.bounds p.sat
      (valid_mono _ _ p.monotone _ hc) ((lit_agreeThrough _ _ _ _ p.agreement hc).trans hz) p.symBound p.repr
    exact joinSym f v r _ _ _ p q

def foldedHunt (c : Lit) (s : Sym) : Build Sym := foldedHuntProgram c s D.hunts

noncomputable def foldedHunt_witness (c : Lit) (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c) (hz : litValue v c = false)
    (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((foldedHunt c s).run f) (PheroHash.General.hunt D d) :=
  foldedHuntProgram_witness c D.hunts f v s d hb hs hc hz hv hr

/-- A linear destination row is an XOR of its original value and
the shifted source values. All other expressions are aliases. -/
def chainExpr (a : Expr) (xs : List Lit) : Expr :=
  xs.foldl (fun e l => .xor e (.leaf l)) a

theorem chainExpr_valid (a : Expr) (xs : List Lit) (n : Nat)
    (ha : a.valid n) (hx : ∀ l ∈ xs, validLit n l) : (chainExpr a xs).valid n := by
  induction xs generalizing a with
  | nil => exact ha
  | cons l ls ih =>
    exact ih (.xor a (.leaf l)) ⟨ha,hx l (by simp)⟩ (fun l h => hx l (by simp [h]))

theorem chainExpr_value (v : Assignment) (a : Expr) (xs : List Lit) :
    (chainExpr a xs).eval v = xs.foldl (fun b l => b ^^ litValue v l) (a.eval v) := by
  induction xs generalizing a with
  | nil => rfl
  | cons l ls ih => exact ih (.xor a (.leaf l))

def linearExpr (s : Sym) (dst src : Nat) (ms : List (Cell 8)) (idx : Nat) : Expr :=
  if idx/64 = dst then chainExpr (.leaf s[idx]!)
    (ms.map fun m => s[src*64+srcCell (idx%64) m]!)
  else .leaf s[idx]!

def linearSpecs (s : Sym) (dst src : Nat) (ms : List (Cell 8)) : List Expr :=
  (List.range 1024).map (linearExpr s dst src ms)

theorem linearExpr_valid (f : Cnf) (s : Sym) (hsize : s.size = 1024)
    (hv : symBounded f s) (dst src : Nat) (hs : src < 16)
    (ms : List (Cell 8)) (idx : Nat) (hi : idx < 1024) :
    (linearExpr s dst src ms idx).valid f.vars := by
  have hi' : idx < s.size := by omega
  have hidx : validLit f.vars s[idx]! := by
    rw [getElem!_pos s idx hi']
    exact hv _ (Array.getElem_mem_toList hi')
  unfold linearExpr
  split
  · apply chainExpr_valid (.leaf s[idx]!) _ _ hidx
    intro l hl
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hl
    exact literal_index_valid f s hsize hv src _ hs (srcCell_lt _ _)
  · exact hidx

theorem linearExpr_value (v : Assignment) (s : Sym) (d : S) (hr : represents v s d)
    (dst src : Nat) (hd : dst < 16) (hs : src < 16) (ms : List (Cell 8))
    (j : Fin 16) (p : Cell 8) :
    (linearExpr s dst src ms (j.val*64+(cellIndex p).val)).eval v = rowOp d dst src ms j p := by
  let c := (cellIndex p).val
  have hc : c < 64 := (cellIndex p).isLt
  have hdiv : (j.val*64+c)/64 = j.val := by omega
  have hmod : (j.val*64+c)%64 = c := by omega
  change (linearExpr s dst src ms (j.val*64+c)).eval v = _
  unfold linearExpr
  rw [hdiv,hmod]
  by_cases hj : j.val = dst
  · rw [ite_eq_left hj,chainExpr_value]
    change chainValue v (s[j.val*64+c]!,ms.map fun m => s[src*64+srcCell c m]!) = _
    rw [hj,rowSpec_value v s d hr dst src hd hs ms p]
    have hje : j = Fin.ofNat 16 dst := by
      apply Fin.eq_of_val_eq
      simp [hj,Fin.val_ofNat,Nat.mod_eq_of_lt hd]
    rw [hje]
    rfl
  · rw [ite_eq_right hj]
    change litValue v s[j.val*64+c]! = _
    rw [hr.2 j p]
    have hje : j ≠ Fin.ofNat 16 dst := by
      intro e
      have e' := congrArg Fin.val e
      simp [Fin.val_ofNat,Nat.mod_eq_of_lt hd] at e'
      exact hj e'
    simp [rowOp,PheroHash.General.setRow,hje]

def foldedLinearRow (c : Lit) (s : Sym) (dst src : Nat) (ms : List (Cell 8)) : Build Sym :=
  compileArray c (linearSpecs s dst src ms)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
noncomputable def foldedLinearRow_witness (c : Lit) (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (dst src : Nat) (hd : dst < 16) (hsrc : src < 16) (ms : List (Cell 8))
    (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c) (hz : litValue v c = false)
    (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((foldedLinearRow c s dst src ms).run f) (rowOp d dst src ms) := by
  unfold foldedLinearRow
  apply compileState_witness c _ f v _ hb hs hc hz
  · simp [linearSpecs]
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact linearExpr_valid f s hr.1 hv dst src hsrc ms i (List.mem_range.mp hi)
  · intro j p
    have hi : j.val*64+(cellIndex p).val < (linearSpecs s dst src ms).length := by simp [linearSpecs]; omega
    rw [getElem!_pos (linearSpecs s dst src ms) _ hi]
    simp only [linearSpecs,List.getElem_map,List.getElem_range]
    exact linearExpr_value v s d hr dst src hd hsrc ms j p

def foldedLinearProgram (c : Lit) (s : Sym) : List (Nat × Nat × List (Cell 8)) → Build Sym
  | [] => pure s
  | (dst,src,ms)::ps => fun f =>
    let t := (foldedLinearRow c s dst src ms).run f
    (foldedLinearProgram c t.1 ps).run t.2

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
noncomputable def foldedLinearProgram_witness (c : Lit) (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (ps : List (Nat × Nat × List (Cell 8))) (hp : ∀ p ∈ ps, p.1 < 16 ∧ p.2.1 < 16)
    (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c) (hz : litValue v c = false)
    (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((foldedLinearProgram c s ps).run f) (runProgram d ps) := by
  induction ps generalizing f v s d with
  | nil => exact ⟨v,agree_refl _ _,Nat.le_refl _,hb,hs,hv,hr⟩
  | cons p ps ih =>
    let q := foldedLinearRow_witness c f v s d p.1 p.2.1 (hp p (by simp)).1
      (hp p (by simp)).2 p.2.2 hb hs hc hz hv hr
    let r := (foldedLinearRow c s p.1 p.2.1 p.2.2).run f
    let t := ih r.2 q.w r.1 (rowOp d p.1 p.2.1 p.2.2)
      (fun p hp' => hp p (by simp [hp'])) q.bounds q.sat
      (valid_mono _ _ q.monotone _ hc) ((lit_agreeThrough _ _ _ _ q.agreement hc).trans hz) q.symBound q.repr
    have shape : (foldedLinearProgram c s (p::ps)).run f = (foldedLinearProgram c r.1 ps).run r.2 := by
      rcases p with ⟨a,b,ms⟩
      rfl
    rw [shape]
    exact joinSym f v r _ _ _ q t

def foldedConstant (c : Lit) (s : Sym) (r : Nat) : Build Sym :=
  compileArray c (constantSpecs s r)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
noncomputable def foldedConstant_witness (c : Lit) (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (r : Nat) (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c) (hz : litValue v c = false)
    (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((foldedConstant c s r).run f) (PheroHash.General.addConstant D r d) := by
  unfold foldedConstant
  apply compileState_witness c (constantSpecs s r) f v _ hb hs hc hz
  · simp [constantSpecs]
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact constantExpr_valid f s r i hr.1 hv (List.mem_range.mp hi)
  · intro j p
    have hi : j.val*64+(cellIndex p).val < (constantSpecs s r).length := by simp [constantSpecs]; omega
    rw [getElem!_pos (constantSpecs s r) _ hi]
    simp only [constantSpecs,List.getElem_map,List.getElem_range]
    exact constantExpr_value v s d hr r j p

def foldedTail (c : Lit) (s : Sym) (r : Nat) : Build Sym :=
  foldedLinearProgram c s (leakProgram r ++ spreadProgram r)

noncomputable def foldedTail_witness (c : Lit) (f : Cnf) (v : Assignment) (s : Sym) (d : S) (r : Nat)
    (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c) (hz : litValue v c = false)
    (hv : symBounded f s) (hr : represents v s d) :
    SymWitness f v ((foldedTail c s r).run f)
      (PheroHash.General.spreadStep D r (PheroHash.General.leakStep D r d)) := by
  have he : runProgram d (leakProgram r ++ spreadProgram r) =
      PheroHash.General.spreadStep D r (PheroHash.General.leakStep D r d) := by
    unfold runProgram
    rw [List.foldl_append]
    change runProgram (runProgram d (leakProgram r)) (spreadProgram r) = _
    rw [runLeak_eq,runSpread_eq]
  rw [← he]
  exact foldedLinearProgram_witness c f v s d _ (programs_bounds r) hb hs hc hz hv hr

def foldedRound (c : Lit) (s : Sym) (r : Nat) : Build Sym := fun f =>
  let a := (foldedReact c s).run f
  let h := (foldedHunt c a.1).run a.2
  let l := (foldedTail c h.1 r).run h.2
  (foldedConstant c l.1 r).run l.2

theorem foldedRound_shape (c : Lit) (s : Sym) (r : Nat) (f : Cnf) :
    (foldedRound c s r).run f =
      let a := (foldedReact c s).run f
      let h := (foldedHunt c a.1).run a.2
      let l := (foldedTail c h.1 r).run h.2
      (foldedConstant c l.1 r).run l.2 := rfl

theorem const_preserved (c : Lit) (f : Cnf) (v : Assignment) (z : Sym × Cnf) (x : S)
    (p : SymWitness f v z x) (hc : validLit f.vars c) (hz : litValue v c = false) :
    validLit z.2.vars c ∧ litValue p.w c = false :=
  ⟨valid_mono _ _ p.monotone _ hc,(lit_agreeThrough _ _ _ _ p.agreement hc).trans hz⟩

theorem foldedRound_witness (c : Lit) (f : Cnf) (v : Assignment) (s : Sym) (d : S) (r : Nat)
    (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c) (hz : litValue v c = false)
    (hv : symBounded f s) (hr : represents v s d) :
    Nonempty (SymWitness f v ((foldedRound c s r).run f) (PheroHash.General.round D r d)) := by
  have pa := foldedReact_witness c f v s d hb hs hc hz hv hr
  rw [foldedRound_shape]
  dsimp only
  generalize ea : (foldedReact c s).run f = a at pa ⊢
  obtain ⟨hca,hza⟩ := const_preserved c f v a _ pa hc hz
  have ph := foldedHunt_witness c a.2 pa.w a.1 _ pa.bounds pa.sat hca hza pa.symBound pa.repr
  generalize eh : (foldedHunt c a.1).run a.2 = h at ph ⊢
  obtain ⟨hch,hzh⟩ := const_preserved c a.2 pa.w h _ ph hca hza
  have pl := foldedTail_witness c h.2 ph.w h.1 _ r ph.bounds ph.sat hch hzh ph.symBound ph.repr
  generalize el : (foldedTail c h.1 r).run h.2 = l at pl ⊢
  obtain ⟨hcl,hzl⟩ := const_preserved c h.2 ph.w l _ pl hch hzh
  have pc := foldedConstant_witness c l.2 pl.w l.1 _ r pl.bounds pl.sat hcl hzl pl.symBound pl.repr
  generalize ec : (foldedConstant c l.1 r).run l.2 = z at pc ⊢
  exact ⟨joinSym f v a z _ _ pa (joinSym a.2 pa.w h z _ _ ph (joinSym h.2 ph.w l z _ _ pl pc))⟩

def prefixWith (step : Sym → Nat → Build Sym) (s : Sym) : Nat → Build Sym
  | 0 => pure s
  | n+1 => fun f =>
    let p := (prefixWith step s n).run f
    (step p.1 n).run p.2

theorem prefixWith_succ (step : Sym → Nat → Build Sym) (s : Sym) (n : Nat) (f : Cnf) :
    (prefixWith step s (n+1)).run f =
      let p := (prefixWith step s n).run f
      (step p.1 n).run p.2 := rfl

theorem prefixWith_witness (c : Lit) (step : Sym → Nat → Build Sym)
    (hstep : ∀ f v s d r, bounded f → satisfied f v → validLit f.vars c → litValue v c = false →
      symBounded f s → represents v s d →
      Nonempty (SymWitness f v ((step s r).run f) (PheroHash.General.round D r d)))
    (f : Cnf) (v : Assignment) (s : Sym) (d : S) (n : Nat)
    (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c) (hz : litValue v c = false)
    (hv : symBounded f s) (hr : represents v s d) :
    Nonempty (SymWitness f v ((prefixWith step s n).run f) (runPrefix 0 n d)) := by
  induction n with
  | zero => exact ⟨⟨v,agree_refl _ _,Nat.le_refl _,hb,hs,hv,hr⟩⟩
  | succ n ih =>
    rw [prefixWith_succ,runPrefix,Nat.zero_add]
    dsimp only
    generalize ep : (prefixWith step s n).run f = p at ih ⊢
    obtain ⟨q⟩ := ih
    obtain ⟨hcq,hzq⟩ := const_preserved c f v p _ q hc hz
    have r := hstep p.2 q.w p.1 _ n q.bounds q.sat hcq hzq q.symBound q.repr
    generalize er : (step p.1 n).run p.2 = z at r ⊢
    obtain ⟨r⟩ := r
    exact ⟨joinSym f v p z _ _ q r⟩

def foldedPrefix (c : Lit) (s : Sym) (n : Nat) : Build Sym :=
  prefixWith (foldedRound c) s n

theorem foldedPrefix_witness (c : Lit) (f : Cnf) (v : Assignment) (s : Sym) (d : S) (n : Nat)
    (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c) (hz : litValue v c = false)
    (hv : symBounded f s) (hr : represents v s d) :
    Nonempty (SymWitness f v ((foldedPrefix c s n).run f) (runPrefix 0 n d)) :=
  prefixWith_witness c (foldedRound c) (foldedRound_witness c) f v s d n hb hs hc hz hv hr

def foldedCut (c : Lit) (n : Nat) (s : Sym) : Build Sym := fun f =>
  let p := (foldedPrefix c s (n-1)).run f
  let a := (foldedReact c p.1).run p.2
  let h := (foldedHunt c a.1).run a.2
  (foldedLinearRow c h.1 15 0 (PH256.design.leak (n-1) 0)).run h.2

theorem foldedCut_shape (c : Lit) (n : Nat) (s : Sym) (f : Cnf) :
    (foldedCut c n s).run f =
      let p := (foldedPrefix c s (n-1)).run f
      let a := (foldedReact c p.1).run p.2
      let h := (foldedHunt c a.1).run a.2
      (foldedLinearRow c h.1 15 0 (PH256.design.leak (n-1) 0)).run h.2 := rfl

set_option maxHeartbeats 200000 in
theorem foldedCut_witness (c : Lit) (n : Nat) (f : Cnf) (v : Assignment) (s : Sym) (x : S)
    (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c) (hz : litValue v c = false)
    (hv : symBounded f s) (hr : represents v s x) :
    Nonempty (SymWitness f v ((foldedCut c n s).run f) (lastCut n x)) := by
  have hp := foldedPrefix_witness c f v s x (n-1) hb hs hc hz hv hr
  rw [foldedCut_shape]
  unfold lastCut cutState
  dsimp only
  generalize ep : (foldedPrefix c s (n-1)).run f = z at hp ⊢
  obtain ⟨p⟩ := hp
  obtain ⟨hcp,hzp⟩ := const_preserved c f v z _ p hc hz
  have a := foldedReact_witness c z.2 p.w z.1 _ p.bounds p.sat hcp hzp p.symBound p.repr
  generalize ea : (foldedReact c z.1).run z.2 = z1 at a ⊢
  obtain ⟨hca,hza⟩ := const_preserved c z.2 p.w z1 _ a hcp hzp
  have h := foldedHunt_witness c z1.2 a.w z1.1 _ a.bounds a.sat hca hza a.symBound a.repr
  generalize eh : (foldedHunt c z1.1).run z1.2 = z2 at h ⊢
  obtain ⟨hch,hzh⟩ := const_preserved c z1.2 a.w z2 _ h hca hza
  have q := foldedLinearRow_witness c z2.2 h.w z2.1 _ 15 0 (by decide) (by decide)
    (PH256.design.leak (n-1) 0) h.bounds h.sat hch hzh h.symBound h.repr
  generalize eq : (foldedLinearRow c z2.1 15 0 (PH256.design.leak (n-1) 0)).run z2.2 = z3 at q ⊢
  exact ⟨joinSym f v z z3 _ _ p
    (joinSym z.2 p.w z1 z3 _ _ a (joinSym z1.2 a.w z2 z3 _ _ h q))⟩

end PheroHash.Security.PH256Folded
