import PheroHash.Security.ExactCircuit

/-! Exact constant and signed-literal folding before SAT allocation.
A distinguished already-allocated literal c has value false. Its
negation has value true. Constant identities and equal/opposite
literal identities produce aliases, not extra CNF gates. The witness
construction preserves all previous variables, including c. -/
namespace PheroHash.Security.FoldedCircuit
open PheroHash.Encoder
open PheroHash.Security.CnfWitness
open PheroHash.Security.ExactCircuit

def foldAnd (c a b : Lit) : Build Lit :=
  if a = c then pure c else if b = c then pure c
  else if a = -c then pure b else if b = -c then pure a
  else if a = b then pure a else if a = -b then pure c
  else andPair a b

def foldXor (c a b : Lit) : Build Lit :=
  if a = c then pure b else if b = c then pure a
  else if a = -c then pure (-b) else if b = -c then pure (-a)
  else if a = b then pure c else if a = -b then pure (-c)
  else xorPair a b

def aliasWitness (f : Cnf) (v : Assignment) (r : Lit) (b : Bool)
    (hb : bounded f) (hs : satisfied f v) (hv : validLit f.vars r)
    (he : litValue v r = b) : GateWitness f v ((pure r : Build Lit).run f) b :=
  ⟨v,Nat.le_refl _,agree_refl _ _,hb,hs,hv,he⟩

def foldAnd_witness (f : Cnf) (v : Assignment) (c a b : Lit)
    (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c)
    (ha : validLit f.vars a) (hd : validLit f.vars b) (hz : litValue v c = false) :
    GateWitness f v ((foldAnd c a b).run f) (litValue v a && litValue v b) := by
  have ht : litValue v (-c) = true := by rw [lit_neg _ _ (valid_nonzero _ _ hc),hz]; rfl
  unfold foldAnd
  split
  · rename_i h
    exact aliasWitness f v c _ hb hs hc (by simp [h,hz])
  · split
    · rename_i h
      exact aliasWitness f v c _ hb hs hc (by simp [h,hz])
    · split
      · rename_i h
        exact aliasWitness f v b _ hb hs hd (by simp [h,ht])
      · split
        · rename_i h
          exact aliasWitness f v a _ hb hs ha (by simp [h,ht])
        · split
          · rename_i h
            exact aliasWitness f v a _ hb hs ha (by simp [h])
          · split
            · rename_i h
              exact aliasWitness f v c _ hb hs hc (by rw [h,lit_neg _ _ (valid_nonzero _ _ hd),hz]; cases litValue v b <;> rfl)
            · exact andPair_witness f v a b hb hs ha hd

def foldXor_witness (f : Cnf) (v : Assignment) (c a b : Lit)
    (hb : bounded f) (hs : satisfied f v) (hc : validLit f.vars c)
    (ha : validLit f.vars a) (hd : validLit f.vars b) (hz : litValue v c = false) :
    GateWitness f v ((foldXor c a b).run f) (litValue v a ^^ litValue v b) := by
  have ht : litValue v (-c) = true := by rw [lit_neg _ _ (valid_nonzero _ _ hc),hz]; rfl
  unfold foldXor
  split
  · rename_i h
    exact aliasWitness f v b _ hb hs hd (by simp [h,hz])
  · split
    · rename_i h
      exact aliasWitness f v a _ hb hs ha (by simp [h,hz])
    · split
      · rename_i h
        exact aliasWitness f v (-b) _ hb hs ((valid_neg _ _).mpr hd)
          (by rw [lit_neg _ _ (valid_nonzero _ _ hd),h,ht]; cases litValue v b <;> rfl)
      · split
        · rename_i h
          exact aliasWitness f v (-a) _ hb hs ((valid_neg _ _).mpr ha)
            (by rw [lit_neg _ _ (valid_nonzero _ _ ha),h,ht]; cases litValue v a <;> rfl)
        · split
          · rename_i h
            exact aliasWitness f v c _ hb hs hc (by simp [h,hz])
          · split
            · rename_i h
              exact aliasWitness f v (-c) _ hb hs ((valid_neg _ _).mpr hc)
                (by rw [ht,h,lit_neg _ _ (valid_nonzero _ _ hd)]; cases litValue v b <;> rfl)
            · exact xorPair_witness f v a b hb hs ha hd

def compile (c : Lit) : Expr → Build Lit
  | .leaf l => pure l
  | .neg a => fun f => let p := (compile c a).run f; (-p.1,p.2)
  | .conj a b => fun f =>
    let p := (compile c a).run f
    let q := (compile c b).run p.2
    (foldAnd c p.1 q.1).run q.2
  | .xor a b => fun f =>
    let p := (compile c a).run f
    let q := (compile c b).run p.2
    (foldXor c p.1 q.1).run q.2

noncomputable def compile_witness (c : Lit) (a : Expr) (f : Cnf) (v : Assignment)
    (hb : bounded f) (hs : satisfied f v) (ha : a.valid f.vars)
    (hc : validLit f.vars c) (hz : litValue v c = false) :
    GateWitness f v ((compile c a).run f) (a.eval v) := by
  induction a generalizing f v with
  | leaf l => exact aliasWitness f v l _ hb hs ha rfl
  | neg a ih =>
    have p := ih f v hb hs ha hc hz
    let r := (compile c a).run f
    change GateWitness f v (-r.1,r.2) _
    refine ⟨p.w,p.monotone,p.agreement,p.bounds,p.sat,(valid_neg _ _).mpr p.result_valid,?_⟩
    change litValue p.w (-r.1) = !(a.eval v)
    rw [lit_neg _ _ (valid_nonzero _ _ p.result_valid),p.value]
  | conj a b ia ib =>
    have p := ia f v hb hs ha.1 hc hz
    let r := (compile c a).run f
    have hcp := valid_mono _ _ p.monotone _ hc
    have hzp := (lit_agreeThrough _ _ _ _ p.agreement hc).trans hz
    have q := ib r.2 p.w p.bounds p.sat (b.valid_mono _ _ p.monotone ha.2) hcp hzp
    let t := (compile c b).run r.2
    have hct := valid_mono _ _ q.monotone _ hcp
    have hzt := (lit_agreeThrough _ _ _ _ q.agreement hcp).trans hzp
    have z := foldAnd_witness t.2 q.w c r.1 t.1 q.bounds q.sat hct
      (valid_mono _ _ q.monotone _ p.result_valid) q.result_valid hzt
    have e1 := lit_agreeThrough _ _ _ _ q.agreement p.result_valid
    have e2 := b.eval_agree f.vars v p.w p.agreement ha.2
    change GateWitness f v ((foldAnd c r.1 t.1).run t.2) (a.eval v && b.eval v)
    refine ⟨z.w,Nat.le_trans (Nat.le_trans p.monotone q.monotone) z.monotone,
      agree_trans _ _ _ _ _ (Nat.le_trans p.monotone q.monotone)
        (agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement) z.agreement,
      z.bounds,z.sat,z.result_valid,?_⟩
    rw [z.value,e1,p.value,q.value,e2]
  | xor a b ia ib =>
    have p := ia f v hb hs ha.1 hc hz
    let r := (compile c a).run f
    have hcp := valid_mono _ _ p.monotone _ hc
    have hzp := (lit_agreeThrough _ _ _ _ p.agreement hc).trans hz
    have q := ib r.2 p.w p.bounds p.sat (b.valid_mono _ _ p.monotone ha.2) hcp hzp
    let t := (compile c b).run r.2
    have hct := valid_mono _ _ q.monotone _ hcp
    have hzt := (lit_agreeThrough _ _ _ _ q.agreement hcp).trans hzp
    have z := foldXor_witness t.2 q.w c r.1 t.1 q.bounds q.sat hct
      (valid_mono _ _ q.monotone _ p.result_valid) q.result_valid hzt
    have e1 := lit_agreeThrough _ _ _ _ q.agreement p.result_valid
    have e2 := b.eval_agree f.vars v p.w p.agreement ha.2
    change GateWitness f v ((foldXor c r.1 t.1).run t.2) (a.eval v ^^ b.eval v)
    refine ⟨z.w,Nat.le_trans (Nat.le_trans p.monotone q.monotone) z.monotone,
      agree_trans _ _ _ _ _ (Nat.le_trans p.monotone q.monotone)
        (agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement) z.agreement,
      z.bounds,z.sat,z.result_valid,?_⟩
    rw [z.value,e1,p.value,q.value,e2]

def compileMany (c : Lit) : List Expr → Build (List Lit)
  | [] => pure []
  | a::as => fun f =>
    let p := (compile c a).run f
    let q := (compileMany c as).run p.2
    (p.1::q.1,q.2)

noncomputable def compileMany_witness (c : Lit) (xs : List Expr) (f : Cnf) (v : Assignment)
    (hb : bounded f) (hs : satisfied f v) (ha : ∀ a ∈ xs, a.valid f.vars)
    (hc : validLit f.vars c) (hz : litValue v c = false) :
    ManyWitness f v ((compileMany c xs).run f) (xs.map (Expr.eval v)) := by
  induction xs generalizing f v with
  | nil => exact ⟨v,Nat.le_refl _,agree_refl _ _,hb,hs,by intro y hy; exact False.elim (List.not_mem_nil hy),rfl⟩
  | cons a as ih =>
    let r := (compile c a).run f
    have p := compile_witness c a f v hb hs (ha a (by simp)) hc hz
    have q := ih r.2 p.w p.bounds p.sat
      (fun b h => b.valid_mono _ _ p.monotone (ha b (by simp [h])))
      (valid_mono _ _ p.monotone _ hc) ((lit_agreeThrough _ _ _ _ p.agreement hc).trans hz)
    let t := (compileMany c as).run r.2
    change ManyWitness f v (r.1::t.1,t.2) _
    refine ⟨q.w,Nat.le_trans p.monotone q.monotone,
      agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement,q.bounds,q.sat,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact valid_mono _ _ q.monotone _ p.result_valid
      · exact q.results_valid y hy
    · simp only [List.map_cons]
      rw [lit_agreeThrough _ _ _ _ q.agreement p.result_valid,p.value,q.values_agree]
      congr 1
      apply List.map_congr_left
      intro b h
      exact b.eval_agree _ _ _ p.agreement (ha b (by simp [h]))

end PheroHash.Security.FoldedCircuit
