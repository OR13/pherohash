import PheroHash.Security.CnfWitness

/-! Constructive CNF witnesses for exact Boolean circuits (as opposed
to relaxed activity or difference variables). All leaf literals are
already allocated. Negation is a signed literal; AND is a negated OR
of negated inputs, and XOR uses the existing exact pair gadget. -/
namespace PheroHash.Security.ExactCircuit
open PheroHash.Encoder
open PheroHash.Security.CnfWitness

inductive Expr where
  | leaf (l : Lit)
  | neg (a : Expr)
  | conj (a b : Expr)
  | xor (a b : Expr)
  deriving Inhabited

def Expr.eval (v : Assignment) : Expr → Bool
  | .leaf l => litValue v l
  | .neg a => !(a.eval v)
  | .conj a b => a.eval v && b.eval v
  | .xor a b => a.eval v ^^ b.eval v

def Expr.valid (n : Nat) : Expr → Prop
  | .leaf l => validLit n l
  | .neg a => a.valid n
  | .conj a b | .xor a b => a.valid n ∧ b.valid n

theorem Expr.valid_mono (a : Expr) (n m : Nat) (h : n ≤ m)
    (hv : a.valid n) : a.valid m := by
  induction a with
  | leaf l => exact CnfWitness.valid_mono _ _ h _ hv
  | neg a ih => exact ih hv
  | conj a b ia ib => exact ⟨ia hv.1,ib hv.2⟩
  | xor a b ia ib => exact ⟨ia hv.1,ib hv.2⟩

theorem Expr.eval_agree (a : Expr) (n : Nat) (v w : Assignment)
    (he : agreeThrough n v w) (hv : a.valid n) : a.eval w = a.eval v := by
  induction a with
  | leaf l => exact lit_agreeThrough _ _ _ _ he hv
  | neg a ih => exact congrArg Bool.not (ih hv)
  | conj a b ia ib => simp only [Expr.eval,ia hv.1,ib hv.2]
  | xor a b ia ib => simp only [Expr.eval,ia hv.1,ib hv.2]

def andPair (a b : Lit) : Build Lit := fun f =>
  let r := (orLit #[-a,-b]).run f
  (-r.1,r.2)

theorem andPair_shape (f : Cnf) (a b : Lit) :
    (andPair a b).run f = (-((orLit #[-a,-b]).run f).1, ((orLit #[-a,-b]).run f).2) := rfl

def andPair_witness (f : Cnf) (v : Assignment) (a b : Lit)
    (hb : bounded f) (hs : satisfied f v)
    (ha : validLit f.vars a) (hc : validLit f.vars b) :
    GateWitness f v ((andPair a b).run f) (litValue v a && litValue v b) := by
  let r := (orLit #[-a,-b]).run f
  have hvalid : ∀ l ∈ (#[-a,-b] : Array Lit).toList, validLit f.vars l := by
    intro l hl
    change l ∈ [-a,-b] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact (valid_neg _ _).mpr ha
    · exact (valid_neg _ _).mpr hc
  have p := or_witness f v #[-a,-b] hb hs hvalid
  change GateWitness f v (-r.1,r.2) _
  refine ⟨p.w,p.monotone,p.agreement,p.bounds,p.sat,(valid_neg _ _).mpr p.result_valid,?_⟩
  change litValue p.w (-r.1) = _
  rw [lit_neg _ _ (valid_nonzero _ _ p.result_valid),p.value]
  change (!(([-a,-b].map (litValue v)).any id)) = (litValue v a && litValue v b)
  simp only [List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false,
    lit_neg _ _ (valid_nonzero _ _ ha),lit_neg _ _ (valid_nonzero _ _ hc)]
  cases litValue v a <;> cases litValue v b <;> rfl

def compile : Expr → Build Lit
  | .leaf l => pure l
  | .neg a => fun f =>
    let p := (compile a).run f
    (-p.1,p.2)
  | .conj a b => fun f =>
    let p := (compile a).run f
    let q := (compile b).run p.2
    (andPair p.1 q.1).run q.2
  | .xor a b => fun f =>
    let p := (compile a).run f
    let q := (compile b).run p.2
    (xorPair p.1 q.1).run q.2

/-- Compile any expression over already allocated literals; the actual
CNF has a satisfying extension whose output evaluates to that expression. -/
noncomputable def compile_witness (a : Expr) (f : Cnf) (v : Assignment)
    (hb : bounded f) (hs : satisfied f v) (ha : a.valid f.vars) :
    GateWitness f v ((compile a).run f) (a.eval v) := by
  induction a generalizing f v with
  | leaf l => exact ⟨v,Nat.le_refl _,agree_refl _ _,hb,hs,ha,rfl⟩
  | neg a ih =>
    have p := ih f v hb hs ha
    let r := (compile a).run f
    change GateWitness f v (-r.1,r.2) _
    refine ⟨p.w,p.monotone,p.agreement,p.bounds,p.sat,(valid_neg _ _).mpr p.result_valid,?_⟩
    change litValue p.w (-r.1) = !(a.eval v)
    rw [lit_neg _ _ (valid_nonzero _ _ p.result_valid),p.value]
  | conj a b ia ib =>
    have p := ia f v hb hs ha.1
    let r := (compile a).run f
    have q := ib r.2 p.w p.bounds p.sat (b.valid_mono _ _ p.monotone ha.2)
    let t := (compile b).run r.2
    have z := andPair_witness t.2 q.w r.1 t.1 q.bounds q.sat
      (valid_mono _ _ q.monotone _ p.result_valid) q.result_valid
    have e1 := lit_agreeThrough _ _ _ _ q.agreement p.result_valid
    have e2 := b.eval_agree f.vars v p.w p.agreement ha.2
    change GateWitness f v ((andPair r.1 t.1).run t.2) (a.eval v && b.eval v)
    refine ⟨z.w,Nat.le_trans (Nat.le_trans p.monotone q.monotone) z.monotone,
      agree_trans _ _ _ _ _ (Nat.le_trans p.monotone q.monotone)
        (agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement) z.agreement,
      z.bounds,z.sat,z.result_valid,?_⟩
    rw [z.value,e1,p.value,q.value,e2]
  | xor a b ia ib =>
    have p := ia f v hb hs ha.1
    let r := (compile a).run f
    have q := ib r.2 p.w p.bounds p.sat (b.valid_mono _ _ p.monotone ha.2)
    let t := (compile b).run r.2
    have z := xorPair_witness t.2 q.w r.1 t.1 q.bounds q.sat
      (valid_mono _ _ q.monotone _ p.result_valid) q.result_valid
    have e1 := lit_agreeThrough _ _ _ _ q.agreement p.result_valid
    have e2 := b.eval_agree f.vars v p.w p.agreement ha.2
    change GateWitness f v ((xorPair r.1 t.1).run t.2) (a.eval v ^^ b.eval v)
    refine ⟨z.w,Nat.le_trans (Nat.le_trans p.monotone q.monotone) z.monotone,
      agree_trans _ _ _ _ _ (Nat.le_trans p.monotone q.monotone)
        (agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement) z.agreement,
      z.bounds,z.sat,z.result_valid,?_⟩
    rw [z.value,e1,p.value,q.value,e2]

def compileMany : List Expr → Build (List Lit)
  | [] => pure []
  | a::as => fun f =>
    let p := (compile a).run f
    let q := (compileMany as).run p.2
    (p.1::q.1,q.2)

noncomputable def compileMany_witness (xs : List Expr) (f : Cnf) (v : Assignment)
    (hb : bounded f) (hs : satisfied f v) (ha : ∀ a ∈ xs, a.valid f.vars) :
    ManyWitness f v ((compileMany xs).run f) (xs.map (Expr.eval v)) := by
  induction xs generalizing f v with
  | nil => exact ⟨v,Nat.le_refl _,agree_refl _ _,hb,hs,by intro y hy; exact False.elim (List.not_mem_nil hy),rfl⟩
  | cons a as ih =>
    let r := (compile a).run f
    have p := compile_witness a f v hb hs (ha a (by simp))
    have q := ih r.2 p.w p.bounds p.sat
      (fun b h => b.valid_mono _ _ p.monotone (ha b (by simp [h])))
    let t := (compileMany as).run r.2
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

end PheroHash.Security.ExactCircuit
