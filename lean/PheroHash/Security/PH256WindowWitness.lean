import PheroHash.Security.PH256HuntWitness
import PheroHash.Security.CounterWitness

/-!
# Whole-window composition of the generated PH-256 encoder
-/
namespace PheroHash.Security.PH256WindowWitness
open PheroHash.Encoder
open PheroHash.Security.CnfWitness
open PheroHash.Security.PH256CnfWitness
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256Model
open PheroHash.Security.PH256Hunt
open PheroHash.Security.PH256HuntWitness
open PheroHash.Security.PH256Encoder

def anchored (first : Bool) (act : Array Lit) (f : Cnf) : Cnf :=
  if first then ((add #[act[0]!]).run f).2 else f

theorem anchored_vars (first : Bool) (act : Array Lit) (f : Cnf) :
    (anchored first act f).vars = f.vars := by cases first <;> rfl

theorem cost_append_bound (f : Cnf) (xs ys : Array Lit)
    (hx : ∀ l ∈ xs.toList, validLit f.vars l)
    (hy : ∀ l ∈ ys.toList, validLit f.vars l) :
    ∀ l ∈ (xs ++ ys).toList, validLit f.vars l := by
  intro l hl
  rw [Array.toList_append,List.mem_append] at hl
  exact hl.elim (hx l) (hy l)

structure CostWitness (f : Cnf) (v : Assignment)
    (res : Array Lit × Cnf) (cost : Array Lit) (weight : Nat) where
  w : Assignment
  agreement : agreeThrough f.vars v w
  monotone : f.vars ≤ res.2.vars
  bounds : bounded res.2
  sat : satisfied res.2 w
  costBound : ∀ l ∈ res.1.toList, validLit res.2.vars l
  costCount : res.1.toList.countP (litValue w) = cost.toList.countP (litValue v) + weight

structure ReactWitness (f : Cnf) (v : Assignment) (act : Array Lit)
    (res : Array Lit × Cnf) (cost : Array Lit) (d : S)
    extends CostWitness f v res cost (2 * activeReact d) where
  actBound : ∀ l ∈ act.toList, validLit res.2.vars l
  actValues : act.toList.map (litValue w) =
      (List.range 64).map fun c => active (cellView d (Fin.ofNat 64 c))

/-- The first-round anchor and duplicated weight entries preserve the
actual cell activity, and record exactly twice the React active count. -/
theorem reactStep_witness (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (cost : Array Lit) (first : Bool)
    (hb : bounded f) (hs : satisfied f v) (hr : represents v s d)
    (hbound : symBounded f s)
    (hc : ∀ l ∈ cost.toList, validLit f.vars l)
    (hanchor : first = true → cellActive d (0,0) = true)
    (a : Array Lit × Cnf) (ea : (PH256Encoder.cellOr s).run f = a) :
    Nonempty (ReactWitness f v a.1 (cost ++ a.1 ++ a.1,anchored first a.1 a.2) cost d) := by
  have h := cellOr_witness f v s d hb hs hr hbound
  dsimp only at h
  rw [ea] at h
  obtain ⟨w,he,hm,hb',hs',ha,hval⟩ := h
  have hpres : bounded (anchored first a.1 a.2) ∧ satisfied (anchored first a.1 a.2) w := by
    cases first with
    | false => exact ⟨hb',hs'⟩
    | true =>
      apply anchor_witness a.2 w a.1 d hb' hs' ha hval
      exact hanchor rfl
  have hu : ∀ l ∈ cost.toList, validLit (anchored first a.1 a.2).vars l := by
    rw [anchored_vars]
    exact fun l hl => valid_mono _ _ hm _ (hc l hl)
  have ha' : ∀ l ∈ a.1.toList, validLit (anchored first a.1 a.2).vars l := by
    rw [anchored_vars]
    exact ha
  refine ⟨⟨⟨w,he,by simpa only [anchored_vars] using hm,hpres.1,hpres.2,
    cost_append_bound _ _ _ (cost_append_bound _ _ _ hu ha') ha',?_⟩,ha',hval⟩⟩
  change (cost ++ a.1 ++ a.1).toList.countP (litValue w) = _
  rw [Array.toList_append,Array.toList_append,List.countP_append,List.countP_append,
    weight_agreeThrough f v w cost hc he,activity_weight _ _ _ hval]
  omega

structure NextWitness (f : Cnf) (v : Assignment)
    (res : (Sym × Array Lit) × Cnf) (cost : Array Lit) (weight : Nat)
    (d : S) where
  w : Assignment
  agreement : agreeThrough f.vars v w
  monotone : f.vars ≤ res.2.vars
  bounds : bounded res.2
  sat : satisfied res.2 w
  costBound : ∀ l ∈ res.1.2.toList, validLit res.2.vars l
  costCount : res.1.2.toList.countP (litValue w) = cost.toList.countP (litValue v) + weight
  symBound : symBounded res.2 res.1.1
  repr : represents w res.1.1 d

/-- Compose the allocator, post-React propagation and activity equality.
The final assignment preserves every earlier variable, including costs. -/
theorem nextStep_join (f : Cnf) (v : Assignment) (act : Array Lit)
    (u : Array Lit) (r : Nat) (o : RoundObservation) (d : S)
    (hr : roundOK r o d)
    (hact : ∀ l ∈ act.toList, validLit f.vars l)
    (hval : act.toList.map (litValue v) =
        (List.range 64).map fun c => active (cellView o.a (Fin.ofNat 64 c)))
    (hc : ∀ l ∈ u.toList, validLit f.vars l)
    (e : Sym × Cnf) (v' : Assignment) (em : f.vars ≤ e.2.vars)
    (ea : agreeThrough f.vars v v')
    (eb : symBounded e.2 e.1) (er : represents v' e.1 o.b)
    (next : (Sym × Array Lit) × Cnf)
    (q : ForwardWitness e.2 v' next (PH256Hull.lin r (PH256Hunt.traceStage o.b o.z 8)) u (huntCost o.b o.z))
    (out : Array Lit × Cnf) (eo : (PH256Encoder.cellOr e.1).run next.2 = out) :
    Nonempty (NextWitness f v (next.1,((PH256Encoder.matchActivity act out.1).run out.2).2)
      u (huntCost o.b o.z) d) := by
  have eb' : symBounded next.2 e.1 :=
    fun l hl => valid_mono _ _ q.monotone _ (eb l hl)
  have er' := represents_agreeThrough e.2 v' q.w e.1 o.b eb er q.agreement
  have h := cellOr_witness next.2 q.w e.1 o.b q.bounds q.sat er' eb'
  dsimp only at h
  rw [eo] at h
  obtain ⟨w,he,hm,hb,hs,ho,hout⟩ := h
  have m1 := Nat.le_trans em q.monotone
  have m2 := Nat.le_trans m1 hm
  have a1 := agree_trans _ _ _ _ _ em ea q.agreement
  have a2 := agree_trans _ _ _ _ _ m1 a1 he
  have hact' : ∀ l ∈ act.toList, validLit out.2.vars l :=
    fun l hl => valid_mono _ _ m2 _ (hact l hl)
  have hval' := (activity_agreeThrough f v w act hact a2).trans hval
  have hmact : ∀ i < 64, litValue w act[i]! = litValue w out.1[i]! := by
    intro i hi
    rw [activity_at w act o.a hval' ⟨i,hi⟩,activity_at w out.1 o.b hout ⟨i,hi⟩]
    exact hr.1 (indexCell ⟨i,hi⟩)
  have hmatch := matchActivity_witness out.2 w act out.1 hb hs
    (activity_size _ _ _ hval') (activity_size _ _ _ hout) hact' ho hmact
  have ev : ((PH256Encoder.matchActivity act out.1).run out.2).2.vars = out.2.vars := by rw [matchActivity_shape]
  refine ⟨⟨w,a2,by rw [ev]; exact m2,hmatch.1,hmatch.2,?_,?_,?_,?_⟩⟩
  · intro l hl
    rw [ev]
    exact valid_mono _ _ hm _ (q.costBound l hl)
  · change next.1.2.toList.countP (litValue w) = _
    rw [weight_agreeThrough next.2 q.w w next.1.2 q.costBound he,q.costCount,
      weight_agreeThrough f v v' u hc ea]
  · intro l hl
    rw [ev]
    exact valid_mono _ _ hm _ (q.symBound l hl)
  · rw [hr.2.2]
    exact represents_agreeThrough next.2 q.w w next.1.1 _ q.symBound q.repr he

theorem nextStep_shape (f : Cnf) (r : Nat) (act u : Array Lit) :
    (nextStep r act u).run f =
      let e := (freshN 1024).run f
      let next := (PH256Encoder.symForward e.1 r u).run e.2
      let out := (PH256Encoder.cellOr e.1).run next.2
      (next.1,((PH256Encoder.matchActivity act out.1).run out.2).2) := rfl

theorem nextStep_witness (f : Cnf) (v : Assignment) (act u : Array Lit)
    (r : Nat) (o : RoundObservation) (d : S)
    (hr : roundOK r o d) (hb : bounded f) (hs : satisfied f v)
    (hact : ∀ l ∈ act.toList, validLit f.vars l)
    (hval : act.toList.map (litValue v) =
        (List.range 64).map fun c => active (cellView o.a (Fin.ofNat 64 c)))
    (hc : ∀ l ∈ u.toList, validLit f.vars l) :
    Nonempty (NextWitness f v ((nextStep r act u).run f) u (huntCost o.b o.z) d) := by
  have h := initial_witness f v o.b hb hs
  dsimp only at h
  have em : f.vars ≤ ((freshN 1024).run f).2.vars := by rw [freshN_vars]; omega
  rw [nextStep_shape]
  generalize ee : (freshN 1024).run f = e at h em ⊢
  obtain ⟨v',ea,eb,es,ebound,er⟩ := h
  have ec : ∀ l ∈ u.toList, validLit e.2.vars l :=
    fun l hl => valid_mono _ _ em _ (hc l hl)
  have p := symHunt_witness e.2 v' e.1 u o.b o.z eb es ebound er hr.2.1 ec
  generalize eh : (symHunt e.1 u).run e.2 = h at p
  have q := PH256LinearWitness.linearTail_witness h.2 p.w h.1.1
    (traceStage o.b o.z 8) r p.bounds p.sat p.symBound p.repr
  generalize el : (linearTail h.1.1 r).run h.2 = l at q
  have fw := symForward_witness e.2 v' e.1 u o.b o.z r h l eh el p q
  dsimp only
  generalize en : (PH256Encoder.symForward e.1 r u).run e.2 = next at fw ⊢
  generalize eo : (PH256Encoder.cellOr e.1).run next.2 = out
  exact nextStep_join f v act u r o d hr hact hval hc e v' em ea ebound er next fw out eo

/-- Recursive window weight, with no Hunt weight after the last React. -/
def traceCost : Nat → (Nat → RoundObservation) → Nat
  | 0, _ => 0
  | 1, obs => 2 * activeReact (obs 0).a
  | n+2, obs => 2 * activeReact (obs 0).a + huntCost (obs 0).b (obs 0).z +
      traceCost (n+1) (fun i => obs (i+1))

theorem window_zero (f : Cnf) (r : Nat) (first : Bool) (a : Sym) (u : Array Lit) :
    (window r first a u 0).run f = (u,f) := rfl

theorem window_one (f : Cnf) (r : Nat) (first : Bool) (a : Sym) (u : Array Lit) :
    (window r first a u 1).run f =
      let act := (PH256Encoder.cellOr a).run f
      (u ++ act.1 ++ act.1, anchored first act.1 act.2) := rfl

theorem window_more (f : Cnf) (r n : Nat) (first : Bool) (a : Sym) (u : Array Lit) :
    (window r first a u (n+2)).run f =
      let act := (PH256Encoder.cellOr a).run f
      let next := (nextStep r act.1 (u ++ act.1 ++ act.1)).run (anchored first act.1 act.2)
      (window (r+1) false next.1.1 next.1.2 (n+1)).run next.2 := rfl

/-- Every admitted semantic trace over an arbitrary window admits a
satisfying extension of the generated pre-counter CNF, with exact weight. -/
theorem window_witness (n r : Nat) (first : Bool) (a : Sym) (u : Array Lit)
    (f : Cnf) (v : Assignment) (obs : Nat → RoundObservation)
    (hb : bounded f) (hs : satisfied f v)
    (ha : symBounded f a) (hr : represents v a (obs 0).a)
    (hc : ∀ l ∈ u.toList, validLit f.vars l)
    (hanchor : first = true → cellActive (obs 0).a (0,0) = true)
    (hok : ∀ i, roundOK (r+i) (obs i) (obs (i+1)).a) :
    Nonempty (CostWitness f v ((window r first a u n).run f) u (traceCost n obs)) := by
  induction n generalizing r first a u f v obs with
  | zero =>
    rw [window_zero]
    exact ⟨⟨v,agree_refl _ _,Nat.le_refl _,hb,hs,hc,by simp [traceCost]⟩⟩
  | succ n ih =>
    cases n with
    | zero =>
      rw [window_one]
      dsimp only
      generalize ee : (PH256Encoder.cellOr a).run f = act
      obtain ⟨p⟩ := reactStep_witness f v a (obs 0).a u first hb hs hr ha hc hanchor act ee
      exact ⟨p.toCostWitness⟩
    | succ m =>
      rw [window_more]
      dsimp only
      generalize ee : (PH256Encoder.cellOr a).run f = act
      obtain ⟨p⟩ := reactStep_witness f v a (obs 0).a u first hb hs hr ha hc hanchor act ee
      have hround : roundOK r (obs 0) (obs 1).a := by simpa using hok 0
      have hnext := nextStep_witness (anchored first act.1 act.2) p.w act.1
        (u ++ act.1 ++ act.1) r (obs 0) (obs 1).a hround p.bounds p.sat
        p.actBound p.actValues p.costBound
      generalize en : (nextStep r act.1 (u ++ act.1 ++ act.1)).run (anchored first act.1 act.2) = next at hnext ⊢
      obtain ⟨q⟩ := hnext
      have hshift : ∀ i, roundOK (r+1+i) (obs (i+1)) (obs (i+1+1)).a := by
        intro i
        simpa only [show r+1+i = r+(i+1) by omega] using hok (i+1)
      obtain ⟨t⟩ := ih (r+1) false next.1.1 next.1.2 next.2 q.w
        (fun i => obs (i+1)) q.bounds q.sat q.symBound q.repr q.costBound
        (fun h => Bool.noConfusion h) hshift
      refine ⟨⟨t.w,agree_trans _ _ _ _ _ (Nat.le_trans p.monotone q.monotone)
        (agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement) t.agreement,
        Nat.le_trans (Nat.le_trans p.monotone q.monotone) t.monotone,
        t.bounds,t.sat,t.costBound,?_⟩⟩
      rw [t.costCount,q.costCount,p.costCount]
      simp only [traceCost]
      omega

theorem traceCost_exact (n : Nat) (obs : Nat → RoundObservation) :
    traceCost n obs = windowCost n obs := by
  induction n generalizing obs with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [traceCost,windowCost,List.range_succ]
    | succ m =>
      rw [traceCost,ih]
      unfold windowCost
      rw [show m+1+1-1 = m+1 by omega, show m+1-1 = m by omega]
      rw [List.range_succ_eq_map (n := m+1)]
      rw [List.range_succ_eq_map (n := m)]
      simp only [List.map_cons,List.map_map,List.sum_cons,Function.comp_def,Nat.succ_eq_add_one]
      omega

theorem model_shape (f : Cnf) (n r k : Nat) :
    (PH256Encoder.model n r k).run f =
      let a := (freshN 1024).run f
      let w := (window r true a.1 #[] n).run a.2
      let c := (atMost w.1 k).run w.2
      (w.1,c.2) := rfl

/-- Formal semantic-to-formula coverage, including arbitrary round ranges,
the initial anchor, every emitted clause, and the exact weight counter. -/
theorem admitted_formula_sat (n r k : Nat) (obs : Nat → RoundObservation)
    (hanchor : cellActive (obs 0).a (0,0) = true)
    (hok : ∀ i, roundOK (r+i) (obs i) (obs (i+1)).a)
    (hcost : windowCost n obs ≤ k) :
    ∃ v, Std.Sat.CNF.Sat v (toCNF ((PH256Encoder.model n r k).run {}).2) := by
  let f : Cnf := {}
  let v : Assignment := fun _ => false
  have hb : bounded f := by simp [bounded,f]
  have hs : satisfied f v := by simp [satisfied,f]
  have hi := initial_witness f v (obs 0).a hb hs
  dsimp only at hi
  change ∃ v, Std.Sat.CNF.Sat v (toCNF ((PH256Encoder.model n r k).run f).2)
  rw [model_shape]
  dsimp only
  generalize ea : (freshN 1024).run f = a at hi ⊢
  obtain ⟨v',_,ha,hs',hc,hr⟩ := hi
  have hw := window_witness n r true a.1 #[] a.2 v' obs ha hs' hc hr
    (by simp) (fun _ => hanchor) hok
  generalize ew : (window r true a.1 #[] n).run a.2 = w at hw ⊢
  obtain ⟨p⟩ := hw
  have hweight : w.1.toList.countP (litValue p.w) ≤ k := by
    rw [p.costCount,traceCost_exact]
    simpa using hcost
  obtain ⟨v'',_,_,hcb,hcs⟩ := CounterWitness.atMost_witness w.2 p.w w.1 k p.bounds p.sat p.costBound hweight
  exact ⟨satAssignment v'', witness_toCNF _ _ hcb hcs⟩

/-- The actual nonzero differential window is covered by the exact
generated CNF, with no probabilistic assumptions. -/
theorem actual_formula_sat (n r w : Nat) (d x : S)
    (hd : d ≠ fun _ _ => false)
    (hc : windowCost n (fun i => observation r i d x) ≤ w-1) :
    ∃ v, Std.Sat.CNF.Sat v (PH256Encoder.formula n r w) := by
  obtain ⟨obs,ha,hok,hw⟩ := actual_window_admitted r n d x hd
  exact admitted_formula_sat n r (w-1) obs ha hok (hw ▸ hc)

/-- A checked LRAT certificate therefore excludes low model-weight
*realized* differential windows, not just abstract trails. This does
not interpret model weight as a differential probability bound. -/
theorem actual_weight_lower_bound (n r w : Nat) (cert : String)
    (hp : PH256Encoder.check n r w cert = true) (hw : 0 < w)
    (d x : S) (hd : d ≠ fun _ _ => false) :
    w ≤ windowCost n (fun i => observation r i d x) := by
  apply Classical.byContradiction
  intro h
  have hc : windowCost n (fun i => observation r i d x) ≤ w-1 := by omega
  obtain ⟨v,hv⟩ := actual_formula_sat n r w d x hd hc
  change Std.Sat.CNF.eval v (PH256Encoder.formula n r w) = true at hv
  rw [PH256Encoder.check_sound n r w cert hp v] at hv
  contradiction

end PheroHash.Security.PH256WindowWitness
