import PheroHash.Security.PH256LinearWitness
import PheroHash.Security.PH256Model

/-!
# Constructive Hunt encoder witnesses

The fixed schedule stores previous gate results from the exact reader
cell. Each successive tie preserves prior assignments and disables a
charge if the repeated read imposes a shared constraint.
-/
namespace PheroHash.Security.PH256HuntWitness
open PheroHash.Encoder
open PheroHash.General
open PheroHash.Security.PH256React
open PheroHash.Security.CnfWitness
open PheroHash.Security.PH256CnfWitness

open PheroHash.Security.PH256Encoder
open PheroHash.Security.PH256Hunt
open PheroHash.Security.PH256Model

def tieBound (n : Nat) (t : TieOperand) : Prop :=
  validLit n t.mine ∧ validLit n t.theirs ∧ validLit n t.theirOther ∧ validLit n t.theirZ

def notTied (v : Assignment) (t : TieOperand) : Bool :=
  litValue v t.mine || !litValue v t.theirs || !litValue v t.theirOther

def tieCondition (v : Assignment) (z : Bool) (t : TieOperand) : Prop :=
  (notTied v t || (if t.opposite then z ^^ litValue v t.theirZ
    else !(z ^^ litValue v t.theirZ))) = true

def foldCharge (v : Assignment) (charge : Bool) (ts : List TieOperand) : Bool :=
  ts.foldl (fun q t => q && notTied v t) charge

theorem tieBound_mono (n m : Nat) (hn : n ≤ m) (t : TieOperand) (h : tieBound n t) :
    tieBound m t :=
  ⟨valid_mono _ _ hn _ h.1,valid_mono _ _ hn _ h.2.1,
   valid_mono _ _ hn _ h.2.2.1,valid_mono _ _ hn _ h.2.2.2⟩

theorem notTied_agree (n : Nat) (v w : Assignment) (t : TieOperand)
    (h : tieBound n t) (he : agreeThrough n v w) : notTied w t = notTied v t := by
  unfold notTied
  rw [lit_agreeThrough _ _ _ _ he h.1,lit_agreeThrough _ _ _ _ he h.2.1,
    lit_agreeThrough _ _ _ _ he h.2.2.1]

theorem tieCondition_agree (n : Nat) (v w : Assignment) (z : Bool) (t : TieOperand)
    (h : tieBound n t) (he : agreeThrough n v w) :
    tieCondition w z t ↔ tieCondition v z t := by
  unfold tieCondition
  rw [notTied_agree _ _ _ _ h he,lit_agreeThrough _ _ _ _ he h.2.2.2]

theorem foldCharge_agree (n : Nat) (v w : Assignment) (charge : Bool) (ts : List TieOperand)
    (ht : ∀ t ∈ ts, tieBound n t) (he : agreeThrough n v w) :
    foldCharge w charge ts = foldCharge v charge ts := by
  unfold foldCharge
  induction ts generalizing charge with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons]
    rw [notTied_agree _ _ _ _ (ht t (by simp)) he]
    exact ih _ (fun t ht' => ht t (by simp [ht']))

noncomputable def applyTies_witness (f : Cnf) (v : Assignment) (z charge : Lit)
    (ts : List TieOperand) (hb : bounded f) (hs : satisfied f v)
    (hz : validLit f.vars z) (hc : validLit f.vars charge)
    (ht : ∀ t ∈ ts, tieBound f.vars t)
    (hsem : ∀ t ∈ ts, tieCondition v (litValue v z) t) :
    GateWitness f v ((applyTies z charge ts).run f) (foldCharge v (litValue v charge) ts) := by
  induction ts generalizing f v charge with
  | nil => exact ⟨v,Nat.le_refl _,agree_refl _ _,hb,hs,hc,rfl⟩
  | cons t ts ih =>
    have h := ht t (by simp)
    let p := tiedCharge_witness f v t.mine t.theirs t.theirOther z t.theirZ charge t.opposite
      hb hs h.1 h.2.1 h.2.2.1 hz h.2.2.2 hc (hsem t (by simp))
    let r := (tiedCharge t.mine t.theirs t.theirOther z t.theirZ charge t.opposite).run f
    let q := ih r.2 p.w r.1 p.bounds p.sat (valid_mono _ _ p.monotone _ hz)
      p.result_valid (fun a ha => tieBound_mono _ _ p.monotone _ (ht a (by simp [ha])))
      (fun a ha => by rw [lit_agreeThrough _ _ _ _ p.agreement hz,
        tieCondition_agree _ _ _ _ _ (ht a (by simp [ha])) p.agreement]
                      exact hsem a (by simp [ha]))
    have hv : foldCharge p.w (litValue p.w r.1) ts = foldCharge v (litValue v charge) (t::ts) := by
      rw [p.value]
      change foldCharge p.w (litValue v charge && notTied v t) ts = _
      rw [foldCharge_agree _ _ _ _ _ (fun a ha => ht a (by simp [ha])) p.agreement]
      rfl
    change GateWitness f v ((applyTies z r.1 ts).run r.2) _
    exact ⟨q.w,Nat.le_trans p.monotone q.monotone,
      agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement,q.bounds,q.sat,q.result_valid,
      q.value.trans hv⟩

structure CellWitness (f : Cnf) (v : Assignment) (res : GateRead × Cnf)
    (sp : GateSpec) (z : Bool) where
  w : Assignment
  agreement : agreeThrough f.vars v w
  monotone : f.vars ≤ res.2.vars
  bounds : bounded res.2
  sat : satisfied res.2 w
  validP : validLit res.2.vars res.1.p
  validO : validLit res.2.vars res.1.o
  validZ : validLit res.2.vars res.1.z
  validPrey : validLit res.2.vars res.1.newPrey
  validCharge : validLit res.2.vars res.1.charge
  pValue : litValue w res.1.p = litValue v sp.p
  oValue : litValue w res.1.o = litValue v sp.o
  zValue : litValue w res.1.z = z
  preyValue : litValue w res.1.newPrey = (litValue v sp.prey ^^ z)
  chargeValue : litValue w res.1.charge = foldCharge v (litValue v sp.p || litValue v sp.o) sp.ties

def specBound (n : Nat) (sp : GateSpec) : Prop :=
  validLit n sp.p ∧ validLit n sp.o ∧ validLit n sp.prey ∧
    ∀ t ∈ sp.ties, tieBound n t

def specOK (v : Assignment) (sp : GateSpec) (z : Bool) : Prop :=
  (z = true → (litValue v sp.p || litValue v sp.o) = true) ∧
    ∀ t ∈ sp.ties, tieCondition v z t

/-- Actual Hunt cell construction from any semantically permitted
gate difference; all tie clauses and reduced charge are preserved. -/
noncomputable def huntCell_witness (f : Cnf) (v : Assignment) (sp : GateSpec) (z : Bool)
    (hb : bounded f) (hs : satisfied f v) (hbound : specBound f.vars sp)
    (hok : specOK v sp z) :
    CellWitness f v ((huntCell sp).run f) sp z := by
  let r1 := (orLit #[sp.p,sp.o]).run f
  let p1 := or_witness f v #[sp.p,sp.o] hb hs (by
    intro l hl; change l ∈ [sp.p,sp.o] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact hbound.1
    · exact hbound.2.1)
  have hv1 : litValue p1.w r1.1 = (litValue v sp.p || litValue v sp.o) := by
    rw [p1.value]
    simp only [List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false]
  let r2 := (maybe #[r1.1]).run r1.2
  let p2 := maybe_witness r1.2 p1.w #[r1.1] z p1.bounds p1.sat (by
    intro l h; change l ∈ [r1.1] at h; rw [List.mem_singleton] at h; rw [h]; exact p1.result_valid)
    (by intro hz; simp only [List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false]
        exact hv1.trans (hok.1 hz))
  let p12 := composeWitness f v r1 r2 _ _ p1 p2
  let r3 := (applyTies r2.1 r1.1 sp.ties).run r2.2
  let p3 := applyTies_witness r2.2 p2.w r2.1 r1.1 sp.ties p2.bounds p2.sat p2.result_valid
    (valid_mono _ _ p2.monotone _ p1.result_valid)
    (fun t ht => tieBound_mono _ _ p12.monotone _ (hbound.2.2.2 t ht))
    (fun t ht => by
      rw [p2.value,tieCondition_agree f.vars v p2.w z t (hbound.2.2.2 t ht) p12.agreement]
      exact hok.2 t ht)
  let p123 := composeWitness f v r2 r3 _ _ p12 p3
  have hcharge : litValue p3.w r3.1 =
      foldCharge v (litValue v sp.p || litValue v sp.o) sp.ties := by
    rw [p3.value,lit_agreeThrough _ _ _ _ p2.agreement p1.result_valid,hv1]
    exact foldCharge_agree _ _ _ _ _ hbound.2.2.2 p12.agreement
  let r4 := (xorPair sp.prey r2.1).run r3.2
  let p4 := xorPair_witness r3.2 p3.w sp.prey r2.1 p3.bounds p3.sat
    (valid_mono _ _ p123.monotone _ hbound.2.2.1)
    (valid_mono _ _ p3.monotone _ p2.result_valid)
  let p1234 := composeWitness f v r3 r4 _ _ p123 p4
  have hz3 : litValue p3.w r2.1 = z :=
    (lit_agreeThrough _ _ _ _ p3.agreement p2.result_valid).trans p2.value
  have hprey : litValue p4.w r4.1 = (litValue v sp.prey ^^ z) := by
    rw [p4.value,lit_agreeThrough f.vars v p3.w sp.prey p123.agreement hbound.2.2.1,hz3]
  change CellWitness f v (⟨sp.p,sp.o,r2.1,r4.1,r3.1⟩,r4.2) sp z
  exact ⟨p4.w,p1234.agreement,p1234.monotone,p4.bounds,p4.sat,
    valid_mono _ _ p1234.monotone _ hbound.1,
    valid_mono _ _ p1234.monotone _ hbound.2.1,
    valid_mono _ _ (Nat.le_trans p3.monotone p4.monotone) _ p2.result_valid,
    p4.result_valid,valid_mono _ _ p4.monotone _ p3.result_valid,
    lit_agreeThrough _ _ _ _ p1234.agreement hbound.1,
    lit_agreeThrough _ _ _ _ p1234.agreement hbound.2.1,
    (lit_agreeThrough _ _ _ _ p4.agreement (valid_mono _ _ p3.monotone _ p2.result_valid)).trans hz3,
    hprey,(lit_agreeThrough _ _ _ _ p4.agreement p3.result_valid).trans hcharge⟩


def readBound (n : Nat) (g : GateRead) : Prop :=
  validLit n g.p ∧ validLit n g.o ∧ validLit n g.z ∧
    validLit n g.newPrey ∧ validLit n g.charge

def readMatch (v w : Assignment) (g : GateRead) (sp : GateSpec) (z : Bool) : Prop :=
  litValue w g.p = litValue v sp.p ∧ litValue w g.o = litValue v sp.o ∧
    litValue w g.z = z ∧ litValue w g.newPrey = (litValue v sp.prey ^^ z) ∧
    litValue w g.charge = foldCharge v (litValue v sp.p || litValue v sp.o) sp.ties

theorem readBound_mono (n m : Nat) (h : n ≤ m) (g : GateRead) (hg : readBound n g) :
    readBound m g :=
  ⟨valid_mono _ _ h _ hg.1,valid_mono _ _ h _ hg.2.1,valid_mono _ _ h _ hg.2.2.1,
    valid_mono _ _ h _ hg.2.2.2.1,valid_mono _ _ h _ hg.2.2.2.2⟩

theorem readMatch_extend (n : Nat) (v w u : Assignment) (g : GateRead) (sp : GateSpec) (z : Bool)
    (h : readMatch v w g sp z) (hb : readBound n g) (he : agreeThrough n w u) :
    readMatch v u g sp z := by
  unfold readMatch at h ⊢
  rw [lit_agreeThrough _ _ _ _ he hb.1,lit_agreeThrough _ _ _ _ he hb.2.1,
    lit_agreeThrough _ _ _ _ he hb.2.2.1,lit_agreeThrough _ _ _ _ he hb.2.2.2.1,
    lit_agreeThrough _ _ _ _ he hb.2.2.2.2]
  exact h

theorem readMatch_baseAgree (n : Nat) (v v' w : Assignment) (g : GateRead)
    (sp : GateSpec) (z : Bool) (h : readMatch v' w g sp z)
    (hb : specBound n sp) (he : agreeThrough n v v') :
    readMatch v w g sp z := by
  unfold readMatch at h ⊢
  rw [lit_agreeThrough _ _ _ _ he hb.1,lit_agreeThrough _ _ _ _ he hb.2.1,
    lit_agreeThrough _ _ _ _ he hb.2.2.1,
    foldCharge_agree n v v' _ _ hb.2.2.2 he] at h
  exact h

theorem specBound_mono (n m : Nat) (h : n ≤ m) (sp : GateSpec) (hb : specBound n sp) :
    specBound m sp :=
  ⟨valid_mono _ _ h _ hb.1,valid_mono _ _ h _ hb.2.1,valid_mono _ _ h _ hb.2.2.1,
    fun t ht => tieBound_mono _ _ h _ (hb.2.2.2 t ht)⟩

theorem specOK_agree (n : Nat) (v w : Assignment) (sp : GateSpec) (z : Bool)
    (hb : specBound n sp) (he : agreeThrough n v w) (h : specOK v sp z) :
    specOK w sp z := by
  refine ⟨?_,?_⟩
  · intro hz
    rw [lit_agreeThrough _ _ _ _ he hb.1,lit_agreeThrough _ _ _ _ he hb.2.1]
    exact h.1 hz
  · intro t ht
    rw [tieCondition_agree _ _ _ _ _ (hb.2.2.2 t ht) he]
    exact h.2 t ht

def readsMatch (n : Nat) (v w : Assignment) :
    List GateRead → List (GateSpec × Bool) → Prop
  | [], [] => True
  | g::gs, (sp,z)::rest => readBound n g ∧ readMatch v w g sp z ∧ readsMatch n v w gs rest
  | _,_ => False

theorem readsMatch_length (n : Nat) (v w : Assignment) (gs : List GateRead)
    (ps : List (GateSpec × Bool)) (h : readsMatch n v w gs ps) :
    gs.length = ps.length := by
  induction gs generalizing ps with
  | nil => cases ps <;> first | rfl | exact False.elim h
  | cons g gs ih =>
    cases ps with
    | nil => exact False.elim h
    | cons p ps =>
      exact congrArg (·+1) (ih ps h.2.2)

theorem readsMatch_at (n : Nat) (v w : Assignment) (gs : List GateRead)
    (ps : List (GateSpec × Bool)) (h : readsMatch n v w gs ps)
    (i : Nat) (hi : i < gs.length) (hj : i < ps.length) :
    readBound n gs[i] ∧ readMatch v w gs[i] ps[i].1 ps[i].2 := by
  induction gs generalizing ps i with
  | nil => simp at hi
  | cons g gs ih =>
    cases ps with
    | nil => simp at hj
    | cons p ps =>
      cases i with
      | zero => exact ⟨h.1,h.2.1⟩
      | succ i => exact ih ps h.2.2 i (by simpa using hi) (by simpa using hj)

theorem readsMatch_base (n m : Nat) (v v' w : Assignment) (gs : List GateRead)
    (ps : List (GateSpec × Bool)) (h : readsMatch m v' w gs ps)
    (hb : ∀ p ∈ ps, specBound n p.1) (he : agreeThrough n v v') :
    readsMatch m v w gs ps := by
  induction gs generalizing ps with
  | nil =>
    cases ps with
    | nil => trivial
    | cons p ps => exact h
  | cons g gs ih =>
    cases ps with
    | nil => exact h
    | cons p ps =>
      exact ⟨h.1,readMatch_baseAgree _ _ _ _ _ _ _ h.2.1 (hb p (by simp)) he,
        ih ps h.2.2 (fun p hp => hb p (by simp [hp]))⟩

structure ManyHuntWitness (f : Cnf) (v : Assignment) (r : List GateRead × Cnf)
    (ps : List (GateSpec × Bool)) where
  w : Assignment
  agreement : agreeThrough f.vars v w
  monotone : f.vars ≤ r.2.vars
  bounds : bounded r.2
  sat : satisfied r.2 w
  reads : readsMatch r.2.vars v w r.1 ps

noncomputable def huntMany_witness (f : Cnf) (v : Assignment) (ps : List (GateSpec × Bool))
    (hb : bounded f) (hs : satisfied f v) (hbound : ∀ p ∈ ps, specBound f.vars p.1)
    (hok : ∀ p ∈ ps, specOK v p.1 p.2) :
    ManyHuntWitness f v ((huntMany (ps.map Prod.fst)).run f) ps := by
  induction ps generalizing f v with
  | nil => exact ⟨v,agree_refl _ _,Nat.le_refl _,hb,hs,True.intro⟩
  | cons p ps ih =>
    let c := huntCell_witness f v p.1 p.2 hb hs (hbound p (by simp)) (hok p (by simp))
    let r := (huntCell p.1).run f
    let q := ih r.2 c.w c.bounds c.sat
      (fun p hp => specBound_mono _ _ c.monotone _ (hbound p (by simp [hp])))
      (fun p hp => specOK_agree _ _ _ _ _ (hbound p (by simp [hp])) c.agreement (hok p (by simp [hp])))
    have e : (huntMany ((p::ps).map Prod.fst)).run f =
        (r.1 :: ((huntMany (ps.map Prod.fst)).run r.2).1,((huntMany (ps.map Prod.fst)).run r.2).2) := rfl
    rw [e]
    refine ⟨q.w,agree_trans _ _ _ _ _ c.monotone c.agreement q.agreement,
      Nat.le_trans c.monotone q.monotone,q.bounds,q.sat,?_⟩
    have rb : readBound r.2.vars r.1 :=
      ⟨c.validP,c.validO,c.validZ,c.validPrey,c.validCharge⟩
    have rm : readMatch v c.w r.1 p.1 p.2 :=
      ⟨c.pValue,c.oValue,c.zValue,c.preyValue,c.chargeValue⟩
    exact ⟨readBound_mono _ _ q.monotone _ rb,readMatch_extend _ _ _ _ _ _ _ rm rb q.agreement,
      readsMatch_base _ _ _ _ _ _ _ q.reads (fun p hp => hbound p (by simp [hp])) c.agreement⟩



/-- Structural read coordinates at the moment each gate executes;
row 15 is read by gate 2 only after gate 1's write. -/
def predDiff (d : S) (z : GateTrace) (g : Fin 8) (p : Cell 8) : Bool :=
  traceStage d z g.val (pred g) (cadd p (gate g).pm)

def otherDiff (d : S) (z : GateTrace) (g : Fin 8) (p : Cell 8) : Bool :=
  traceStage d z g.val (other g) (cadd p (gate g).om)

theorem pred_seen (d : S) (z : GateTrace) (g : Fin 8) (p : Cell 8) :
    predDiff d z g p = seenDiff d z (pred g) (cadd p (gate g).pm) := by
  rcases g with ⟨g,hg⟩
  have e : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem other_seen (d : S) (z : GateTrace) (g : Fin 8) (p : Cell 8) :
    otherDiff d z g p = seenDiff d z (other g) (cadd p (gate g).om) := by
  rcases g with ⟨g,hg⟩
  have e : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem pred_aligned (d : S) (z : GateTrace) (g : Fin 8) (p : Cell 8) :
    predDiff d z g (cadd p (origin g)) = (PheroHash.General.cellOf (aligned (seenDiff d z)) p) (pred g) := by
  rw [pred_seen]
  simp only [PheroHash.General.cellOf, aligned, cadd_assoc]
  rw [(alignment_ok g).1]
  rfl

theorem other_aligned (d : S) (z : GateTrace) (g : Fin 8) (p : Cell 8) :
    otherDiff d z g (cadd p (origin g)) = (PheroHash.General.cellOf (aligned (seenDiff d z)) p) (other g) := by
  rw [other_seen]
  simp only [PheroHash.General.cellOf, aligned, cadd_assoc]
  rw [(alignment_ok g).2]
  rfl

def oldIndex (t : TieRead) : Fin 8 := Fin.ofNat 8 t.oldGate

/-- The static tie schedule agrees with the aligned graph, and every
lookup references a strictly earlier gate on the same shared row.
An old or current private input is never confused with the shared one. -/
theorem tie_schedule_ok (g : Fin 8) (t : TieRead) (ht : t ∈ tieSchedule g.val) :
    t.oldGate < g.val ∧
    cadd (origin g) t.offset = origin (oldIndex t) ∧
    (if t.currentOther then other g else pred g) =
      (if t.oldOther then other (oldIndex t) else pred (oldIndex t)) := by
  rcases g with ⟨g,hg⟩
  have e : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [tieSchedule] at ht
  · subst t; decide +revert
  · subst t; decide +revert
  · rcases ht with rfl | rfl <;> decide +revert
  · subst t; decide +revert

def shared (a : Chemical) (g : Fin 8) (t : TieRead) : Bool :=
  a (if t.currentOther then other g else pred g)
def privateCurrent (a : Chemical) (g : Fin 8) (t : TieRead) : Bool :=
  a (if t.currentOther then pred g else other g)
def privateOld (a : Chemical) (t : TieRead) : Bool :=
  a (if t.oldOther then pred (oldIndex t) else other (oldIndex t))

def semanticNotTied (a : Chemical) (g : Fin 8) (t : TieRead) : Bool :=
  shared a g t || !privateCurrent a g t || !privateOld a t

def semanticTieOK (a : Chemical) (z : Fin 8 → Bool) (g : Fin 8) (t : TieRead) : Prop :=
  (semanticNotTied a g t ||
    (if t.currentOther != t.oldOther then z g ^^ z (oldIndex t)
     else !(z g ^^ z (oldIndex t)))) = true

theorem schedule_ties_ok (a : Chemical) (z : Fin 8 → Bool) (h : localOK a z)
    (g : Fin 8) (t : TieRead) (ht : t ∈ tieSchedule g.val) :
    semanticTieOK a z g t := by
  rcases g with ⟨g,hg⟩
  have e : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [tieSchedule] at ht
  · subst t
    have hsign := h.2.1
    change (a 14 || !a 5 || !a 9 || (z 3 ^^ z 0)) = true
    cases ha : a 14 <;> cases hb : a 5 <;> cases hc : a 9 <;>
      cases h3 : z 3 <;> cases h0 : z 0 <;> simp_all
  · subst t
    have hsign := h.2.2.1
    change (a 3 || !a 0 || !a 8 || !(z 4 ^^ z 1)) = true
    cases ha : a 3 <;> cases hb : a 0 <;> cases hc : a 8 <;>
      cases h4 : z 4 <;> cases h1 : z 1 <;> simp_all
  · rcases ht with rfl | rfl
    · have hsign := h.2.2.2.2.1
      change (a 5 || !a 0 || !a 14 || !(z 6 ^^ z 3)) = true
      cases ha : a 5 <;> cases hb : a 0 <;> cases hc : a 14 <;>
        cases h6 : z 6 <;> cases h3 : z 3 <;> simp_all
    · have hsign := h.2.2.2.2.2
      change (a 0 || !a 5 || !a 3 || (z 6 ^^ z 4)) = true
      cases ha : a 0 <;> cases hb : a 5 <;> cases hc : a 3 <;>
        cases h6 : z 6 <;> cases h4 : z 4 <;> simp_all
  · subst t
    have hsign := h.2.2.2.1
    change (a 10 || !a 7 || !a 15 || (z 7 ^^ z 2)) = true
    cases ha : a 10 <;> cases hb : a 7 <;> cases hc : a 15 <;>
      cases h7 : z 7 <;> cases h2 : z 2 <;> simp_all

theorem schedule_charge (a : Chemical) (g : Fin 8) :
    (tieSchedule g.val).foldl (fun q t => q && semanticNotTied a g t) (act a g) =
      PH256Model.charge a g := by
  rcases g with ⟨g,hg⟩
  have e : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [tieSchedule,PH256Model.charge]
  · simp [tieSchedule,PH256Model.charge]
  · simp [tieSchedule,PH256Model.charge]
  · change ((a 5 || a 14) && (a 14 || !a 5 || !a 9)) =
      ((a 5 || a 14) && !(!a 14 && a 9 && a 5))
    cases a 5 <;> cases a 14 <;> cases a 9 <;> rfl
  · change ((a 0 || a 3) && (a 3 || !a 0 || !a 8)) =
      ((a 0 || a 3) && !(!a 3 && a 8 && a 0))
    cases a 0 <;> cases a 3 <;> cases a 8 <;> rfl
  · simp [tieSchedule,PH256Model.charge]
  · change ((a 5 || a 0) && (a 5 || !a 0 || !a 14) && (a 0 || !a 5 || !a 3)) =
      ((a 5 || a 0) && !((!a 5 && a 14 && a 0) || (!a 0 && a 3 && a 5)))
    cases a 5 <;> cases a 0 <;> cases a 14 <;> cases a 3 <;> rfl
  · change ((a 7 || a 10) && (a 10 || !a 7 || !a 15)) =
      ((a 7 || a 10) && !(!a 10 && a 15 && a 7))
    cases a 7 <;> cases a 10 <;> cases a 15 <;> rfl


def logicalCell (g : Fin 8) (c : Fin 64) : Cell 8 :=
  cadd (indexCell c) (negCell (origin g))

theorem logicalCell_back (g : Fin 8) (c : Fin 64) :
    cadd (logicalCell g c) (origin g) = indexCell c :=
  cadd_neg' _ _

theorem oldCell (g : Fin 8) (c : Fin 64) (t : TieRead) (ht : t ∈ tieSchedule g.val) :
    indexCell ⟨srcCell c.val t.offset,PH256LinearWitness.srcCell_lt _ _⟩ =
        cadd (logicalCell g c) (origin (oldIndex t)) := by
  have he : indexCell ⟨srcCell c.val t.offset, PH256LinearWitness.srcCell_lt _ _⟩ =
      cadd (indexCell c) t.offset := by
    have h : (⟨srcCell c.val t.offset, PH256LinearWitness.srcCell_lt _ _⟩ : Fin 64) =
        cellIndex (cadd (indexCell c) t.offset) := by
      apply Fin.eq_of_val_eq
      change srcCell c.val t.offset = _
      rw [← PH256LinearWitness.srcCell_index,cell_index]
    rw [h,index_cell]
  rw [he,← logicalCell_back g c,cadd_assoc,(tie_schedule_ok g t ht).2.1]



theorem gate_rows (g : Fin 8) :
    (gateAt g.val).pred < 16 ∧ (gateAt g.val).other < 16 ∧ (gateAt g.val).prey < 16 := by
  rcases g with ⟨g,hg⟩
  have e : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +revert

def preyDiff (d : S) (z : GateTrace) (g : Fin 8) (c : Fin 64) : Bool :=
  traceStage d z g.val (Fin.ofNat 16 (gate g).prey) (indexCell c)

def currentCharge (d : S) (z : GateTrace) (g : Fin 8) (c : Fin 64) : Bool :=
  PH256Model.charge (PheroHash.General.cellOf (aligned (seenDiff d z)) (logicalCell g c)) g

def recordSem (v : Assignment) (d : S) (z : GateTrace) (g : Fin 8) (c : Fin 64) (a : GateRead) : Prop :=
  litValue v a.p = predDiff d z g (indexCell c) ∧
  litValue v a.o = otherDiff d z g (indexCell c) ∧
  litValue v a.z = z g (indexCell c) ∧
  litValue v a.newPrey = (preyDiff d z g c ^^ z g (indexCell c)) ∧
  litValue v a.charge = currentCharge d z g c

def historyOK (f : Cnf) (v : Assignment) (hist : Array (Array GateRead))
    (d : S) (z : GateTrace) (g : Nat) : Prop :=
  hist.size = g ∧ ∀ j : Fin 8, j.val < g →
    hist[j.val]!.size = 64 ∧ ∀ c : Fin 64,
      readBound f.vars hist[j.val]![c.val]! ∧ recordSem v d z j c hist[j.val]![c.val]!

theorem gateInputs_valid (f : Cnf) (s : Sym) (g : Fin 8) (c : Fin 64)
    (hs : s.size = 1024) (hb : symBounded f s) :
    validLit f.vars s[(gateAt g.val).pred*64+srcCell c.val (gateAt g.val).pm]! ∧
    validLit f.vars s[(gateAt g.val).other*64+srcCell c.val (gateAt g.val).om]! ∧
    validLit f.vars s[(gateAt g.val).prey*64+c.val]! := by
  have h := gate_rows g
  exact ⟨PH256LinearWitness.literal_index_valid _ _ hs hb _ _ h.1 (PH256LinearWitness.srcCell_lt _ _),
    PH256LinearWitness.literal_index_valid _ _ hs hb _ _ h.2.1 (PH256LinearWitness.srcCell_lt _ _),
    PH256LinearWitness.literal_index_valid _ _ hs hb _ _ h.2.2 c.isLt⟩

theorem gateInputs_values (v : Assignment) (s : Sym) (d : S) (z : GateTrace)
    (g : Fin 8) (c : Fin 64) (hr : represents v s (traceStage d z g.val)) :
    litValue v s[(gateAt g.val).pred*64+srcCell c.val (gateAt g.val).pm]! = predDiff d z g (indexCell c) ∧
    litValue v s[(gateAt g.val).other*64+srcCell c.val (gateAt g.val).om]! = otherDiff d z g (indexCell c) ∧
    litValue v s[(gateAt g.val).prey*64+c.val]! = preyDiff d z g c := by
  have h := gate_rows g
  have he : gateAt g.val = gate g := rfl
  rw [he]
  have hpc := PH256LinearWitness.srcCell_index (indexCell c) (gate g).pm
  rw [cell_index] at hpc
  have hoc := PH256LinearWitness.srcCell_index (indexCell c) (gate g).om
  rw [cell_index] at hoc
  refine ⟨?_,?_,?_⟩
  · rw [hpc]
    have e := hr.2 (pred g) (cadd (indexCell c) (gate g).pm)
    have hv : (pred g).val = (gate g).pred := by
      unfold pred
      simp [Fin.val_ofNat,Nat.mod_eq_of_lt (he ▸ h.1)]
    rwa [hv] at e
  · rw [hoc]
    have e := hr.2 (other g) (cadd (indexCell c) (gate g).om)
    have hv : (other g).val = (gate g).other := by
      unfold other
      simp [Fin.val_ofNat,Nat.mod_eq_of_lt (he ▸ h.2.1)]
    rwa [hv] at e
  · have e := hr.2 (Fin.ofNat 16 (gate g).prey) (indexCell c)
    have hv : (Fin.ofNat 16 (gate g).prey).val = (gate g).prey := by
      simp [Fin.val_ofNat,Nat.mod_eq_of_lt (he ▸ h.2.2)]
    rwa [hv,cell_index] at e



theorem tieOperand_facts (f : Cnf) (v : Assignment) (d : S) (z : GateTrace)
    (hist : Array (Array GateRead)) (g : Fin 8) (c : Fin 64) (t : TieRead)
    (ht : t ∈ tieSchedule g.val) (hh : historyOK f v hist d z g.val)
    (p o : Lit) (hp : validLit f.vars p) (ho : validLit f.vars o)
    (hpv : litValue v p = predDiff d z g (indexCell c))
    (hov : litValue v o = otherDiff d z g (indexCell c)) :
    let a := PheroHash.General.cellOf (aligned (seenDiff d z)) (logicalCell g c)
    let u := alignedTrace z (logicalCell g c)
    let op := tieOperand p o hist c.val t
    tieBound f.vars op ∧
    notTied v op = semanticNotTied a g t ∧
    litValue v op.theirZ = u (oldIndex t) := by
  dsimp only
  let ci : Fin 64 := ⟨srcCell c.val t.offset,PH256LinearWitness.srcCell_lt _ _⟩
  have hgate := (tie_schedule_ok g t ht).1
  have hv : (oldIndex t).val = t.oldGate := by
    unfold oldIndex
    simp [Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : t.oldGate < 8)]
  have hv' : (oldIndex t).val < g.val := by rwa [hv]
  have hread := (hh.2 (oldIndex t) hv').2 ci
  rw [hv] at hread
  obtain ⟨hb,hm⟩ := hread
  have hcoord := oldCell g c t ht
  have hop : indexCell ci = cadd (logicalCell g c) (origin (oldIndex t)) := hcoord
  have hprevp := hm.1
  have hprevo := hm.2.1
  have hprevz := hm.2.2.1
  rw [hop,pred_aligned] at hprevp
  rw [hop,other_aligned] at hprevo
  rw [hop] at hprevz
  dsimp [ci] at hprevp hprevo hprevz
  rw [← logicalCell_back g c,pred_aligned] at hpv
  rw [← logicalCell_back g c,other_aligned] at hov
  constructor
  · unfold tieBound tieOperand
    dsimp only
    constructor
    · cases t.currentOther <;> assumption
    constructor
    · cases t.currentOther <;> assumption
    constructor
    · cases t.oldOther
      · exact hb.2.1
      · exact hb.1
    · exact hb.2.2.1
  constructor
  · unfold notTied tieOperand semanticNotTied shared privateCurrent privateOld
    dsimp only
    cases t.currentOther <;> cases t.oldOther <;>
      simp only [Bool.false_eq_true,↓reduceIte,hpv,hov,hprevp,hprevo]
  · exact hprevz



theorem gateSpec_facts (f : Cnf) (v : Assignment) (s : Sym) (hist : Array (Array GateRead))
    (d : S) (z : GateTrace) (g : Fin 8) (c : Fin 64)
    (hb : symBounded f s) (hr : represents v s (traceStage d z g.val))
    (hh : historyOK f v hist d z g.val) (hok : huntOK d z) :
    let sp := gateSpec s hist g.val c.val
    specBound f.vars sp ∧ specOK v sp (z g (indexCell c)) ∧
      litValue v sp.p = predDiff d z g (indexCell c) ∧
      litValue v sp.o = otherDiff d z g (indexCell c) ∧
      litValue v sp.prey = preyDiff d z g c ∧
      foldCharge v (litValue v sp.p || litValue v sp.o) sp.ties = currentCharge d z g c := by
  let sp := gateSpec s hist g.val c.val
  let a := PheroHash.General.cellOf (aligned (seenDiff d z)) (logicalCell g c)
  let u := alignedTrace z (logicalCell g c)
  have hlocal : localOK a u := hok (logicalCell g c)
  have hp := gateInputs_valid f s g c hr.1 hb
  have hv := gateInputs_values v s d z g c hr
  have hspec : ∀ t ∈ tieSchedule g.val,
      tieBound f.vars (tieOperand sp.p sp.o hist c.val t) ∧
      notTied v (tieOperand sp.p sp.o hist c.val t) = semanticNotTied a g t ∧
      litValue v (tieOperand sp.p sp.o hist c.val t).theirZ = u (oldIndex t) :=
    fun t ht => tieOperand_facts _ _ _ _ _ _ _ _ ht hh _ _ hp.1 hp.2.1 hv.1 hv.2.1
  have hpv : litValue v sp.p = a (pred g) := by
    change litValue v sp.p = _
    rw [show litValue v sp.p = predDiff d z g (indexCell c) from hv.1,
      ← logicalCell_back g c,pred_aligned]
  have hov : litValue v sp.o = a (other g) := by
    rw [show litValue v sp.o = otherDiff d z g (indexCell c) from hv.2.1,
      ← logicalCell_back g c,other_aligned]
  have hz : u g = z g (indexCell c) := by
    unfold u alignedTrace
    rw [logicalCell_back]
  refine ⟨⟨hp.1,hp.2.1,hp.2.2,?_⟩,⟨?_,?_⟩,hv.1,hv.2.1,hv.2.2,?_⟩
  · intro t ht
    change t ∈ (tieSchedule g.val).map (tieOperand sp.p sp.o hist c.val) at ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact (hspec a ha).1
  · intro h
    rw [hpv,hov]
    change act a g = true
    cases e : act a g
    · have hzero := hlocal.1 g e
      rw [hz,h] at hzero
      contradiction
    · rfl
  · intro t ht
    change t ∈ (tieSchedule g.val).map (tieOperand sp.p sp.o hist c.val) at ht
    obtain ⟨t,ht',rfl⟩ := List.mem_map.mp ht
    unfold tieCondition
    rw [(hspec t ht').2.1,(hspec t ht').2.2,← hz]
    exact schedule_ties_ok a u hlocal g t ht'
  · change foldCharge v (litValue v sp.p || litValue v sp.o)
      ((tieSchedule g.val).map (tieOperand sp.p sp.o hist c.val)) = _
    rw [hpv,hov]
    unfold foldCharge
    rw [List.foldl_map]
    have hfold (ts : List TieRead) (h : ∀ t ∈ ts, t ∈ tieSchedule g.val) (b : Bool) :
        ts.foldl (fun q t => q && notTied v (tieOperand sp.p sp.o hist c.val t)) b =
        ts.foldl (fun q t => q && semanticNotTied a g t) b := by
      induction ts generalizing b with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.foldl_cons]
        rw [(hspec t (h t (by simp))).2.1]
        exact ih (fun u hu => h u (by simp [hu])) _
    rw [hfold _ (fun _ h => h) _]
    exact schedule_charge a g



def rowPairs (s : Sym) (hist : Array (Array GateRead)) (g : Fin 8) (z : GateTrace) :
    List (GateSpec × Bool) :=
  (List.range 64).map fun c => (gateSpec s hist g.val c,z g (indexCell (Fin.ofNat 64 c)))

theorem rowPairs_specs (s : Sym) (hist : Array (Array GateRead)) (g : Fin 8) (z : GateTrace) :
    (rowPairs s hist g z).map Prod.fst = gateSpecs s hist g.val := by
  unfold rowPairs gateSpecs
  rw [List.map_map]
  rfl

theorem rowPairs_at (s : Sym) (hist : Array (Array GateRead)) (g : Fin 8) (z : GateTrace)
    (c : Fin 64) :
    (rowPairs s hist g z)[c.val]'(by simp [rowPairs]) =
      (gateSpec s hist g.val c.val,z g (indexCell c)) := by
  unfold rowPairs
  simp only [List.getElem_map,List.getElem_range]
  have e : Fin.ofNat 64 c.val = c := by
    apply Fin.eq_of_val_eq
    exact Nat.mod_eq_of_lt c.isLt
  rw [e]

structure RowHuntWitness (f : Cnf) (v : Assignment) (r : (Sym × Array GateRead) × Cnf)
    (d : S) (z : GateTrace) (g : Fin 8) where
  w : Assignment
  agreement : agreeThrough f.vars v w
  monotone : f.vars ≤ r.2.vars
  bounds : bounded r.2
  sat : satisfied r.2 w
  symBound : symBounded r.2 r.1.1
  repr : represents w r.1.1 (traceStage d z (g.val+1))
  historySize : r.1.2.size = 64
  reads : ∀ c : Fin 64, readBound r.2.vars r.1.2[c.val]! ∧ recordSem w d z g c r.1.2[c.val]!

set_option maxRecDepth 2048 in
noncomputable def assembleRow_witness (f : Cnf) (v : Assignment) (s : Sym) (hist : Array (Array GateRead))
    (d : S) (z : GateTrace) (g : Fin 8)
    (hbound : symBounded f s) (hrep : represents v s (traceStage d z g.val))
    (hh : historyOK f v hist d z g.val) (hok : huntOK d z)
    (r : List GateRead × Cnf)
    (steps : ManyHuntWitness f v r (rowPairs s hist g z)) :
    RowHuntWitness f v ((replaceRow s (gateAt g.val).prey (r.1.toArray.map GateRead.newPrey),
      r.1.toArray),r.2) d z g := by
  let ps := rowPairs s hist g z
  let ys := r.1.toArray
  let out := ys.map GateRead.newPrey
  let t := replaceRow s (gateAt g.val).prey out
  change RowHuntWitness f v ((t,ys),r.2) d z g
  have hlen : r.1.length = 64 := by
    have e := readsMatch_length _ _ _ _ _ steps.reads
    exact e.trans (by simp [rowPairs])
  have hys : ys.size = 64 := hlen
  have hout : out.size = 64 := by simp [out,hys]
  have hts : t.size = 1024 := (PH256LinearWitness.replace_size _ _ _).trans hrep.1
  have readAt (c : Fin 64) :
      readBound r.2.vars ys[c.val]! ∧ recordSem steps.w d z g c ys[c.val]! := by
    have hi : c.val < r.1.length := by rw [hlen]; exact c.isLt
    have hj : c.val < ps.length := by simp [ps,rowPairs]
    have h := readsMatch_at _ _ _ _ _ steps.reads c.val hi hj
    have hps := rowPairs_at s hist g z c
    change readBound r.2.vars r.1[c.val] ∧
      readMatch v steps.w r.1[c.val] (rowPairs s hist g z)[c.val].1 (rowPairs s hist g z)[c.val].2 at h
    rw [hps] at h
    have hy : c.val < ys.size := by rw [hys]; exact c.isLt
    rw [getElem!_pos ys _ hy]
    change readBound r.2.vars r.1[c.val] ∧ recordSem steps.w d z g c r.1[c.val]
    have facts := gateSpec_facts f v s hist d z g c hbound hrep hh hok
    exact ⟨h.1,h.2.1.trans facts.2.2.1,h.2.2.1.trans facts.2.2.2.1,h.2.2.2.1,
      h.2.2.2.2.1.trans (congrArg (fun b => b ^^ z g (indexCell c)) facts.2.2.2.2.1),
      h.2.2.2.2.2.trans facts.2.2.2.2.2⟩
  have validOut : ∀ l ∈ out.toList, validLit r.2.vars l := by
    intro l hl
    unfold out at hl
    rw [Array.toList_map] at hl
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hq
    have hi' : i < 64 := by simpa [ys,hlen] using hi
    have e := (readAt ⟨i,hi'⟩).1
    have hy : i < ys.size := by rwa [hys]
    rw [getElem!_pos ys i hy] at e
    have he' : ys[i] = q := he
    rw [he'] at e
    exact e.2.2.2.1
  have hvalid : symBounded r.2 t := by
    intro l hl
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hl
    have hi' : i < s.size := by simpa [t,PH256LinearWitness.replace_size] using hi
    have he' : t[i]! = l := by rw [getElem!_pos t i (by simpa using hi)]; exact he
    change (replaceRow s (gateAt g.val).prey out)[i]! = l at he'
    rw [PH256LinearWitness.replace_get _ _ _ _ hi'] at he'
    by_cases hp : i/64 = (gateAt g.val).prey
    · rw [ite_eq_left hp] at he'
      have ho : i%64 < out.size := by rw [hout]; omega
      rw [← he',getElem!_pos out _ ho]
      exact validOut _ (Array.getElem_mem_toList ho)
    · rw [ite_eq_right hp] at he'
      rw [← he',getElem!_pos s i hi']
      exact valid_mono _ _ steps.monotone _ (hbound _ (Array.getElem_mem_toList hi'))
  refine ⟨steps.w,steps.agreement,steps.monotone,steps.bounds,steps.sat,hvalid,
    ⟨hts,?_⟩,hys,readAt⟩
  intro j p
  let c := cellIndex p
  have hc : c.val < 64 := c.isLt
  have hi : j.val*64+c.val < s.size := by rw [hrep.1]; omega
  have hdiv : (j.val*64+c.val)/64 = j.val := by
    rw [Nat.mul_comm j.val 64,Nat.mul_add_div (by decide),Nat.div_eq_of_lt hc,Nat.add_zero]
  have hmod : (j.val*64+c.val)%64 = c.val := by
    rw [Nat.mul_comm j.val 64,Nat.mul_add_mod,Nat.mod_eq_of_lt hc]
  change litValue steps.w (replaceRow s (gateAt g.val).prey out)[j.val*64+c.val]! = _
  rw [PH256LinearWitness.replace_get _ _ _ _ hi,hdiv,hmod]
  have hd : (gateAt g.val).prey < 16 := (gate_rows g).2.2
  have hge : Fin.ofNat 8 g.val = g := by
    apply Fin.eq_of_val_eq
    exact Nat.mod_eq_of_lt g.isLt
  rw [traceStage,hge]
  by_cases hj : j.val = (gateAt g.val).prey
  · rw [ite_eq_left hj]
    have he : out[c.val]! = ys[c.val]!.newPrey := by
      have h1 : c.val < out.size := by rw [hout]; exact hc
      have h2 : c.val < ys.size := by rw [hys]; exact hc
      rw [getElem!_pos out c.val h1,getElem!_pos ys c.val h2]
      exact Array.getElem_map GateRead.newPrey h1
    rw [he,(readAt c).2.2.2.2.1]
    unfold applyGateDifference preyDiff PheroHash.General.setRow
    have he' : j = Fin.ofNat 16 (gate g).prey := by
      apply Fin.eq_of_val_eq
      rw [hj]
      change (gateAt g.val).prey = (gateAt g.val).prey % 16
      exact (Nat.mod_eq_of_lt hd).symm
    rw [ite_eq_left he',index_cell]
    rfl
  · rw [ite_eq_right hj]
    rw [lit_agreeThrough f.vars v steps.w _ steps.agreement
      (PH256LinearWitness.literal_index_valid f s hrep.1 hbound j.val c.val j.isLt hc)]
    have he := hrep.2 j p
    rw [he]
    unfold applyGateDifference PheroHash.General.setRow
    have hne : j ≠ Fin.ofNat 16 (gate g).prey := by
      intro h
      apply hj
      rw [h]
      change (gateAt g.val).prey % 16 = (gateAt g.val).prey
      exact Nat.mod_eq_of_lt hd
    rw [ite_eq_right hne]


theorem huntRow_shape (f : Cnf) (s : Sym) (hist : Array (Array GateRead)) (g : Nat) :
    (huntRow s hist g).run f =
      let r := (huntMany (gateSpecs s hist g)).run f
      ((replaceRow s (gateAt g).prey (r.1.toArray.map GateRead.newPrey),r.1.toArray),r.2) := rfl

noncomputable def huntRow_witness (f : Cnf) (v : Assignment) (s : Sym) (hist : Array (Array GateRead))
    (d : S) (z : GateTrace) (g : Fin 8)
    (hb : bounded f) (hs : satisfied f v) (hbound : symBounded f s)
    (hrep : represents v s (traceStage d z g.val))
    (hh : historyOK f v hist d z g.val) (hok : huntOK d z) :
    RowHuntWitness f v ((huntRow s hist g.val).run f) d z g := by
  let ps := rowPairs s hist g z
  have hps (p : GateSpec × Bool) (hp : p ∈ ps) :
      specBound f.vars p.1 ∧ specOK v p.1 p.2 := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    have hi := List.mem_range.mp hc
    have facts := gateSpec_facts f v s hist d z g ⟨c,hi⟩ hbound hrep hh hok
    have he : Fin.ofNat 64 c = ⟨c,hi⟩ := by
      apply Fin.eq_of_val_eq
      simp [Fin.val_ofNat,Nat.mod_eq_of_lt hi]
    rw [he]
    exact ⟨facts.1,facts.2.1⟩
  have steps := huntMany_witness f v ps hb hs (fun p hp => (hps p hp).1) (fun p hp => (hps p hp).2)
  rw [huntRow_shape,← rowPairs_specs s hist g z]
  exact assembleRow_witness f v s hist d z g hbound hrep hh hok _ steps


theorem recordSem_extend (n : Nat) (v w : Assignment) (d : S) (z : GateTrace)
    (g : Fin 8) (c : Fin 64) (a : GateRead) (h : recordSem v d z g c a)
    (hb : readBound n a) (he : agreeThrough n v w) : recordSem w d z g c a := by
  unfold recordSem at h ⊢
  rw [lit_agreeThrough _ _ _ _ he hb.1,lit_agreeThrough _ _ _ _ he hb.2.1,
    lit_agreeThrough _ _ _ _ he hb.2.2.1,lit_agreeThrough _ _ _ _ he hb.2.2.2.1,
    lit_agreeThrough _ _ _ _ he hb.2.2.2.2]
  exact h

theorem history_push (f f' : Cnf) (v w : Assignment) (hist : Array (Array GateRead))
    (d : S) (z : GateTrace) (g : Fin 8) (ys : Array GateRead)
    (hh : historyOK f v hist d z g.val)
    (hn : f.vars ≤ f'.vars) (he : agreeThrough f.vars v w)
    (hy : ys.size = 64)
    (hr : ∀ c : Fin 64, readBound f'.vars ys[c.val]! ∧ recordSem w d z g c ys[c.val]!) :
    historyOK f' w (hist.push ys) d z (g.val+1) := by
  refine ⟨by simp [hh.1],?_⟩
  intro j hj
  by_cases hj' : j.val < g.val
  · have h := hh.2 j hj'
    have hi : j.val < hist.size := by rwa [hh.1]
    have hp : j.val < (hist.push ys).size := by simp [hh.1]; omega
    have eq : (hist.push ys)[j.val]! = hist[j.val]! := by
      rw [getElem!_pos (hist.push ys) _ hp,getElem!_pos hist _ hi,Array.getElem_push_lt hi]
    rw [eq]
    exact ⟨h.1,fun c => ⟨readBound_mono _ _ hn _ (h.2 c).1,
      recordSem_extend _ _ _ _ _ _ _ _ (h.2 c).2 (h.2 c).1 he⟩⟩
  · have e : j = g := Fin.eq_of_val_eq (by omega)
    subst j
    have hp : g.val < (hist.push ys).size := by simp [hh.1]
    have eq : (hist.push ys)[g.val]! = ys := by
      rw [getElem!_pos (hist.push ys) _ hp,Array.getElem_push]
      rw [dite_eq_right (by rw [hh.1]; omega)]
    rw [eq]
    exact ⟨hy,hr⟩

def chargeRow (d : S) (z : GateTrace) (g : Fin 8) : List Bool :=
  (List.range 64).map fun c => currentCharge d z g (Fin.ofNat 64 c)

theorem row_charges (f : Cnf) (v : Assignment) (d : S) (z : GateTrace)
    (g : Fin 8) (ys : Array GateRead) (hy : ys.size = 64)
    (hr : ∀ c : Fin 64, readBound f.vars ys[c.val]! ∧ recordSem v d z g c ys[c.val]!) :
    ((ys.map GateRead.charge).toList.map (litValue v)) = chargeRow d z g := by
  unfold chargeRow
  rw [Array.toList_map,List.map_map]
  apply List.ext_getElem (by simp [hy])
  intro i hi hj
  have hi' : i < 64 := by simpa [hy] using hi
  have h := (hr ⟨i,hi'⟩).2.2.2.2.2
  have hys : i < ys.size := by rwa [hy]
  rw [getElem!_pos ys i hys] at h
  simp only [List.getElem_map,List.getElem_range,Function.comp_apply,Array.getElem_toList]
  have e : Fin.ofNat 64 i = ⟨i,hi'⟩ := by
    apply Fin.eq_of_val_eq
    exact Nat.mod_eq_of_lt hi'
  rw [e]
  exact h

theorem row_charges_bound (f : Cnf) (v : Assignment) (d : S) (z : GateTrace)
    (g : Fin 8) (ys : Array GateRead) (hy : ys.size = 64)
    (hr : ∀ c : Fin 64, readBound f.vars ys[c.val]! ∧ recordSem v d z g c ys[c.val]!) :
    ∀ l ∈ (ys.map GateRead.charge).toList, validLit f.vars l := by
  intro l hl
  rw [Array.toList_map] at hl
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
  have hi' : i < 64 := by simpa [hy] using hi
  have h := (hr ⟨i,hi'⟩).1.2.2.2.2
  have hys : i < ys.size := by rwa [hy]
  rw [getElem!_pos ys i hys] at h
  have e : ys[i] = a := he
  rwa [e] at h

def chargeRows (d : S) (z : GateTrace) (g n : Nat) : List Bool :=
  (List.range' g n).flatMap fun j => chargeRow d z (Fin.ofNat 8 j)

structure HuntProgramWitness (f : Cnf) (v : Assignment) (r : (Sym × Array Lit) × Cnf)
    (d : S) (z : GateTrace) (g n : Nat) (cost : Array Lit) where
  w : Assignment
  agreement : agreeThrough f.vars v w
  monotone : f.vars ≤ r.2.vars
  bounds : bounded r.2
  sat : satisfied r.2 w
  symBound : symBounded r.2 r.1.1
  repr : represents w r.1.1 (traceStage d z (g+n))
  costBound : ∀ l ∈ r.1.2.toList, validLit r.2.vars l
  costValues : r.1.2.toList.map (litValue w) = cost.toList.map (litValue v) ++ chargeRows d z g n

set_option maxRecDepth 2048 in
noncomputable def huntProgram_witness (f : Cnf) (v : Assignment) (s : Sym)
    (hist : Array (Array GateRead)) (cost : Array Lit) (d : S) (z : GateTrace) (g n : Nat)
    (hn : g+n ≤ 8) (hb : bounded f) (hs : satisfied f v) (hbound : symBounded f s)
    (hrep : represents v s (traceStage d z g)) (hh : historyOK f v hist d z g)
    (hok : huntOK d z) (hc : ∀ l ∈ cost.toList, validLit f.vars l) :
    HuntProgramWitness f v ((huntProgram s hist cost (List.range' g n)).run f) d z g n cost := by
  induction n generalizing f v s hist cost g with
  | zero =>
    exact ⟨v,agree_refl _ _,Nat.le_refl _,hb,hs,hbound,hrep,hc,by
      change cost.toList.map (litValue v) = cost.toList.map (litValue v) ++ []
      rw [List.append_nil]⟩
  | succ n ih =>
    have hg : g < 8 := by omega
    let j : Fin 8 := ⟨g,hg⟩
    let p := huntRow_witness f v s hist d z j hb hs hbound hrep hh hok
    let r := (huntRow s hist g).run f
    let cs := cost ++ r.1.2.map GateRead.charge
    have hnew : historyOK r.2 p.w (hist.push r.1.2) d z (g+1) :=
      history_push f r.2 v p.w hist d z j r.1.2 hh p.monotone p.agreement p.historySize p.reads
    have hc' : ∀ l ∈ cs.toList, validLit r.2.vars l := by
      intro l hl
      rw [Array.toList_append] at hl
      rcases List.mem_append.mp hl with hl | hl
      · exact valid_mono _ _ p.monotone _ (hc _ hl)
      · exact row_charges_bound _ _ _ _ _ _ p.historySize p.reads _ hl
    let q := ih r.2 p.w r.1.1 (hist.push r.1.2) cs (g+1) (by omega) p.bounds p.sat p.symBound p.repr hnew hc'
    have shape : (huntProgram s hist cost (List.range' g (n+1))).run f =
        (huntProgram r.1.1 (hist.push r.1.2) cs (List.range' (g+1) n)).run r.2 := by
      rw [List.range'_succ]
      rfl
    rw [shape]
    refine ⟨q.w,agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement,
      Nat.le_trans p.monotone q.monotone,q.bounds,q.sat,q.symBound,?_,
      q.costBound,?_⟩
    · rw [show g+(n+1) = g+1+n by omega]
      exact q.repr
    · rw [q.costValues]
      change cs.toList.map (litValue p.w) ++ chargeRows d z (g+1) n = _
      unfold cs
      rw [Array.toList_append,List.map_append,litValues_agree f v p.w cost.toList hc p.agreement,
        row_charges r.2 p.w d z j r.1.2 p.historySize p.reads]
      simp only [chargeRows,List.range'_succ,List.flatMap_cons,List.append_assoc]
      have hje : Fin.ofNat 8 g = j := by
        apply Fin.eq_of_val_eq
        exact Nat.mod_eq_of_lt hg
      rw [hje]



theorem range_map_ofFn (n : Nat) [NeZero n] {α : Type} (f : Fin n → α) :
    (List.range n).map (fun i => f (Fin.ofNat n i)) = List.ofFn f := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  have e : Fin.ofNat n i = ⟨i,by simpa using hj⟩ := by
    apply Fin.eq_of_val_eq
    exact Nat.mod_eq_of_lt (by simpa using hj)
  rw [e]

theorem chargeRow_count (d : S) (z : GateTrace) (g : Fin 8) :
    (chargeRow d z g).countP id =
    (List.ofFn fun i : Fin 64 => PH256Model.charge (cellView (aligned (seenDiff d z)) i) g).countP id := by
  let q : Cell 8 → Bool := fun p => PH256Model.charge (PheroHash.General.cellOf (aligned (seenDiff d z)) p) g
  unfold chargeRow
  rw [range_map_ofFn]
  have e : (List.ofFn fun c : Fin 64 => currentCharge d z g c) =
      (PH256Model.cells.map (fun p => q (cadd p (negCell (origin g))))) := by
    simp only [PH256Model.cells,List.map_ofFn]
    rfl
  rw [e,List.countP_map]
  have h := (PH256Model.translate_cells (negCell (origin g))).countP_eq q
  rw [List.countP_map] at h
  change PH256Model.cells.countP (q ∘ fun p => cadd p (negCell (origin g))) = _
  rw [h]
  simp only [PH256Model.cells]
  rfl

theorem sum_add_maps {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a+g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sum_indicator {α : Type} (l : List α) (f : α → Bool) :
    (l.map fun a => if f a then 1 else 0).sum = l.countP f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    omega

theorem transpose_counts {α β : Type} (xs : List α) (ys : List β) (f : α → β → Bool) :
    (xs.map (fun a => ys.countP (f a))).sum =
      (ys.map (fun b => xs.countP (fun a => f a b))).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons b ys ih => simpa using ih
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons]
    rw [sum_add_maps, sum_indicator,ih]
    omega

theorem chargeRows_exact (d : S) (z : GateTrace) :
    (chargeRows d z 0 8).countP id = huntCost d z := by
  unfold chargeRows
  rw [← List.range_eq_range',List.countP_flatMap]
  change ((List.range 8).map (fun j => (chargeRow d z (Fin.ofNat 8 j)).countP id)).sum = _
  rw [range_map_ofFn 8 (fun g => (chargeRow d z g).countP id)]
  let a := aligned (seenDiff d z)
  have e : (List.ofFn fun g : Fin 8 => (chargeRow d z g).countP id) =
      List.ofFn (fun g : Fin 8 => (List.ofFn fun i : Fin 64 => PH256Model.charge (cellView a i) g).countP id) := by
    apply congrArg List.ofFn
    funext g
    exact chargeRow_count d z g
  rw [e]
  have h := transpose_counts (List.finRange 8) (List.finRange 64)
    (fun g i => PH256Model.charge (cellView a i) g)
  change ((List.ofFn fun g : Fin 8 => (List.ofFn fun i : Fin 64 => PH256Model.charge (cellView a i) g).countP id)).sum = _
  have h1 : ((List.finRange 8).map (fun g =>
      (List.finRange 64).countP (fun i => PH256Model.charge (cellView a i) g))).sum =
      (List.ofFn fun g : Fin 8 => (List.ofFn fun i : Fin 64 => PH256Model.charge (cellView a i) g).countP id).sum := by
    change ((List.ofFn fun g : Fin 8 => g).map _).sum = _
    rw [List.map_ofFn]
    apply congrArg List.sum
    apply congrArg List.ofFn
    funext g
    rw [show List.finRange 64 = List.ofFn (fun i : Fin 64 => i) from rfl]
    have ee : (List.ofFn fun i : Fin 64 => PH256Model.charge (cellView a i) g) =
        (List.ofFn fun i : Fin 64 => i).map (fun i => PH256Model.charge (cellView a i) g) := by
      rw [List.map_ofFn]; rfl
    rw [ee,List.countP_map]
    rfl
  rw [← h1,h]
  have h2 : (List.finRange 64).map (fun i =>
      (List.finRange 8).countP (fun g => PH256Model.charge (cellView a i) g)) =
      List.ofFn (fun i : Fin 64 => chargeCount (cellView a i)) := by
    change (List.ofFn fun i : Fin 64 => i).map _ = _
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    unfold chargeCount
    rw [show List.finRange 8 = List.ofFn (fun j : Fin 8 => j) from rfl]
    have ee : List.ofFn (PH256Model.charge (cellView a i)) =
        (List.ofFn fun j : Fin 8 => j).map (PH256Model.charge (cellView a i)) := by
      rw [List.map_ofFn]; rfl
    rw [ee,List.countP_map]
    rfl
  rw [h2]
  exact hunt_charge_count _ _

/-- The full generated Hunt program has a universal satisfying witness
for every admitted semantic gate trace, including normalized traces.
Its result is the exact Hunt endpoint and its cost is the original
cost plus the exact Hunt charge count. -/
noncomputable def symHunt_witness (f : Cnf) (v : Assignment) (s : Sym) (cost : Array Lit)
    (d : S) (z : GateTrace) (hb : bounded f) (hs : satisfied f v)
    (hbound : symBounded f s) (hrep : represents v s d) (hok : huntOK d z)
    (hc : ∀ l ∈ cost.toList, validLit f.vars l) :
    HuntProgramWitness f v ((symHunt s cost).run f) d z 0 8 cost := by
  unfold symHunt
  rw [List.range_eq_range']
  apply huntProgram_witness f v s #[] cost d z 0 8 (by omega) hb hs hbound hrep
  · refine ⟨rfl,?_⟩
    intro j hj
    omega
  · exact hok
  · exact hc

theorem symHunt_count (f : Cnf) (v : Assignment) (s : Sym) (cost : Array Lit)
    (d : S) (z : GateTrace) (h : HuntProgramWitness f v ((symHunt s cost).run f) d z 0 8 cost) :
    ((symHunt s cost).run f).1.2.toList.countP (litValue h.w) =
      cost.toList.countP (litValue v) + huntCost d z := by
  rw [← show (((symHunt s cost).run f).1.2.toList.map (litValue h.w)).countP id =
      ((symHunt s cost).run f).1.2.toList.countP (litValue h.w) from by rw [List.countP_map]; rfl]
  rw [h.costValues,List.countP_append,chargeRows_exact,List.countP_map]
  rfl



structure ForwardWitness (f : Cnf) (v : Assignment) (result : (Sym × Array Lit) × Cnf)
    (endpoint : S) (cost : Array Lit) (hcost : Nat) where
  w : Assignment
  agreement : agreeThrough f.vars v w
  monotone : f.vars ≤ result.2.vars
  bounds : bounded result.2
  sat : satisfied result.2 w
  symBound : symBounded result.2 result.1.1
  repr : represents w result.1.1 endpoint
  costBound : ∀ l ∈ result.1.2.toList, validLit result.2.vars l
  costCount : result.1.2.toList.countP (litValue w) = cost.toList.countP (litValue v) + hcost

noncomputable def joinForward (f : Cnf) (v : Assignment) (cost : Array Lit)
    (d : S) (z : GateTrace) (r : Nat) (h : (Sym × Array Lit) × Cnf) (l : Sym × Cnf)
    (p : HuntProgramWitness f v h d z 0 8 cost)
    (q : PH256LinearWitness.SymWitness h.2 p.w l (PH256Hull.lin r (traceStage d z 8))) :
    ForwardWitness f v ((l.1,h.1.2),l.2) (PH256Hull.lin r (traceStage d z 8)) cost (huntCost d z) := by
  refine ⟨q.w,agree_trans _ _ _ _ _ p.monotone p.agreement q.agreement,
    Nat.le_trans p.monotone q.monotone,q.bounds,q.sat,q.symBound,q.repr,
    (fun x hx => valid_mono _ _ q.monotone _ (p.costBound x hx)),?_⟩
  change h.1.2.toList.countP (litValue q.w) = _
  have e : h.1.2.toList.countP (litValue q.w) = h.1.2.toList.countP (litValue p.w) := by
    apply List.countP_congr
    intro x hx
    rw [lit_agreeThrough _ _ _ _ q.agreement (p.costBound x hx)]
  rw [e,← show (h.1.2.toList.map (litValue p.w)).countP id = h.1.2.toList.countP (litValue p.w)
    from by rw [List.countP_map]; rfl,p.costValues,List.countP_append,chargeRows_exact,List.countP_map]
  rfl

theorem symForward_shape (f : Cnf) (s : Sym) (cost : Array Lit) (r : Nat) :
    (PH256Encoder.symForward s r cost).run f =
      let h := (symHunt s cost).run f
      let l := (linearTail h.1.1 r).run h.2
      ((l.1,h.1.2),l.2) := rfl

/-- Compose the actual post-React round encoder's two generated
results with their independently constructed witnesses. -/
noncomputable def symForward_witness (f : Cnf) (v : Assignment) (s : Sym) (cost : Array Lit)
    (d : S) (z : GateTrace) (r : Nat)
    (h : (Sym × Array Lit) × Cnf) (l : Sym × Cnf)
    (eh : (symHunt s cost).run f = h)
    (el : (linearTail h.1.1 r).run h.2 = l)
    (p : HuntProgramWitness f v h d z 0 8 cost)
    (q : PH256LinearWitness.SymWitness h.2 p.w l (PH256Hull.lin r (traceStage d z 8))) :
    ForwardWitness f v ((PH256Encoder.symForward s r cost).run f)
      (PH256Hull.lin r (traceStage d z 8)) cost (huntCost d z) := by
  rw [symForward_shape,eh]
  dsimp only
  rw [el]
  exact joinForward f v cost d z r h l p q

end PheroHash.Security.PH256HuntWitness
