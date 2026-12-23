import PheroHash.Security.PH256ProjectionWitness

/-! Symmetry breaking by sorting the five witnesses on their omitted
258 bits. A permutation of witness labels changes neither the shared
difference nor the endpoint relations. The original query is retained;
an alternative ordered query adds only proven lossless constraints. -/
namespace PheroHash.Security.PH256ProjectionOrder
open PheroHash.Encoder
open PheroHash.General
open PheroHash.Security.CnfWitness
open PheroHash.Security.PH256React
open PheroHash.Security.PH256CnfWitness
open PheroHash.Security.PH256ProjectionEncoder
open PheroHash.Security.PH256ProjectionWitness
open PheroHash.Security.ExactCircuit
open PheroHash.Security.PH256Model

def rank : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => rank n f + if f n then 2^n else 0

theorem rank_lt (n : Nat) (f : Nat → Bool) : rank n f < 2^n := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    rw [rank,Nat.pow_succ]
    cases f n <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero] <;> omega

theorem rank_inj (n : Nat) (f g : Nat → Bool) (h : rank n f = rank n g) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have hf := rank_lt n f
    have hg := rank_lt n g
    rw [rank,rank] at h
    have he : f n = g n := by
      cases ef : f n <;> cases eg : g n <;> simp_all <;> omega
    have hrest : rank n f = rank n g := by rw [he] at h; omega
    intro i hi
    by_cases e : i = n
    · rwa [e]
    · exact ih hrest i (by omega)

def omittedRank (s : S) : Nat :=
  rank 258 (fun i => (stateBits s)[766+i]!)

theorem stateBits_index (s : S) (i : Nat) (hi : i < 1024) :
    (stateBits s)[i]! = s (Fin.ofNat 16 (i/64)) (indexCell (Fin.ofNat 64 (i%64))) := by
  have h := stateBits_get s (Fin.ofNat 16 (i/64)) (indexCell (Fin.ofNat 64 (i%64)))
  rw [cell_index] at h
  have hrow : i/64 < 16 := by omega
  have hc : i%64 < 64 := by omega
  simp only [Fin.val_ofNat,Nat.mod_eq_of_lt hrow,Nat.mod_eq_of_lt hc] at h
  rwa [show i/64*64+i%64 = i by omega] at h

/-- With equal retained coordinates, the omitted-bit rank distinguishes
all different base states. -/
theorem omittedRank_inj (x y : S)
    (hp : PH256Projection.project retainedCoords x = PH256Projection.project retainedCoords y)
    (hr : omittedRank x = omittedRank y) : x = y := by
  funext j p
  let i := j.val*64+(cellIndex p).val
  have hi : i < 1024 := by dsimp [i]; omega
  rw [← stateBits_get x j p,← stateBits_get y j p]
  change (stateBits x)[i]! = (stateBits y)[i]!
  by_cases hl : i < 766
  · rw [stateBits_index _ i hi,stateBits_index _ i hi]
    exact congrFun hp ⟨i,hl⟩
  · have hm : i-766 < 258 := by omega
    have h := rank_inj 258 (fun j => (stateBits x)[766+j]!) (fun j => (stateBits y)[766+j]!) hr (i-766) hm
    simpa only [show 766+(i-766) = i by omega] using h

def disj (a b : Expr) : Expr := .neg (.conj (.neg a) (.neg b))

/-- Strict unsigned comparison, starting at the low bit. Each new
higher bit overrides the previous comparison unless equal. -/
def ltExpr (a b : Sym) (base : Nat) : Nat → Expr
  | 0 => .xor (.leaf a[base]!) (.leaf a[base]!)
  | n+1 =>
    let x := Expr.leaf a[base+n]!
    let y := Expr.leaf b[base+n]!
    disj (.conj (.neg x) y) (.conj (.neg (.xor x y)) (ltExpr a b base n))

theorem ltExpr_valid (f : Cnf) (a b : Sym) (base n : Nat)
    (hbase : validLit f.vars a[base]!)
    (ha : ∀ i < n, validLit f.vars a[base+i]!)
    (hb : ∀ i < n, validLit f.vars b[base+i]!) :
    (ltExpr a b base n).valid f.vars := by
  induction n with
  | zero => exact ⟨hbase,hbase⟩
  | succ n ih =>
    exact ⟨⟨ha n (by omega),hb n (by omega)⟩,
      ⟨⟨ha n (by omega),hb n (by omega)⟩,
       ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega))⟩⟩

theorem lt_step (A B T : Nat) (x y : Bool) (ha : A < T) (hb : B < T) :
    (!(!(!x && y) && !(!(x ^^ y) && decide (A < B)))) =
      decide (A+(if x then T else 0) < B+(if y then T else 0)) := by
  cases x <;> cases y <;> simp_all <;> omega

theorem ltExpr_value (v : Assignment) (a b : Sym) (base n : Nat) :
    (ltExpr a b base n).eval v = decide
      (rank n (fun i => litValue v a[base+i]!) < rank n (fun i => litValue v b[base+i]!)) := by
  induction n with
  | zero => simp [ltExpr,Expr.eval,rank]
  | succ n ih =>
    have ha := rank_lt n (fun i => litValue v a[base+i]!)
    have hb := rank_lt n (fun i => litValue v b[base+i]!)
    simp only [ltExpr,disj,Expr.eval,ih,rank]
    exact lt_step _ _ _ _ _ ha hb

def assertExpr (a : Expr) : Build Unit := fun f =>
  let t := (compile a).run f
  (add #[t.1]).run t.2

theorem assertExpr_shape (a : Expr) (f : Cnf) :
    (assertExpr a).run f =
      let t := (compile a).run f
      (add #[t.1]).run t.2 := rfl

theorem assertExpr_witness (a : Expr) (f : Cnf) (v : Assignment)
    (hb : bounded f) (hs : satisfied f v) (hv : a.valid f.vars) (he : a.eval v = true) :
    Nonempty (UnitWitness f v ((assertExpr a).run f).2) := by
  have h := compile_witness a f v hb hs hv
  rw [assertExpr_shape]
  dsimp only
  generalize e : (compile a).run f = t at h ⊢
  have ht : litValue h.w t.1 = true := h.value.trans he
  have hcl : ∀ l ∈ (#[t.1] : Clause).toList, validLit t.2.vars l := by
    intro l hl
    change l ∈ [t.1] at hl
    rw [List.mem_singleton] at hl
    rw [hl]
    exact h.result_valid
  have hcs : clauseSat h.w #[t.1] := ⟨t.1,by simp,ht⟩
  have hres := add_preserves t.2 h.w #[t.1] h.bounds h.sat hcl hcs
  exact ⟨⟨h.w,h.monotone,h.agreement,hres.1,hres.2⟩⟩

def orderPair (a b : Sym) : Build Unit := assertExpr (ltExpr a b 766 258)

theorem rank_congr (n : Nat) (f g : Nat → Bool) (h : ∀ i < n, f i = g i) :
    rank n f = rank n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rank,rank,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem rank_rep (v : Assignment) (a : Sym) (x : S) (h : represents v a x) :
    rank 258 (fun i => litValue v a[766+i]!) = omittedRank x := by
  unfold omittedRank
  apply rank_congr
  intro i hi
  rw [rep_index _ _ _ h _ (by omega),stateBits_index _ _ (by omega)]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
theorem orderPair_witness (f : Cnf) (v : Assignment) (a b : Sym) (x y : S)
    (hb : bounded f) (hs : satisfied f v) (ha : symBounded f a) (hc : symBounded f b)
    (hx : represents v a x) (hy : represents v b y)
    (horder : omittedRank x < omittedRank y) :
    Nonempty (UnitWitness f v ((orderPair a b).run f).2) := by
  have hvalid : (ltExpr a b 766 258).valid f.vars :=
    ltExpr_valid f a b 766 258 (array_valid_at f a ha _ (by rw [hx.1]; omega))
      (fun i hi => array_valid_at f a ha _ (by rw [hx.1]; omega))
      (fun i hi => array_valid_at f b hc _ (by rw [hy.1]; omega))
  have hval : (ltExpr a b 766 258).eval v = true := by
    rw [ltExpr_value,rank_rep _ _ _ hx,rank_rep _ _ _ hy]
    exact decide_eq_true horder
  exact assertExpr_witness (ltExpr a b 766 258) f v hb hs hvalid hval


def orderAdjacent : List Sym → Build Unit
  | [] | [_] => pure ()
  | a::b::xs => fun f =>
    let h := (orderPair a b).run f
    (orderAdjacent (b::xs)).run h.2

theorem orderAdjacent_witness (xs : List Sym) (f : Cnf) (v : Assignment)
    (hb : bounded f) (hs : satisfied f v)
    (hv : ∀ a ∈ xs, symBounded f a ∧ a.size = 1024)
    (hh : xs.Pairwise (fun a b => omittedRank (decoded v a) < omittedRank (decoded v b))) :
    Nonempty (UnitWitness f v ((orderAdjacent xs).run f).2) := by
  induction xs generalizing f v with
  | nil => exact ⟨⟨v,Nat.le_refl _,agree_refl _ _,hb,hs⟩⟩
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨⟨v,Nat.le_refl _,agree_refl _ _,hb,hs⟩⟩
    | cons b xs =>
      obtain ⟨ha,hsa⟩ := hv a (by simp)
      obtain ⟨hc,hsb⟩ := hv b (by simp)
      have he := (List.pairwise_cons.mp hh).1 b (by simp)
      have h := orderPair_witness f v a b _ _ hb hs ha hc (decoded_rep _ _ hsa) (decoded_rep _ _ hsb) he
      have shape : (orderAdjacent (a::b::xs)).run f =
          (orderAdjacent (b::xs)).run ((orderPair a b).run f).2 := by
        rw [orderAdjacent]; simp only [StateT.run]
      rw [shape]
      generalize eg : (orderPair a b).run f = g at h ⊢
      obtain ⟨p⟩ := h
      have hv' : ∀ s ∈ b::xs, symBounded g.2 s ∧ s.size = 1024 := by
        intro s hs
        obtain ⟨hb',hsize⟩ := hv s (by simp [hs])
        exact ⟨symBounded_mono _ _ _ p.monotone hb',hsize⟩
      have hh' : (b::xs).Pairwise (fun a b => omittedRank (decoded p.w a) < omittedRank (decoded p.w b)) := by
        apply List.pairwise_iff_getElem.mpr
        intro i j hi hj hlt
        have hi' := List.getElem_mem hi
        have hj' := List.getElem_mem hj
        obtain ⟨hbi,hsi⟩ := hv ((b::xs)[i]) (by simp [hi'])
        obtain ⟨hbj,hsj⟩ := hv ((b::xs)[j]) (by simp [hj'])
        rw [decoded_agree f v p.w _ hsi hbi p.agreement,
          decoded_agree f v p.w _ hsj hbj p.agreement]
        exact List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hh).2 i j hi hj hlt
      obtain ⟨q⟩ := ih g.2 p.w p.bounds p.sat hv' hh'
      exact ⟨unitJoin f g.2 _ v p q⟩

/-- A genuine five-state witness can be sorted by omitted rank.
This proves the added ordering constraints are lossless. -/
theorem sort_witness (r n : Nat) (delta : S) (xs : Fin 5 → S)
    (hne : ∀ i j, xs i = xs j → i = j)
    (hp : ∀ i, PH256Projection.project retainedCoords (xs i) =
      PH256Projection.project retainedCoords (xs 0))
    (he : ∀ i, diffAt r n delta (xs i) = diffAt r n delta (xs 0)) :
    ∃ ys : Fin 5 → S,
      (∀ i j, ys i = ys j → i = j) ∧
      (∀ i, PH256Projection.project retainedCoords (ys i) =
        PH256Projection.project retainedCoords (ys 0)) ∧
      (∀ i, diffAt r n delta (ys i) = diffAt r n delta (ys 0)) ∧
      (∀ i j : Fin 5, i < j → omittedRank (ys i) < omittedRank (ys j)) := by
  let l := List.ofFn xs
  have hlen : l.length = 5 := List.length_ofFn
  have hnodup : l.Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj hlt heq
    have e := hne ⟨i,by simpa [hlen] using hi⟩ ⟨j,by simpa [hlen] using hj⟩
      (by simpa only [l,List.getElem_ofFn] using heq)
    have e' := congrArg Fin.val e
    change i = j at e'
    omega
  let cmp : S → S → Bool := fun a b => decide (omittedRank a ≤ omittedRank b)
  let sorted := l.mergeSort cmp
  have perm : sorted.Perm l := List.mergeSort_perm l cmp
  have hslen : sorted.length = 5 := perm.length_eq.trans hlen
  have hsnd : sorted.Nodup := perm.symm.nodup hnodup
  have hsorted : sorted.Pairwise (fun a b => omittedRank a ≤ omittedRank b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by intro a b c hab hbc; simpa [cmp] using Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
      (by intro a b; simp [cmp]; omega) l
    exact h.imp (fun h => of_decide_eq_true h)
  let ys : Fin 5 → S := fun i => sorted[i.val]'(by rw [hslen]; exact i.isLt)
  have hsource (i : Fin 5) : ∃ j : Fin 5, xs j = ys i := by
    have hm : ys i ∈ sorted := List.getElem_mem (by rw [hslen]; exact i.isLt)
    exact List.mem_ofFn.mp (perm.mem_iff.mp hm)
  have hproj (i : Fin 5) : PH256Projection.project retainedCoords (ys i) =
      PH256Projection.project retainedCoords (xs 0) := by
    obtain ⟨j,hj⟩ := hsource i
    rw [← hj]
    exact hp j
  have hend (i : Fin 5) : diffAt r n delta (ys i) = diffAt r n delta (xs 0) := by
    obtain ⟨j,hj⟩ := hsource i
    rw [← hj]
    exact he j
  have hd (i j : Fin 5) (h : ys i = ys j) : i = j := by
    apply Fin.eq_of_val_eq
    exact hsnd.getElem_inj.mp h
  refine ⟨ys,hd,fun i => (hproj i).trans (hproj 0).symm,
    fun i => (hend i).trans (hend 0).symm,?_⟩
  intro i j hij
  have hle : omittedRank (ys i) ≤ omittedRank (ys j) :=
    List.pairwise_iff_getElem.mp hsorted i.val j.val (by rw [hslen]; exact i.isLt)
      (by rw [hslen]; exact j.isLt) hij
  apply Nat.lt_of_le_of_ne hle
  intro h
  have e := omittedRank_inj (ys i) (ys j) ((hproj i).trans (hproj j).symm) h
  exact (Fin.ne_of_lt hij) (hd i j e)

def withOrdering (bases : List Sym) (body : Build Unit) : Build Unit := fun f =>
  let p := (orderAdjacent bases).run f
  body.run p.2

theorem withOrdering_shape (bases : List Sym) (body : Build Unit) (f : Cnf) :
    (withOrdering bases body).run f =
      let p := (orderAdjacent bases).run f
      body.run p.2 := rfl

theorem withOrdering_witness (bases : List Sym) (body : Build Unit) (f : Cnf) (v : Assignment)
    (hb : bounded f) (hs : satisfied f v)
    (hv : ∀ s ∈ bases, symBounded f s ∧ s.size = 1024)
    (hh : bases.Pairwise (fun a b => omittedRank (decoded v a) < omittedRank (decoded v b)))
    (next : ∀ g w, f.vars ≤ g.vars → agreeThrough f.vars v w → bounded g → satisfied g w →
      Nonempty (UnitWitness g w (body.run g).2)) :
    Nonempty (UnitWitness f v ((withOrdering bases body).run f).2) := by
  have h := orderAdjacent_witness bases f v hb hs hv hh
  rw [withOrdering_shape]
  dsimp only
  generalize eg : (orderAdjacent bases).run f = g at h ⊢
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := next g.2 p.w p.monotone p.agreement p.bounds p.sat
  exact ⟨unitJoin f g.2 _ v p q⟩

def keepNonDistinct : Constraint → Bool
  | .distinct _ _ => false
  | _ => true

def orderedCore (a : Sym) (r n : Nat) : Build Unit :=
  queryCore ((inputConstraints a).filter keepNonDistinct) (subState a 0) (baseStates a) r n

def orderedBody (a : Sym) (r n : Nat) : Build Unit :=
  withOrdering (baseStates a) (orderedCore a r n)

def orderedQuery (r n : Nat) : Build Unit :=
  allocateQuery 6144 (fun a => orderedBody a r n)

def orderedFormula (r n : Nat) : Std.Sat.CNF Nat :=
  toCNF ((orderedQuery r n).run {}).2

def orderedCnfText (r n : Nat) : String := dimacs ((orderedQuery r n).run {}).2

def orderedPinned (r n : Nat) : Build Unit :=
  allocateQuery 6144 fun a => do
    pin (subState a 0) (stateBits (PH256ProjectionExample.bitState 0))
    for i in [0:5] do
      pin (subState a (i+1)) (stateBits (PH256ProjectionExample.sample (Fin.ofNat 5 i)))
    orderedBody a r n

def orderedPinnedFormula (r n : Nat) : Std.Sat.CNF Nat :=
  toCNF ((orderedPinned r n).run {}).2

def orderedPinnedCnfText (r n : Nat) : String := dimacs ((orderedPinned r n).run {}).2

theorem baseStates_pairwise_rank (v : Assignment) (a : Sym) (ds : Nat → S)
    (hr : ∀ i < 6, represents v (subState a i) (ds i))
    (h : ∀ i j, i < j → j < 5 → omittedRank (ds (i+1)) < omittedRank (ds (j+1))) :
    (baseStates a).Pairwise (fun a b => omittedRank (decoded v a) < omittedRank (decoded v b)) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hi' : i < 5 := by simpa [baseStates] using hi
  have hj' : j < 5 := by simpa [baseStates] using hj
  simp only [baseStates,List.getElem_map,List.getElem_range]
  rw [decoded_eq _ _ _ (hr (i+1) (by omega)),decoded_eq _ _ _ (hr (j+1) (by omega))]
  exact h i j hij hj'

theorem orderedBody_witness (f : Cnf) (v : Assignment) (a : Sym) (ds : Nat → S)
    (r n : Nat) (hb : bounded f) (hs : satisfied f v)
    (ha : ∀ i < 6, symBounded f (subState a i))
    (hr : ∀ i < 6, represents v (subState a i) (ds i))
    (hn : ds 0 ≠ fun _ _ => false)
    (hp : ∀ i < 5, PH256Projection.project retainedCoords (ds (i+1)) =
      PH256Projection.project retainedCoords (ds 1))
    (hne : ∀ j i, j < i → i < 5 → ds (j+1) ≠ ds (i+1))
    (he : ∀ i < 5, diffAt r n (ds 0) (ds (i+1)) = diffAt r n (ds 0) (ds 1))
    (hord : ∀ i j, i < j → j < 5 → omittedRank (ds (i+1)) < omittedRank (ds (j+1))) :
    Nonempty (UnitWitness f v ((orderedBody a r n).run f).2) := by
  have hvalid : ∀ s ∈ baseStates a, symBounded f s ∧ s.size = 1024 := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    have h := List.mem_range.mp hi
    exact ⟨ha (i+1) (by omega),subState_size _ _⟩
  unfold orderedBody
  apply withOrdering_witness (baseStates a) (orderedCore a r n) f v hb hs hvalid
    (baseStates_pairwise_rank v a ds hr hord)
  intro g w hm hag hb' hs'
  have ha' : ∀ i < 6, symBounded g (subState a i) :=
    fun i hi => symBounded_mono _ _ _ hm (ha i hi)
  have hr' : ∀ i < 6, represents w (subState a i) (ds i) :=
    fun i hi => represents_agreeThrough _ _ _ _ _ (ha i hi) (hr i hi) hag
  unfold orderedCore
  apply queryCore_witness ((inputConstraints a).filter keepNonDistinct) (subState a 0) (baseStates a)
    r n (ds 0) (diffAt r n (ds 0) (ds 1)) g w hb' hs'
    (fun c hc => inputConstraints_valid g a ha' c (List.mem_filter.mp hc).1)
    (fun c hc => inputConstraints_holds w a ds hr' hn hp hne c (List.mem_filter.mp hc).1)
    (ha' 0 (by omega)) (hr' 0 (by omega))
  intro s hs
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  have hi' := List.mem_range.mp hi
  exact ⟨ha' (i+1) (by omega),ds (i+1),hr' (i+1) (by omega),he i hi'⟩

theorem ordered_sat_of_block (f : Cnf) (v : Assignment) (a : Sym × Cnf) (r n : Nat)
    (delta : S) (xs : Fin 5 → S) (p : BlockWitness f v a (concreteInputs delta xs))
    (hn : delta ≠ fun _ _ => false)
    (hne : ∀ i j, xs i = xs j → i = j)
    (hp : ∀ i, PH256Projection.project retainedCoords (xs i) =
      PH256Projection.project retainedCoords (xs 0))
    (he : ∀ i, diffAt r n delta (xs i) = diffAt r n delta (xs 0))
    (hord : ∀ i j : Fin 5, i < j → omittedRank (xs i) < omittedRank (xs j)) :
    ∃ v, Std.Sat.CNF.Sat v (toCNF ((orderedBody a.1 r n).run a.2).2) := by
  let ds := concreteInputs delta xs
  have hp' : ∀ i < 5, PH256Projection.project retainedCoords (ds (i+1)) =
      PH256Projection.project retainedCoords (ds 1) := by
    intro i hi
    change PH256Projection.project retainedCoords (concreteInputs delta xs (i+1)) =
      PH256Projection.project retainedCoords (concreteInputs delta xs (0+1))
    rw [concreteInputs_succ _ _ _ hi,concreteInputs_succ _ _ 0 (by decide)]
    exact hp ⟨i,hi⟩
  have hne' : ∀ j i, j < i → i < 5 → ds (j+1) ≠ ds (i+1) := by
    intro j i hj hi e
    have hj' : j < 5 := by omega
    change concreteInputs delta xs (j+1) = concreteInputs delta xs (i+1) at e
    rw [concreteInputs_succ _ _ _ hj',concreteInputs_succ _ _ _ hi] at e
    have e' := congrArg Fin.val (hne ⟨j,hj'⟩ ⟨i,hi⟩ e)
    change j = i at e'
    omega
  have he' : ∀ i < 5, diffAt r n (ds 0) (ds (i+1)) = diffAt r n (ds 0) (ds 1) := by
    intro i hi
    change diffAt r n delta (concreteInputs delta xs (i+1)) =
      diffAt r n delta (concreteInputs delta xs (0+1))
    rw [concreteInputs_succ _ _ _ hi,concreteInputs_succ _ _ 0 (by decide)]
    exact he ⟨i,hi⟩
  have ho' : ∀ i j, i < j → j < 5 → omittedRank (ds (i+1)) < omittedRank (ds (j+1)) := by
    intro i j hij hj
    have hi : i < 5 := by omega
    change omittedRank (concreteInputs delta xs (i+1)) < omittedRank (concreteInputs delta xs (j+1))
    rw [concreteInputs_succ _ _ _ hi,concreteInputs_succ _ _ _ hj]
    exact hord ⟨i,hi⟩ ⟨j,hj⟩ hij
  obtain ⟨q⟩ := orderedBody_witness a.2 p.w a.1 ds r n p.bounds p.sat p.symBound p.repr hn hp' hne' he' ho'
  exact ⟨satAssignment q.w,witness_toCNF _ _ q.bounds q.sat⟩

/-- Every actual unordered five-state witness has a canonically
ordered representative satisfying the generated ordered query. -/
theorem ordered_formula_sat (r n : Nat) (delta : S) (xs : Fin 5 → S)
    (hn : delta ≠ fun _ _ => false)
    (hne : ∀ i j, xs i = xs j → i = j)
    (hp : ∀ i, PH256Projection.project retainedCoords (xs i) =
      PH256Projection.project retainedCoords (xs 0))
    (he : ∀ i, diffAt r n delta (xs i) = diffAt r n delta (xs 0)) :
    ∃ v, Std.Sat.CNF.Sat v (orderedFormula r n) := by
  obtain ⟨ys,hyd,hyp,hye,hyo⟩ := sort_witness r n delta xs hne hp he
  let f : Cnf := {}
  let v : Assignment := fun _ => false
  have hb : bounded f := by simp [bounded,f]
  have hs : satisfied f v := by simp [satisfied,f]
  obtain ⟨p⟩ := block_witness f v (concreteInputs delta ys) hb hs
  have hbody := ordered_sat_of_block f v _ r n delta ys p hn hyd hyp hye hyo
  have hsat := allocate_sat 6144 (fun a => orderedBody a r n) f hbody
  simp only [orderedFormula,orderedQuery]
  exact hsat

/-- Sound transfer from an ordered unpinned UNSAT certificate.
As with the un-ordered theorem, no such full-round certificate is
yet established and this is not a sponge security proof. -/
theorem ordered_target256_certificate (r n : Nat) (cert : String)
    (hc : Std.Tactic.BVDecide.Reflect.verifyCert (orderedFormula r n) cert = true)
    (delta b : S) (hn : delta ≠ fun _ _ => false) :
    PH256Fibers.endpointCount r n delta b ≤ 2^768 := by
  apply PH256Projection.endpoint_target256_if_no_five r n delta b retainedCoords
  intro h
  obtain ⟨xs,hne,he,hp⟩ := h
  obtain ⟨v,hv⟩ := ordered_formula_sat r n delta xs hn hne hp he
  have hu := Std.Tactic.BVDecide.Reflect.verifyCert_correct _ _ hc v
  change Std.Sat.CNF.eval v (orderedFormula r n) = true at hv
  rw [hu] at hv
  exact Bool.noConfusion hv

/-- Physically alias equal retained coordinates rather than allocate
five copies and rely on equality clauses. The compact allocation
contains the difference, one common 766-bit projection, and five
258-bit omitted suffixes, for 3080 variables rather than 6144. -/
def compactIndex (i j : Nat) : Nat :=
  if i = 0 then j
  else if j < 766 then 1024+j
  else 1790+(i-1)*258+(j-766)

def expandBlock (a : Sym) : Sym :=
  (Array.range 6144).map fun k => a[compactIndex (k/1024) (k%1024)]!

def compactBits (ds : Nat → S) : Array Bool :=
  (Array.range 3080).map fun k =>
    if k < 1024 then (stateBits (ds 0))[k]!
    else if k < 1790 then (stateBits (ds 1))[k-1024]!
    else (stateBits (ds (1+(k-1790)/258)))[766+(k-1790)%258]!

theorem compactIndex_lt (i j : Nat) (hi : i < 6) (hj : j < 1024) :
    compactIndex i j < 3080 := by
  unfold compactIndex
  split
  · omega
  · split <;> omega

theorem expanded_subState_get (a : Sym) (i j : Nat) (hi : i < 6) (hj : j < 1024) :
    (subState (expandBlock a) i)[j]! = a[compactIndex i j]! := by
  rw [subState_get _ _ _ hj]
  have hk : i*1024+j < (expandBlock a).size := by simp [expandBlock]; omega
  rw [getElem!_pos (expandBlock a) _ hk]
  simp only [expandBlock,Array.getElem_map,Array.getElem_range]
  rw [show (i*1024+j)/1024 = i by omega,show (i*1024+j)%1024 = j by omega]

theorem compactBits_size (ds : Nat → S) : (compactBits ds).size = 3080 := by
  simp [compactBits]

theorem common_bits (ds : Nat → S)
    (hp : ∀ i < 5, PH256Projection.project retainedCoords (ds (i+1)) =
      PH256Projection.project retainedCoords (ds 1))
    (i j : Nat) (hi : 0 < i) (hi' : i < 6) (hj : j < 766) :
    (stateBits (ds i))[j]! = (stateBits (ds 1))[j]! := by
  rw [stateBits_index _ j (by omega),stateBits_index _ j (by omega)]
  have he := congrFun (hp (i-1) (by omega)) (⟨j,hj⟩ : Fin 766)
  change ds (i-1+1) _ _ = ds 1 _ _ at he
  rwa [show i-1+1 = i by omega] at he

theorem compactBits_get (ds : Nat → S)
    (hp : ∀ i < 5, PH256Projection.project retainedCoords (ds (i+1)) =
      PH256Projection.project retainedCoords (ds 1))
    (i j : Nat) (hi : i < 6) (hj : j < 1024) :
    (compactBits ds)[compactIndex i j]! = (stateBits (ds i))[j]! := by
  have hk : compactIndex i j < (compactBits ds).size := by
    rw [compactBits_size]; exact compactIndex_lt i j hi hj
  rw [getElem!_pos (compactBits ds) _ hk]
  simp only [compactBits,Array.getElem_map,Array.getElem_range]
  by_cases h0 : i = 0
  · subst i
    simp only [compactIndex,show j < 1024 from hj,↓reduceIte]
  · by_cases hlt : j < 766
    · simp only [compactIndex,ite_eq_right h0,ite_eq_left hlt]
      rw [ite_eq_right (show ¬ 1024+j < 1024 by omega),
        ite_eq_left (show 1024+j < 1790 by omega),Nat.add_sub_cancel_left]
      exact (common_bits ds hp i j (by omega) hi hlt).symm
    · simp only [compactIndex,ite_eq_right h0,ite_eq_right hlt]
      have hsub : j-766 < 258 := by omega
      have hdiv : (1790+(i-1)*258+(j-766)-1790)/258 = i-1 := by omega
      have hmod : (1790+(i-1)*258+(j-766)-1790)%258 = j-766 := by omega
      rw [ite_eq_right (show ¬ 1790+(i-1)*258+(j-766) < 1024 by omega),
        ite_eq_right (show ¬ 1790+(i-1)*258+(j-766) < 1790 by omega),hdiv,hmod,
        show 1+(i-1)=i by omega,show 766+(j-766)=j by omega]

/-- The compact aliased input block represents every genuine witness
with the shared projection. No possible such witness is removed. -/
theorem compactBlock_witness (f : Cnf) (v : Assignment) (ds : Nat → S)
    (hb : bounded f) (hs : satisfied f v)
    (hp : ∀ i < 5, PH256Projection.project retainedCoords (ds (i+1)) =
      PH256Projection.project retainedCoords (ds 1)) :
    Nonempty (BlockWitness f v
      (expandBlock ((freshN 3080).run f).1,((freshN 3080).run f).2) ds) := by
  let bits := compactBits ds
  let w := setBlock v f.vars bits
  have h := freshN_witness f v bits hb hs
  dsimp only at h
  have e : bits.size = 3080 := compactBits_size ds
  rw [← e]
  let a := (freshN bits.size).run f
  have hm : f.vars ≤ a.2.vars := by
    change f.vars ≤ ((freshN bits.size).run f).2.vars
    rw [freshN_vars]; omega
  refine ⟨⟨w,h.1,hm,h.2.1,h.2.2.1,?_,?_⟩⟩
  · intro i hi l hl
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hl
    have hj' : j < 1024 := by simpa only [Array.length_toList,subState_size] using hj
    have hidx : compactIndex i j < bits.size := by rw [e]; exact compactIndex_lt i j hi hj'
    have hval := (h.2.2.2 ⟨compactIndex i j,hidx⟩).1
    have el : (subState (expandBlock a.1) i)[j]! = l := by
      rw [getElem!_pos _ _ (by rw [subState_size]; exact hj')]
      exact he
    rw [expanded_subState_get _ _ _ hi hj'] at el
    rwa [el] at hval
  · intro i hi
    refine ⟨subState_size _ _,?_⟩
    intro j p
    have hj : j.val*64+(cellIndex p).val < 1024 := by omega
    have hidx : compactIndex i (j.val*64+(cellIndex p).val) < bits.size := by rw [e]; exact compactIndex_lt i _ hi hj
    rw [expanded_subState_get _ _ _ hi hj]
    have hval := (h.2.2.2 ⟨compactIndex i (j.val*64+(cellIndex p).val),hidx⟩).2
    rw [hval,← getElem!_pos bits _ hidx]
    change (compactBits ds)[compactIndex i (j.val*64+(cellIndex p).val)]! = _
    rw [compactBits_get ds hp _ _ hi hj,stateBits_get]

def compactQuery (r n : Nat) : Build Unit :=
  allocateQuery 3080 (fun a => orderedBody (expandBlock a) r n)

def compactFormula (r n : Nat) : Std.Sat.CNF Nat :=
  toCNF ((compactQuery r n).run {}).2

def compactCnfText (r n : Nat) : String := dimacs ((compactQuery r n).run {}).2

def compactPinned (r n : Nat) : Build Unit :=
  allocateQuery 3080 fun a => do
    let block := expandBlock a
    pin (subState block 0) (stateBits (PH256ProjectionExample.bitState 0))
    for i in [0:5] do
      pin (subState block (i+1)) (stateBits (PH256ProjectionExample.sample (Fin.ofNat 5 i)))
    orderedBody block r n

def compactPinnedFormula (r n : Nat) : Std.Sat.CNF Nat :=
  toCNF ((compactPinned r n).run {}).2

def compactPinnedCnfText (r n : Nat) : String := dimacs ((compactPinned r n).run {}).2

theorem compact_formula_sat (r n : Nat) (delta : S) (xs : Fin 5 → S)
    (hn : delta ≠ fun _ _ => false)
    (hne : ∀ i j, xs i = xs j → i = j)
    (hp : ∀ i, PH256Projection.project retainedCoords (xs i) =
      PH256Projection.project retainedCoords (xs 0))
    (he : ∀ i, diffAt r n delta (xs i) = diffAt r n delta (xs 0)) :
    ∃ v, Std.Sat.CNF.Sat v (compactFormula r n) := by
  obtain ⟨ys,hyd,hyp,hye,hyo⟩ := sort_witness r n delta xs hne hp he
  let ds := concreteInputs delta ys
  have hp' : ∀ i < 5, PH256Projection.project retainedCoords (ds (i+1)) =
      PH256Projection.project retainedCoords (ds 1) := by
    intro i hi
    change PH256Projection.project retainedCoords (concreteInputs delta ys (i+1)) =
      PH256Projection.project retainedCoords (concreteInputs delta ys (0+1))
    rw [concreteInputs_succ _ _ _ hi,concreteInputs_succ _ _ 0 (by decide)]
    exact hyp ⟨i,hi⟩
  let f : Cnf := {}
  let v : Assignment := fun _ => false
  have hb : bounded f := by simp [bounded,f]
  have hs : satisfied f v := by simp [satisfied,f]
  obtain ⟨p⟩ := compactBlock_witness f v ds hb hs hp'
  have hbody := ordered_sat_of_block f v _ r n delta ys p hn hyd hyp hye hyo
  have hsat := allocate_sat 3080 (fun a => orderedBody (expandBlock a) r n) f hbody
  simp only [compactFormula,compactQuery]
  exact hsat

theorem compact_target256_certificate (r n : Nat) (cert : String)
    (hc : Std.Tactic.BVDecide.Reflect.verifyCert (compactFormula r n) cert = true)
    (delta b : S) (hn : delta ≠ fun _ _ => false) :
    PH256Fibers.endpointCount r n delta b ≤ 2^768 := by
  apply PH256Projection.endpoint_target256_if_no_five r n delta b retainedCoords
  intro h
  obtain ⟨xs,hne,he,hp⟩ := h
  obtain ⟨v,hv⟩ := compact_formula_sat r n delta xs hn hne hp he
  have hu := Std.Tactic.BVDecide.Reflect.verifyCert_correct _ _ hc v
  change Std.Sat.CNF.eval v (compactFormula r n) = true at hv
  rw [hu] at hv
  exact Bool.noConfusion hv

end PheroHash.Security.PH256ProjectionOrder
