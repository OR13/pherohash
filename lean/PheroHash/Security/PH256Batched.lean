import PheroHash.Security.PH256CapacityEncoder

/-! Verified bit-sliced evaluation over many independent first-block
inputs. Each bit of a BitVec is one lane, not a state coordinate.
Packing after each elementary update avoids exponential recomputation. -/
namespace PheroHash.Security.PH256Batched
open PheroHash.General
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256CapacityEncoder
open PheroHash.General.PH256

abbrev BRow (w : Nat) := Cell 8 → BitVec w
abbrev BState (w : Nat) := Fin 16 → BRow w
abbrev BTable (w : Nat) := Array (Array (Array (BitVec w)))

def lane {w : Nat} (s : BState w) (i : Fin w) : S := fun j p => (s j p).getLsbD i.val
def bRow {w : Nat} (s : BState w) (j : Nat) : BRow w := s (Fin.ofNat 16 j)
def bSet {w : Nat} (s : BState w) (j : Nat) (f : BRow w) : BState w :=
  fun i => if i = Fin.ofNat 16 j then f else s i

def bReact {w : Nat} (s : BState w) : BState w := fun i p =>
  let r := fun k => s (Fin.ofNat 16 (i.val+k)) p
  r 0 ^^^ ((~~~r 1) &&& r 2) ^^^ (((~~~r 1) &&& (~~~r 3)) &&& r 4)

def bHunt {w : Nat} (s : BState w) (h : PheroHash.General.Hunt 8) : BState w :=
  bSet s h.prey (fun p => bRow s h.prey p ^^^
    (bRow s h.pred (cadd p h.pm) &&& (~~~bRow s h.other (cadd p h.om))))

def bMoved {w : Nat} (ms : List (Cell 8)) (f : BRow w) (p : Cell 8) : BitVec w :=
  ms.foldr (fun m b => f (cadd p m) ^^^ b) (0 : BitVec w)

def bLeak {w : Nat} (r : Nat) (s : BState w) (k : Nat) : BState w :=
  bSet s (k+PH256.design.jump) (fun p => bRow s (k+PH256.design.jump) p ^^^
    bMoved (PH256.design.leak r k) (bRow s k) p)

def bSpread {w : Nat} (r : Nat) (s : BState w) (k : Nat) : BState w :=
  bSet s k (fun p => bRow s k p ^^^ bMoved (PH256.design.spread r k) (bRow s k) p)

def bConstant {w : Nat} (r : Nat) (s : BState w) : BState w :=
  fun j p => if PH256.design.rc r j.val p then ~~~s j p else s j p

theorem lane_react {w} (s : BState w) (i : Fin w) :
    lane (bReact s) i = PheroHash.General.react (lane s i) := by
  funext j p
  simp [lane,bReact,PheroHash.General.react,PheroHash.General.kappa,PheroHash.General.cellOf,
    i.isLt]

theorem lane_hunt {w} (s : BState w) (i : Fin w) (h : PheroHash.General.Hunt 8) :
    lane (bHunt s h) i = PheroHash.General.huntStep (lane s i) h := by
  funext j p
  by_cases e : j = Fin.ofNat 16 h.prey <;>
    simp [lane,bHunt,bSet,bRow,PheroHash.General.huntStep,PheroHash.General.setRow,
      PheroHash.General.row,PheroHash.General.xr,PheroHash.General.an,PheroHash.General.nt,
      PheroHash.General.shift,e,i.isLt]

theorem lane_moved {w} (ms : List (Cell 8)) (f : BRow w) (p : Cell 8) (i : Fin w) :
    (bMoved ms f p).getLsbD i.val = PheroHash.General.moved ms (fun p => (f p).getLsbD i.val) p := by
  induction ms with
  | nil => simp [bMoved,PheroHash.General.moved,PheroHash.General.xsum,PheroHash.General.zr]
  | cons m ms ih =>
    change (f (cadd p m) ^^^ bMoved ms f p).getLsbD i.val =
      ((f (cadd p m)).getLsbD i.val ^^ PheroHash.General.moved ms (fun p => (f p).getLsbD i.val) p)
    rw [BitVec.getLsbD_xor,ih]

theorem lane_leak {w} (r : Nat) (s : BState w) (k : Nat) (i : Fin w) :
    lane (bLeak r s k) i = PH256CachedPrefix.leakUpdate r (lane s i) k := by
  funext j p
  by_cases e : j = Fin.ofNat 16 (k+PH256.design.jump) <;>
    simp [lane,bLeak,bSet,bRow,PH256CachedPrefix.leakUpdate,PheroHash.General.setRow,
      PheroHash.General.row,PheroHash.General.xr,e]
  rw [← BitVec.getLsbD_eq_getElem i.isLt]
  exact lane_moved _ _ _ _

theorem lane_spread {w} (r : Nat) (s : BState w) (k : Nat) (i : Fin w) :
    lane (bSpread r s k) i = PH256CachedPrefix.spreadUpdate r (lane s i) k := by
  funext j p
  by_cases e : j = Fin.ofNat 16 k <;>
    simp [lane,bSpread,bSet,bRow,PH256CachedPrefix.spreadUpdate,PheroHash.General.setRow,
      PheroHash.General.row,PheroHash.General.spreadRow,PheroHash.General.xr,e]
  rw [← BitVec.getLsbD_eq_getElem i.isLt]
  exact lane_moved _ _ _ _

theorem lane_constant {w} (r : Nat) (s : BState w) (i : Fin w) :
    lane (bConstant r s) i = PheroHash.General.addConstant PH256.design r (lane s i) := by
  funext j p
  cases h : PH256.design.rc r j.val p <;>
    simp [lane,bConstant,PheroHash.General.addConstant,PheroHash.General.xr,h,i.isLt]

@[noinline] def bPack {w : Nat} (s : BState w) : BTable w :=
  Array.ofFn (n := 16) (fun i => Array.ofFn (n := 8) fun y => Array.ofFn (n := 8) fun x => s i (x,y))
@[noinline] def bUnpack {w : Nat} (a : BTable w) : BState w :=
  fun i p => a[i.val]![p.2.val]![p.1.val]!

theorem bUnpack_pack {w} (s : BState w) : bUnpack (bPack s) = s := by
  funext i p
  simp [bUnpack,bPack,getElem!_pos]

def bFold {w : Nat} {α : Type} (step : BState w → α → BState w) (a : BTable w) (xs : List α) : BTable w :=
  xs.foldl (fun a x => bPack (step (bUnpack a) x)) a

theorem lane_fold {w} {α : Type} (step : BState w → α → BState w) (step' : S → α → S)
    (h : ∀ s x (i : Fin w), lane (step s x) i = step' (lane s i) x)
    (a : BTable w) (xs : List α) (i : Fin w) :
    lane (bUnpack (bFold step a xs)) i = xs.foldl step' (lane (bUnpack a) i) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [bFold,List.foldl_cons]
    rw [← bFold,ih,bUnpack_pack,h]

@[noinline] def bRound {w : Nat} (a : BTable w) (r : Nat) : BTable w :=
  let b := bPack (bReact (bUnpack a))
  let c := bFold bHunt b PH256.design.hunts
  let d := bFold (bLeak r) c (List.range 16)
  let e := bFold (bSpread r) d (List.range 16)
  bPack (bConstant r (bUnpack e))

theorem lane_round {w} (a : BTable w) (r : Nat) (i : Fin w) :
    lane (bUnpack (bRound a r)) i = PheroHash.General.round PH256.design r (lane (bUnpack a) i) := by
  unfold bRound PheroHash.General.round
  dsimp only
  rw [bUnpack_pack,lane_constant,lane_fold _ _ (lane_spread r),
    lane_fold _ _ (lane_leak r),lane_fold _ _ (fun s x i => lane_hunt s i x),bUnpack_pack,lane_react]
  rfl

def bPrefix {w : Nat} : Nat → BTable w → BTable w
  | 0,a => a
  | n+1,a => bRound (bPrefix n a) n

theorem lane_prefix {w} (n : Nat) (a : BTable w) (i : Fin w) :
    lane (bUnpack (bPrefix n a)) i = runPrefix 0 n (lane (bUnpack a) i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bPrefix,lane_round,runPrefix,Nat.zero_add,ih]

/-! Enumerate a contiguous k-bit input slice in 2^k lanes, including
the zero anchor in lane 0. A masked AND over capacity bits identifies
exactly the lanes with the anchor capacity. -/

def pattern (k b : Nat) : BitVec (2^k) :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin (2^k) => i.val.testBit b)).cast (by simp)

theorem pattern_lane (k b : Nat) (i : Fin (2^k)) :
    (pattern k b).getLsbD i.val = i.val.testBit b := by
  unfold pattern
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,← List.getElem_eq_getD false,List.getElem_ofFn]
  simp

def laneInput (lo k : Nat) (i : Fin (2^k)) : S := fun j p =>
  let x := j.val*64+(cellIndex p).val
  if lo ≤ x ∧ x < lo+k then i.val.testBit (x-lo) else false

@[noinline] def bInput (lo k : Nat) : BTable (2^k) :=
  let pats := (Array.range k).map (pattern k)
  bPack fun j p =>
    let x := j.val*64+(cellIndex p).val
    if lo ≤ x ∧ x < lo+k then pats[x-lo]! else 0

theorem lane_input (lo k : Nat) (i : Fin (2^k)) :
    lane (bUnpack (bInput lo k)) i = laneInput lo k i := by
  unfold bInput
  dsimp only
  rw [bUnpack_pack]
  funext j p
  unfold lane laneInput
  dsimp only
  split
  · rename_i h
    rw [getElem!_pos _ _ (by simp; omega)]
    simp only [Array.getElem_map,Array.getElem_range,pattern_lane]
  · simp

theorem laneInput_zero (lo k : Nat) (i : Fin (2^k)) (h : i.val = 0) :
    laneInput lo k i = PH256.initial := by
  funext j p
  simp [laneInput,PH256.initial,h]

def capVector {w : Nat} (s : BState w) (i : Nat) : BitVec w :=
  s (Fin.ofNat 16 (i/64)) (indexCell (Fin.ofNat 64 (i%64)))

def equalAnchor {w : Nat} (a : BitVec w) : BitVec w :=
  if a.getLsbD 0 then a else ~~~a

theorem equalAnchor_true {w} (a : BitVec w) (i : Fin w)
    (h : a.getLsbD i.val = a.getLsbD 0) : (equalAnchor a).getLsbD i.val = true := by
  unfold equalAnchor
  split
  · rename_i he
    rwa [h]
  · rename_i he
    rw [BitVec.getLsbD_not,h]
    simp [i.isLt,he]

def andMask {w : Nat} (xs : List (BitVec w)) : BitVec w :=
  xs.foldr (fun a b => a &&& b) (BitVec.allOnes w)

theorem andMask_true {w} (xs : List (BitVec w)) (i : Fin w)
    (h : ∀ a ∈ xs, a.getLsbD i.val = true) : (andMask xs).getLsbD i.val = true := by
  induction xs with
  | nil => simp [andMask,i.isLt]
  | cons a as ih =>
    change (a &&& andMask as).getLsbD i.val = true
    rw [BitVec.getLsbD_and,h a (by simp),ih (fun v hv => h v (by simp [hv]))]
    rfl

@[noinline] def capacityMatchMask (lo k n : Nat) : BitVec (2^k) :=
  let out := bPrefix n (bInput lo k)
  andMask (capacityIndices.map fun i => equalAnchor (capVector (bUnpack out) i))

theorem capacityMatch_contains (lo k n : Nat) (i : Fin (2^k))
    (h : PH256.capacity (runPrefix 0 n (laneInput lo k i)) =
      PH256.capacity (runPrefix 0 n PH256.initial)) :
    (capacityMatchMask lo k n).getLsbD i.val = true := by
  unfold capacityMatchMask
  dsimp only
  apply andMask_true
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  apply equalAnchor_true
  let zero : Fin (2^k) := ⟨0,Nat.two_pow_pos _⟩
  have he1 := lane_prefix n (bInput lo k) i
  have he2 := lane_prefix n (bInput lo k) zero
  rw [lane_input] at he1 he2
  rw [laneInput_zero lo k zero rfl] at he2
  have hcap := cap_eq_stateBit _ _ h j (capacityIndex_bound j hj).1 (capacityIndex_bound j hj).2
  unfold stateBit at hcap
  rw [← he1,← he2] at hcap
  exact hcap

/-- A checked mask of exactly one excludes every nonzero lane,
not just a sampled subset. The conclusion is anchored at zero. -/
theorem batch_certificate (lo k n : Nat) (hcheck : capacityMatchMask lo k n = 1)
    (i : Fin (2^k)) (hi : i.val ≠ 0) :
    PH256.capacity (runPrefix 0 n (laneInput lo k i)) ≠
      PH256.capacity (runPrefix 0 n PH256.initial) := by
  intro h
  have hm := capacityMatch_contains lo k n i h
  rw [hcheck] at hm
  have hpow : 1 < 2^i.val := by
    cases e : i.val with
    | zero => exact False.elim (hi e)
    | succ n => rw [Nat.pow_succ]; have hp := Nat.two_pow_pos n; omega
  have hbit : (1 : BitVec (2^k)).getLsbD i.val = false := by
    change (BitVec.ofNat _ 1).getLsbD _ = false
    rw [BitVec.getLsbD_ofNat,Nat.testBit_lt_two_pow hpow]
    simp
  rw [hbit] at hm
  exact Bool.noConfusion hm

theorem actual_batch_certificate (lo k : Nat) (hcheck : capacityMatchMask lo k 44 = 1)
    (i : Fin (2^k)) (hi : i.val ≠ 0) :
    PH256.capacity (PH256.permutation (laneInput lo k i)) ≠ PH256.capacity (PH256.permutation PH256.initial) := by
  simpa only [prefix_full] using batch_certificate lo k 44 hcheck i hi

def encodeLane (lo k : Nat) (s : S) : Fin (2^k) :=
  let bits := (BitVec.ofBoolListLE (List.ofFn fun i : Fin k => stateBit s (lo+i.val))).cast (by simp)
  ⟨bits.toNat,bits.isLt⟩

theorem encodeLane_bit (lo k : Nat) (s : S) (b : Nat) (hb : b < k) :
    (encodeLane lo k s).val.testBit b = stateBit s (lo+b) := by
  let bs := List.ofFn fun i : Fin k => stateBit s (lo+i.val)
  let bits := (BitVec.ofBoolListLE bs).cast (show bs.length = k by simp [bs])
  change bits.toNat.testBit b = _
  change bits.getLsbD b = _
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,← List.getElem_eq_getD false]
  · exact List.getElem_ofFn (by simpa using hb)

theorem stateBit_coordinate (s : S) (j : Fin 16) (p : Cell 8) :
    stateBit s (j.val*64+(cellIndex p).val) = s j p := by
  unfold stateBit
  have hrow : (j.val*64+(cellIndex p).val)/64 = j.val := by omega
  have hcell : (j.val*64+(cellIndex p).val)%64 = (cellIndex p).val := by omega
  rw [hrow,hcell]
  have hr : Fin.ofNat 16 j.val = j := by apply Fin.eq_of_val_eq; simp
  have hc : Fin.ofNat 64 (cellIndex p).val = cellIndex p := by apply Fin.eq_of_val_eq; simp
  rw [hr,hc,index_cell]

theorem encodeLane_covers (lo k : Nat) (s : S) (h : slice lo (lo+k) s) :
    laneInput lo k (encodeLane lo k s) = s := by
  funext j p
  let x := j.val*64+(cellIndex p).val
  have hx : x < 1024 := by dsimp [x]; omega
  change (if lo ≤ x ∧ x < lo+k then (encodeLane lo k s).val.testBit (x-lo)
    else false) = s j p
  split
  · rename_i hs
    rw [encodeLane_bit _ _ _ _ (by omega),show lo+(x-lo) = x by omega,stateBit_coordinate]
  · rename_i hs
    have hz := h x hx (by omega)
    rw [stateBit_coordinate] at hz
    exact hz.symm

/-- Full coverage of the declared slice, rather than just samples
selected by a test driver. The equality premise is checked by
evaluation of the verified batched evaluator. -/
theorem actual_batch_slice_certificate (lo k : Nat) (hcheck : capacityMatchMask lo k 44 = 1)
    (s : S) (hs : slice lo (lo+k) s) (hne : s ≠ PH256.initial) :
    PH256.capacity (PH256.permutation s) ≠ PH256.capacity (PH256.permutation PH256.initial) := by
  have hc := encodeLane_covers lo k s hs
  have hi : (encodeLane lo k s).val ≠ 0 := by
    intro hz
    have he := laneInput_zero lo k _ hz
    exact hne (hc.symm.trans he)
  have hb := actual_batch_certificate lo k hcheck (encodeLane lo k s) hi
  rwa [hc] at hb

end PheroHash.Security.PH256Batched
