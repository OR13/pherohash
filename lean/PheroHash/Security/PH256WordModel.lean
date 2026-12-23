import PheroHash.Security.PH256CachedPrefix
import PheroHash.Security.PH256Goals

/-! Word-oriented mathematical model of the PH-256 scalar implementation.
A word holds the 64 cells of one chemical, little-endian in x+8*y order.
The refinement theorem is about this model, not the Rust compiler. -/
namespace PheroHash.Security.PH256WordModel
open PheroHash.General
open PheroHash.General.PH256
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Trace

abbrev W := Fin 16 → BitVec 64

def unpack (s : W) : S := fun i p => (s i).getLsbD (cellIndex p).val

def pack (s : S) : W := fun i =>
  (BitVec.ofBoolListLE (List.ofFn fun k : Fin 64 => s i (indexCell k))).cast (by simp)

theorem unpack_pack (s : S) : unpack (pack s) = s := by
  funext i p
  unfold unpack pack
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,← List.getElem_eq_getD false,List.getElem_ofFn,index_cell]
  simp

theorem pack_unpack (s : W) : pack (unpack s) = s := by
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  unfold pack unpack
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,← List.getElem_eq_getD false,List.getElem_ofFn,cell_index]
  simpa using hk

def wRow (s : W) (i : Nat) := s (Fin.ofNat 16 i)
def wSet (s : W) (i : Nat) (v : BitVec 64) : W :=
  fun j => if j = Fin.ofNat 16 i then v else s j

def wReact (s : W) : W := fun i =>
  let x := fun k => s (Fin.ofNat 16 (i.val+k))
  let n1 := ~~~x 1
  x 0 ^^^ (n1 &&& x 2) ^^^ (n1 &&& (~~~x 3) &&& x 4)

theorem unpack_react (s : W) : unpack (wReact s) = PheroHash.General.react (unpack s) := by
  funext j p
  simp [unpack,wReact,PheroHash.General.react,PheroHash.General.kappa,PheroHash.General.cellOf,(cellIndex p).isLt]

/-- Horizontal rotation as two disjoint masked shifts, exactly the scalar
word expression in the implementation's mv routine. -/
def lowMask (a : Nat) : BitVec 64 :=
  0x0101010101010101#64 * (BitVec.ofNat 64 (2^(8-a)-1))

def horizontal (a : Nat) (w : BitVec 64) : BitVec 64 :=
  if a = 0 then w else
    ((w &&& lowMask a) <<< a) ||| ((w &&& ~~~lowMask a) >>> (8-a))

def forward (x : Fin 8) : Nat := (8-x.val)%8

/-- Rust's rem_euclid(8) forward displacement is the exact inverse
of the source-index displacement in the bit-level reference. -/
theorem forward_neg (z : Int) :
    forward (Fin.ofNat 8 ((-z)%8).toNat) = (z%8).toNat := by
  unfold forward
  simp only [Fin.val_ofNat]
  omega

theorem move_offsets (m : PH256.Move) :
    forward (PH256.toCell m).1 = (m.1%8).toNat ∧
    forward (PH256.toCell m).2 = (m.2%8).toNat :=
  ⟨forward_neg m.1,forward_neg m.2⟩

-- For each finite cell/rotation, the chosen source is in the correct
-- byte. The false arm is masked out. These are arithmetic/table facts
-- about indices and the public mask, independent of the word.
def leftValid (a i : Nat) : Bool :=
  (decide (i < 64) && !decide (i < a) && (lowMask a).getLsbD (i-a))
def rightValid (a i : Nat) : Bool :=
  (decide (8-a+i < 64) && !(lowMask a).getLsbD (8-a+i))

theorem horizontal_index (m x y : Fin 8) :
    let a := forward m
    let i := x.val+8*y.val
    let j := (x+m).val+8*y.val
    a ≠ 0 →
      (leftValid a i = true ∧ rightValid a i = false ∧ i-a = j) ∨
      (leftValid a i = false ∧ rightValid a i = true ∧ 8-a+i = j) := by
  revert m x y
  decide +kernel

theorem horizontal_bit (m x y : Fin 8) (w : BitVec 64) :
    (horizontal (forward m) w).getLsbD (x.val+8*y.val) =
      w.getLsbD ((x+m).val+8*y.val) := by
  by_cases h : forward m = 0
  · have hm : m = 0 := by
      apply Fin.ext
      unfold forward at h
      omega
    simp [horizontal,forward,hm]
  · have he := horizontal_index m x y h
    simp only [horizontal,ite_eq_right h,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_not]
    -- Factor the two guard conditions before using the finite arithmetic fact.
    let a := forward m
    let i := x.val+8*y.val
    let j := (x+m).val+8*y.val
    change ((decide (i < 64) && !decide (i < a) && (w.getLsbD (i-a) && (lowMask a).getLsbD (i-a))) ||
      (w.getLsbD (8-a+i) && (decide (8-a+i < 64) && !(lowMask a).getLsbD (8-a+i)))) = w.getLsbD j
    change (leftValid a i = true ∧ rightValid a i = false ∧ i-a = j) ∨
      (leftValid a i = false ∧ rightValid a i = true ∧ 8-a+i = j) at he
    rw [show (decide (i < 64) && !decide (i < a) && (w.getLsbD (i-a) && (lowMask a).getLsbD (i-a))) =
      (w.getLsbD (i-a) && leftValid a i) by
        unfold leftValid
        cases decide (i < 64) <;> cases decide (i < a) <;> cases w.getLsbD (i-a) <;>
          cases (lowMask a).getLsbD (i-a) <;> rfl]
    change ((w.getLsbD (i-a) && leftValid a i) || (w.getLsbD (8-a+i) && rightValid a i)) = w.getLsbD j
    rcases he with ⟨hl,hr,hi⟩ | ⟨hl,hr,hi⟩ <;> simp [hl,hr,hi]

def wMove (m : Cell 8) (w : BitVec 64) : BitVec 64 :=
  (horizontal (forward m.1) w).rotateLeft (8*forward m.2)

theorem vertical_index (m x y : Fin 8) :
    let a := 8*forward m
    let i := x.val+8*y.val
    a < 64 ∧
    (if i < a then 64-a+i else i-a) = x.val+8*(y+m).val := by
  revert m x y
  decide +kernel

theorem move_bit (m p : Cell 8) (w : BitVec 64) :
    (wMove m w).getLsbD (cellIndex p).val =
      w.getLsbD (cellIndex (cadd p m)).val := by
  have h := vertical_index m.2 p.1 p.2
  unfold wMove
  rw [BitVec.getLsbD_rotateLeft_of_le h.1]
  have hi : (cellIndex p).val < 64 := (cellIndex p).isLt
  simp only [hi,decide_true,Bool.true_and]
  have h' : (if (cellIndex p).val < 8*forward m.2 then
      64-8*forward m.2+(cellIndex p).val else (cellIndex p).val-8*forward m.2) =
      p.1.val+8*(p.2+m.2).val := h.2
  rw [← apply_ite (fun i => (horizontal (forward m.1) w).getLsbD i),h']
  exact horizontal_bit m.1 p.1 (p.2+m.2) w


def wHunt (s : W) (h : PheroHash.General.Hunt 8) : W :=
  wSet s h.prey (wRow s h.prey ^^^
    (wMove h.pm (wRow s h.pred) &&& (~~~wMove h.om (wRow s h.other))))

theorem unpack_hunt (s : W) (h : PheroHash.General.Hunt 8) :
    unpack (wHunt s h) = PheroHash.General.huntStep (unpack s) h := by
  funext j p
  by_cases e : j = Fin.ofNat 16 h.prey <;>
    simp [unpack,wHunt,wSet,wRow,PheroHash.General.huntStep,PheroHash.General.setRow,
      PheroHash.General.row,PheroHash.General.xr,PheroHash.General.an,PheroHash.General.nt,
      PheroHash.General.shift,e,(cellIndex p).isLt]
  simp only [← BitVec.getLsbD_eq_getElem]
  rw [move_bit,move_bit]

def wMoved (ms : List (Cell 8)) (w : BitVec 64) : BitVec 64 :=
  ms.foldr (fun m b => wMove m w ^^^ b) 0

theorem moved_bit (ms : List (Cell 8)) (w : BitVec 64) (p : Cell 8) :
    (wMoved ms w).getLsbD (cellIndex p).val =
      PheroHash.General.moved ms (fun p => w.getLsbD (cellIndex p).val) p := by
  induction ms with
  | nil => simp [wMoved,PheroHash.General.moved,PheroHash.General.xsum,PheroHash.General.zr]
  | cons m ms ih =>
    change (wMove m w ^^^ wMoved ms w).getLsbD (cellIndex p).val =
      (w.getLsbD (cellIndex (cadd p m)).val ^^
        PheroHash.General.moved ms (fun p => w.getLsbD (cellIndex p).val) p)
    rw [BitVec.getLsbD_xor,move_bit,ih]

def wLeak (r : Nat) (s : W) (k : Nat) : W :=
  wSet s (k+PH256.design.jump) (wRow s (k+PH256.design.jump) ^^^
    wMoved (PH256.design.leak r k) (wRow s k))

def wSpread (r : Nat) (s : W) (k : Nat) : W :=
  wSet s k (wRow s k ^^^ wMoved (PH256.design.spread r k) (wRow s k))

theorem unpack_leak (r : Nat) (s : W) (k : Nat) :
    unpack (wLeak r s k) = PH256CachedPrefix.leakUpdate r (unpack s) k := by
  funext j p
  by_cases e : j = Fin.ofNat 16 (k+PH256.design.jump) <;>
    simp [unpack,wLeak,wSet,wRow,PH256CachedPrefix.leakUpdate,PheroHash.General.setRow,
      PheroHash.General.row,PheroHash.General.xr,e]
  rw [← BitVec.getLsbD_eq_getElem (cellIndex p).isLt]
  exact moved_bit _ _ _

theorem unpack_spread (r : Nat) (s : W) (k : Nat) :
    unpack (wSpread r s k) = PH256CachedPrefix.spreadUpdate r (unpack s) k := by
  funext j p
  by_cases e : j = Fin.ofNat 16 k <;>
    simp [unpack,wSpread,wSet,wRow,PH256CachedPrefix.spreadUpdate,PheroHash.General.setRow,
      PheroHash.General.row,PheroHash.General.spreadRow,PheroHash.General.xr,e]
  rw [← BitVec.getLsbD_eq_getElem (cellIndex p).isLt]
  exact moved_bit _ _ _

def wConstant (r : Nat) (s : W) : W :=
  fun j => s j ^^^ PH256.rcWords[r*16+j.val]!

theorem unpack_constant (r : Nat) (s : W) :
    unpack (wConstant r s) = PheroHash.General.addConstant PH256.design r (unpack s) := by
  funext j p
  simp [unpack,wConstant,PheroHash.General.addConstant,PheroHash.General.xr,
    PH256.design,PH256.encW,cellIndex]

abbrev Table := Array (BitVec 64)

@[noinline] def wPack (s : W) : Table := Array.ofFn s
@[noinline] def wUnpack (a : Table) : W := fun i => a[i.val]!

theorem wUnpack_pack (s : W) : wUnpack (wPack s) = s := by
  funext i
  simp [wUnpack,wPack,getElem!_pos]

def wFold {α : Type} (step : W → α → W) (a : Table) (xs : List α) : Table :=
  xs.foldl (fun a x => wPack (step (wUnpack a) x)) a

theorem unpack_fold {α : Type} (step : W → α → W) (step' : S → α → S)
    (h : ∀ s x, unpack (step s x) = step' (unpack s) x)
    (a : Table) (xs : List α) :
    unpack (wUnpack (wFold step a xs)) = xs.foldl step' (unpack (wUnpack a)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [wFold,List.foldl_cons]
    rw [← wFold,ih,wUnpack_pack,h]

@[noinline] def wRound (a : Table) (r : Nat) : Table :=
  let b := wPack (wReact (wUnpack a))
  let c := wFold wHunt b PH256.design.hunts
  let d := wFold (wLeak r) c (List.range 16)
  let e := wFold (wSpread r) d (List.range 16)
  wPack (wConstant r (wUnpack e))

theorem unpack_round (a : Table) (r : Nat) :
    unpack (wUnpack (wRound a r)) = PheroHash.General.round PH256.design r (unpack (wUnpack a)) := by
  unfold wRound PheroHash.General.round
  dsimp only
  rw [wUnpack_pack,unpack_constant,unpack_fold _ _ (unpack_spread r),
    unpack_fold _ _ (unpack_leak r),unpack_fold _ _ unpack_hunt,wUnpack_pack,unpack_react]
  rfl

def wPrefix : Nat → Table → Table
  | 0,a => a
  | n+1,a => wRound (wPrefix n a) n

theorem unpack_prefix (n : Nat) (a : Table) :
    unpack (wUnpack (wPrefix n a)) = runPrefix 0 n (unpack (wUnpack a)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wPrefix,unpack_round,runPrefix,Nat.zero_add,ih]

/-- The 44-round word model agrees on every input with the bit-level
reference used by the security model, not merely the test vectors. -/
theorem unpack_permutation (s : W) :
    unpack (wUnpack (wPrefix 44 (wPack s))) = PH256.permutation (unpack s) := by
  rw [unpack_prefix,wUnpack_pack]
  rfl

/-- One little-endian word from eight consecutive input bytes. -/
def leWord (b : List UInt8) (j : Nat) : BitVec 64 :=
  (BitVec.ofBoolListLE (List.ofFn fun k : Fin 64 =>
    (b.getD (8*j+k.val/8) 0).toBitVec.getLsbD (k.val%8))).cast (by simp)

theorem leWord_bit (b : List UInt8) (j : Nat) (p : Cell 8) :
    (leWord b j).getLsbD (cellIndex p).val =
    (b.getD (8*j+p.2.val) 0).toBitVec.getLsbD p.1.val := by
  unfold leWord
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,← List.getElem_eq_getD false,List.getElem_ofFn]
  · have h1 : (cellIndex p).val/8 = p.2.val := by simp [cellIndex] <;> omega
    have h2 : (cellIndex p).val%8 = p.1.val := by simp [cellIndex] <;> omega
    simp only [h1,h2]
  · simp

def wXorBlock (s : W) (b : List UInt8) : W :=
  fun j => if j.val < 8 then s j ^^^ leWord b j.val else s j

theorem unpack_xorBlock (s : W) (b : List UInt8) :
    unpack (wXorBlock s b) = PH256.xorBlock (unpack s) b := by
  funext j p
  unfold unpack wXorBlock PH256.xorBlock
  by_cases h : j.val < 8
  · rw [ite_eq_left h,ite_eq_left h,BitVec.getLsbD_xor,leWord_bit]
  · rw [ite_eq_right h,ite_eq_right h]

def wAbsorb : Nat → Table → List UInt8 → Table
  | 0,a,_ => a
  | _+1,a,[] => a
  | fuel+1,a,b::bs =>
    wAbsorb fuel (wPrefix 44 (wPack (wXorBlock (wUnpack a) ((b::bs).take PH256.rate))))
      ((b::bs).drop PH256.rate)

theorem unpack_absorb (fuel : Nat) (a : Table) (bs : List UInt8) :
    unpack (wUnpack (wAbsorb fuel a bs)) =
    Sponge.absorb PH256.permutation PH256.xorBlock PH256.rate fuel (unpack (wUnpack a)) bs := by
  induction fuel generalizing a bs with
  | zero => rfl
  | succ f ih =>
    cases bs with
    | nil => rfl
    | cons b bs => simp only [wAbsorb,Sponge.absorb,ih,unpack_permutation,unpack_xorBlock]

def wAbsorbed (m : List UInt8) : Table :=
  let padded := Sponge.pad PH256.rate PH256.domain m
  wAbsorb padded.length (wPack (fun _ => 0)) padded

theorem unpack_absorbed (m : List UInt8) :
    unpack (wUnpack (wAbsorbed m)) = PH256.absorbed m := by
  unfold wAbsorbed PH256.absorbed PheroHash.General.Sponge.absorbed
  rw [unpack_absorb,wUnpack_pack]
  have he : unpack (fun _ => 0) = PH256.initial := by
    funext i p
    simp [unpack, PH256.initial]
  rw [he]

/-- The scalar squeeze expression shifts the selected word and truncates
to an eight-bit unsigned byte. -/
def wReadByte (s : W) (j : Nat) : UInt8 :=
  UInt8.ofBitVec ((wRow s (j/8) >>> (8*(j%8))).setWidth 8)

theorem readByte_eq (s : W) (j : Nat) :
    wReadByte s j = PH256.readByte (unpack s) j := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [PH256Goals.readByte_bit (unpack s) j ⟨i,hi⟩]
  simp [wReadByte,wRow,unpack,cellIndex,hi,Nat.add_comm]

def wSqueeze : Nat → Nat → Table → List UInt8
  | 0,_,_ => []
  | fuel+1,n,a =>
    if n = 0 then [] else
      let out := (List.range (min PH256.rate n)).map (wReadByte (wUnpack a))
      if n ≤ PH256.rate then out else out ++ wSqueeze fuel (n-PH256.rate) (wPrefix 44 a)

theorem squeeze_eq (f n : Nat) (a : Table) :
    wSqueeze f n a = (PH256Goals.squeeze f (unpack (wUnpack a))).take n := by
  induction f generalizing n a with
  | zero => simp [wSqueeze,PH256Goals.squeeze]
  | succ f ih =>
    rw [wSqueeze,PH256Goals.squeeze]
    by_cases hn : n = 0
    · simp [hn]
    rw [ite_eq_right hn]
    have hr : (List.range (min PH256.rate n)).map (wReadByte (wUnpack a)) =
        (PH256Goals.rateBytes (unpack (wUnpack a))).take n := by
      have he : wReadByte (wUnpack a) = PH256.readByte (unpack (wUnpack a)) :=
        funext (readByte_eq (wUnpack a))
      rw [he,PH256Goals.rateBytes,← List.map_take,List.take_range,Nat.min_comm]
    rw [hr]
    by_cases h : n ≤ PH256.rate
    · rw [ite_eq_left h,List.take_append_of_le_length]
      simpa only [PH256Goals.rateBytes_length] using h
    · rw [ite_eq_right h,List.take_append,PH256Goals.rateBytes_length,ih,unpack_prefix]
      rfl

def wXof (m : List UInt8) (n : Nat) : List UInt8 :=
  wSqueeze ((n+PH256.rate-1)/PH256.rate) n (wAbsorbed m)

/-- For every message and output length, the word-oriented model
implements exactly the XOF whose security goals are formalized. -/
theorem xof_refinement (m : List UInt8) (n : Nat) : wXof m n = PH256.xof m n := by
  rw [wXof,squeeze_eq,unpack_absorbed,PH256Goals.xof_eq]

end PheroHash.Security.PH256WordModel

