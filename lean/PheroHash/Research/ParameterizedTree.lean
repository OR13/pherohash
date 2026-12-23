import PheroHash.Research.HashTree
import PheroHash.Security.PH256SecurityScope

/-! Concrete canonical binary encoding for the separate parameterized
candidate. No parameters have been selected for production; in
particular, output width is not a hardness estimate. -/
namespace PheroHash.Research.ParameterizedTree
open ParameterizedSIS
open HashTree

abbrev Digest (n q : Nat) := Fin n → Fin q

def compressResidueRaw (A : Matrix n (k*1024) q) (hq : q > 0) (x : Bits (k*1024)) :
    Digest n q := fun i =>
  ⟨(phCompression A x i).toNat, by
    have he : 0 ≤ phCompression A x i ∧ phCompression A x i < (q : Int) := by
      unfold phCompression compress
      exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
    omega⟩

@[noinline] def compressResidueTable (A : Matrix n (k*1024) q) (hq : q > 0)
    (x : Bits (k*1024)) : Array (Fin q) :=
  let raw := phCompression A x
  let row : Fin n → Fin q := fun i =>
    ⟨(raw i).toNat, by
      have he : 0 ≤ raw i ∧ raw i < (q : Int) := by
        unfold raw phCompression compress
        exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
      omega⟩
  Array.ofFn row

def tableDigest (hq : q > 0) (a : Array (Fin q)) : Digest n q :=
  fun i => a[i.val]?.getD ⟨0,hq⟩

def compressResidue (A : Matrix n (k*1024) q) (hq : q > 0)
    (x : Bits (k*1024)) : Digest n q :=
  tableDigest hq (compressResidueTable A hq x)

theorem compressResidue_eq (A : Matrix n (k*1024) q) (hq : q > 0) (x : Bits (k*1024)) :
    compressResidue A hq x = compressResidueRaw A hq x := by
  funext i
  unfold compressResidue compressResidueTable tableDigest compressResidueRaw
  simp [getElem?_pos]

theorem residue_collision (A : Matrix n (k*1024) q) (hq : q > 0) (x y : Bits (k*1024))
    (hne : x ≠ y) (h : compressResidue A hq x = compressResidue A hq y) :
    validRelation A (difference (preprocess x) (preprocess y)) := by
  apply ph_collision_relation A x y hne
  funext i
  rw [compressResidue_eq,compressResidue_eq] at h
  have he := congrArg Fin.val (congrFun h i)
  change (phCompression A x i).toNat = (phCompression A y i).toNat at he
  have hx : 0 ≤ phCompression A x i := Int.emod_nonneg _ (by omega)
  have hy : 0 ≤ phCompression A y i := Int.emod_nonneg _ (by omega)
  omega

def toBits (xs : List Bool) (h : xs.length = m) : Bits m :=
  fun i => xs[i.val]'(by omega)

theorem ofFn_toBits (xs : List Bool) (h : xs.length = m) : List.ofFn (toBits xs h) = xs := by
  apply List.ext_getElem
  · simpa using h.symm
  · intro i hi hi'
    simp [toBits]

theorem toBits_inj (xs ys : List Bool) (hx : xs.length = m) (hy : ys.length = m)
    (h : toBits xs hx = toBits ys hy) : xs = ys := by
  have he := congrArg List.ofFn h
  simpa only [ofFn_toBits] using he

def wordBits (w : Nat) (v : Fin q) : List Bool :=
  List.ofFn (fun i : Fin w => (BitVec.ofNat w v.val).getLsbD i.val)

theorem wordBits_length (w : Nat) (v : Fin q) : (wordBits w v).length = w := by simp [wordBits]

theorem wordBits_inj (w : Nat) (hq : q ≤ 2^w) (a b : Fin q)
    (h : wordBits w a = wordBits w b) : a = b := by
  have he := PheroHash.Security.PH256SecurityScope.ofFn_inj _ _ h
  have hv : BitVec.ofNat w a.val = BitVec.ofNat w b.val := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact congrFun he ⟨i,hi⟩
  apply Fin.ext
  have hn := congrArg BitVec.toNat hv
  simpa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt hq),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt hq)] using hn

def digestBits (w : Nat) (d : Digest n q) : List Bool :=
  (List.ofFn d).flatMap (wordBits w)

theorem digestBits_length (w : Nat) (d : Digest n q) : (digestBits w d).length = n*w := by
  unfold digestBits
  rw [PheroHash.Security.PH256React.flatMap_length _ _ w (wordBits_length w),List.length_ofFn]

/-- Equal fixed-width rows can be recovered uniquely from their
concatenation; the proof relies on lengths, not delimiters. -/
theorem flatMap_fixed_inj {α β : Type} (f : α → List β) (w : Nat)
    (hlen : ∀ a, (f a).length = w) (hinj : ∀ a b, f a = f b → a = b)
    (xs ys : List α) (hsize : xs.length = ys.length)
    (h : xs.flatMap f = ys.flatMap f) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a as ih =>
    cases ys with
    | nil => simp at hsize
    | cons b bs =>
      rw [List.flatMap_cons,List.flatMap_cons] at h
      have he := congrArg (List.take w) h
      rw [List.take_append_of_le_length (by simp [hlen]),List.take_append_of_le_length (by simp [hlen]),
        List.take_of_length_le (by simp [hlen]),List.take_of_length_le (by simp [hlen])] at he
      have e := hinj a b he
      subst b
      have ht := List.append_cancel_left h
      have hl : as.length = bs.length := by simpa using hsize
      rw [ih bs hl ht]

theorem digestBits_inj (w : Nat) (hq : q ≤ 2^w) (a b : Digest n q)
    (h : digestBits w a = digestBits w b) : a = b := by
  apply PheroHash.Security.PH256SecurityScope.ofFn_inj
  exact flatMap_fixed_inj (wordBits w) w (wordBits_length w)
    (wordBits_inj w hq) _ _ (by simp) h

/-- Empty leaf (00), data leaf (01), branch (1). Leaf payload is exactly
m-2 bits. The branch contains both fixed-width digest encodings and
zero padding. Therefore every encoding is injective within its tag. -/
def leafList (m : Nat) (x : Option (Bits (m-2))) : List Bool :=
  match x with
  | none => false :: false :: List.replicate (m-2) false
  | some v => false :: true :: List.ofFn v

def branchList (m w : Nat) (l r : Digest n q) : List Bool :=
  true :: (digestBits w l ++ digestBits w r ++ List.replicate (m-(1+2*(n*w))) false)

theorem leaf_length (m : Nat) (hm : m ≥ 2) (x : Option (Bits (m-2))) :
    (leafList m x).length = m := by
  cases x <;> simp [leafList] <;> omega

theorem branch_length (m w : Nat) (hm : 1+2*(n*w) ≤ m) (l r : Digest n q) :
    (branchList m w l r).length = m := by
  simp [branchList,digestBits_length]
  omega

theorem leaf_inj (m : Nat) (a b : Option (Bits (m-2))) (h : leafList m a = leafList m b) : a = b := by
  cases a <;> cases b <;> simp [leafList] at h ⊢
  exact PheroHash.Security.PH256SecurityScope.ofFn_inj _ _ h

theorem branch_inj (m w : Nat) (hq : q ≤ 2^w) (a b c d : Digest n q)
    (h : branchList m w a b = branchList m w c d) : a = c ∧ b = d := by
  have he : digestBits w a ++ digestBits w b = digestBits w c ++ digestBits w d := by
    apply List.append_cancel_right
    simpa only [branchList,List.cons.injEq,true_and] using h
  have hl : digestBits w a = digestBits w c := by
    have ht := congrArg (List.take (n*w)) he
    rw [List.take_append_of_le_length (by simp [digestBits_length]),
      List.take_append_of_le_length (by simp [digestBits_length]),
      List.take_of_length_le (by simp [digestBits_length]),
      List.take_of_length_le (by simp [digestBits_length])] at ht
    exact ht
  refine ⟨digestBits_inj w hq _ _ hl,?_⟩
  rw [hl] at he
  exact digestBits_inj w hq _ _ (List.append_cancel_left he)

theorem tag_disjoint (m w : Nat) (x : Option (Bits (m-2))) (l r : Digest n q) :
    leafList m x ≠ branchList m w l r := by
  cases x <;> simp [leafList,branchList]

def encoding (m n q w : Nat) (hm : m ≥ 2) (hb : 1+2*(n*w) ≤ m) (hq : q ≤ 2^w) :
    Encoding (Option (Bits (m-2))) (Digest n q) (Bits m) where
  leaf := fun x => toBits (leafList m x) (leaf_length m hm x)
  branch := fun l r => toBits (branchList m w l r) (branch_length m w hb l r)
  leaf_inj := fun a b h => leaf_inj m a b (toBits_inj _ _ _ _ h)
  branch_inj := fun a b c d h => branch_inj m w hq a b c d (toBits_inj _ _ _ _ h)
  disjoint := fun a l r h => tag_disjoint m w a l r (toBits_inj _ _ _ _ h)

def hashBlocks (A : Matrix n (k*1024) q) (hq0 : q > 0) (w : Nat)
    (hm : k*1024 ≥ 2) (hb : 1+2*(n*w) ≤ k*1024) (hq : q ≤ 2^w)
    (blocks : List (Bits (k*1024-2))) : Digest n q :=
  hashList (encoding (k*1024) n q w hm hb hq) (compressResidue A hq0) blocks

/-- Arbitrary-length lists of fixed-width blocks, including the empty
list, reduce exactly to a short integer relation. The list scaffold
is right-spine; canonical byte framing and balanced trees remain
separate implementation work. -/
theorem blocks_collision_relation (A : Matrix n (k*1024) q) (hq0 : q > 0) (w : Nat)
    (hm : k*1024 ≥ 2) (hb : 1+2*(n*w) ≤ k*1024) (hq : q ≤ 2^w)
    (a b : List (Bits (k*1024-2))) (hn : a ≠ b)
    (he : hashBlocks A hq0 w hm hb hq a = hashBlocks A hq0 w hm hb hq b) :
    ∃ z, validRelation A z := by
  obtain ⟨x,y,hxy,hc⟩ := list_collision (encoding (k*1024) n q w hm hb hq)
    (compressResidue A hq0) a b hn he
  exact ⟨_,residue_collision A hq0 x y hxy hc⟩

/-! Canonical byte framing for arbitrary-length inputs. Padding is
injective, all chunks have the same byte length, and each chunk is
embedded losslessly in a fixed-width data leaf. -/
open PheroHash.General

def leafRate (k : Nat) : Nat := (k*1024-2)/8

theorem leafRate_pos (k : Nat) (hk : k > 0) : 0 < leafRate k := by
  unfold leafRate
  omega

def payload (k : Nat) (b : List UInt8) : Bits (k*1024-2) := fun i =>
  if i.val < 8*leafRate k then
    (b.getD (i.val/8) 0).toBitVec.getLsbD (i.val%8)
  else false

theorem payload_inj (k : Nat) (a b : List UInt8)
    (ha : a.length = leafRate k) (hb : b.length = leafRate k)
    (h : payload k a = payload k b) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro j hj hj'
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let kbit : Fin (k*1024-2) := ⟨8*j+i,by
    have hrate : 8*leafRate k ≤ k*1024-2 := by unfold leafRate; omega
    omega⟩
  have he := congrFun h kbit
  have hbit : kbit.val < 8*leafRate k := by dsimp [kbit]; omega
  have hdiv : kbit.val/8 = j := by dsimp [kbit]; omega
  have hmod : kbit.val%8 = i := by dsimp [kbit]; omega
  simp only [payload,hbit,ite_true,hdiv,hmod,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hj',Option.getD_some] at he
  exact he

def paddedChunks (k : Nat) (m : List UInt8) : List (List UInt8) :=
  let p := PheroHash.General.Sponge.pad (leafRate k) 0x1F m
  PheroHash.General.Sponge.chunks (leafRate k) p.length p

theorem paddedChunks_length (k : Nat) (hk : k > 0) (m : List UInt8)
    (b : List UInt8) (hb : b ∈ paddedChunks k m) : b.length = leafRate k :=
  PheroHash.General.Sponge.chunks_length _ _ (PheroHash.General.Sponge.pad_length _ (leafRate_pos k hk) _ _) _ hb

theorem paddedChunks_inj (k : Nat) (hk : k > 0) (a b : List UInt8)
    (h : paddedChunks k a = paddedChunks k b) : a = b := by
  have he := congrArg List.flatten h
  unfold paddedChunks at he
  dsimp only at he
  rw [PheroHash.General.Sponge.chunks_flatten (leafRate_pos k hk) _ _ (Nat.le_refl _),
      PheroHash.General.Sponge.chunks_flatten (leafRate_pos k hk) _ _ (Nat.le_refl _)] at he
  exact PheroHash.General.Sponge.pad_injective (leafRate k) 0x1F (by decide) a b he

theorem map_inj_on {α β : Type} (f : α → β) (xs ys : List α)
    (hi : ∀ a ∈ xs, ∀ b ∈ ys, f a = f b → a = b)
    (h : xs.map f = ys.map f) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using h
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons,List.cons.injEq] at h
      have e := hi a (by simp) b (by simp) h.1
      subst b
      have ht := ih bs (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy])) h.2
      rw [ht]

def frame (k : Nat) (m : List UInt8) : List (Bits (k*1024-2)) :=
  (paddedChunks k m).map (payload k)

theorem frame_inj (k : Nat) (hk : k > 0) (a b : List UInt8)
    (h : frame k a = frame k b) : a = b := by
  apply paddedChunks_inj k hk a b
  exact map_inj_on _ _ _
    (fun x hx y hy => payload_inj k x y (paddedChunks_length k hk a x hx)
      (paddedChunks_length k hk b y hy)) h

def hashBytes (A : Matrix n (k*1024) q) (hq0 : q > 0) (w : Nat)
    (hk : k > 0) (hb : 1+2*(n*w) ≤ k*1024) (hq : q ≤ 2^w)
    (m : List UInt8) : Digest n q :=
  hashBlocks A hq0 w (by omega) hb hq (frame k m)

/-- Any hypothetical arbitrary-length byte-message collision in the
research candidate gives a short nonzero SIS relation for the same
public matrix, including messages of unequal length. No output
truncation is included in this theorem. -/
theorem bytes_collision_relation (A : Matrix n (k*1024) q) (hq0 : q > 0) (w : Nat)
    (hk : k > 0) (hb : 1+2*(n*w) ≤ k*1024) (hq : q ≤ 2^w)
    (a b : List UInt8) (hn : a ≠ b)
    (he : hashBytes A hq0 w hk hb hq a = hashBytes A hq0 w hk hb hq b) :
    ∃ z, validRelation A z :=
  blocks_collision_relation A hq0 w (by omega) hb hq _ _
    (fun h => hn (frame_inj k hk a b h)) he

/-- Decidable finite-bit-vector equality via canonical list encoding. -/
def bitsDecEq (m : Nat) (x y : Bits m) : Decidable (x = y) :=
  match decEq (List.ofFn x) (List.ofFn y) with
  | isTrue h => isTrue (PheroHash.Security.PH256SecurityScope.ofFn_inj x y h)
  | isFalse h => isFalse (fun e => h (congrArg List.ofFn e))

/-- Witness transformation only: the hypotheses in the associated
theorem require that an external finder has already supplied a
byte-message collision. This code does not search for collisions. -/
def liftBytePair (A : Matrix n (k*1024) q) (hq0 : q > 0) (w : Nat)
    (hk : k > 0) (hb : 1+2*(n*w) ≤ k*1024) (hq : q ≤ 2^w)
    (a b : List UInt8) : Option (ZVec (k*1024)) :=
  letI : DecidableEq (Bits (k*1024)) := bitsDecEq _
  let enc := encoding (k*1024) n q w (by omega) hb hq
  let pair := extract enc (compressResidue A hq0) (listTree (frame k a)) (listTree (frame k b))
  pair.map fun (x,y) => difference (preprocessCached x) (preprocessCached y)

theorem liftBytePair_complete (A : Matrix n (k*1024) q) (hq0 : q > 0) (w : Nat)
    (hk : k > 0) (hb : 1+2*(n*w) ≤ k*1024) (hq : q ≤ 2^w)
    (a b : List UInt8) (hn : a ≠ b)
    (he : hashBytes A hq0 w hk hb hq a = hashBytes A hq0 w hk hb hq b) :
    ∃ z, liftBytePair A hq0 w hk hb hq a b = some z ∧ validRelation A z := by
  letI : DecidableEq (Bits (k*1024)) := bitsDecEq _
  let enc := encoding (k*1024) n q w (by omega) hb hq
  have hne : listTree (frame k a) ≠ listTree (frame k b) :=
    fun e => hn (frame_inj k hk a b (listTree_inj _ _ e))
  obtain ⟨x,y,hxy,hne',hc⟩ := extract_complete enc (compressResidue A hq0) _ _ hne he
  refine ⟨difference (preprocessCached x) (preprocessCached y),?_,?_⟩
  · unfold liftBytePair
    dsimp only
    rw [show encoding (k*1024) n q w (by omega) hb hq = enc from rfl,hxy]
    rfl
  · rw [preprocessCached_eq,preprocessCached_eq]
    exact residue_collision A hq0 x y hne' hc

/-- Materialize the complete digest at every tree node instead of
recomputing a digest closure for each serialized bit. -/
@[noinline] def cachedRoot (A : Matrix n (k*1024) q) (hq0 : q > 0)
    (enc : Encoding (Option (Bits (k*1024-2))) (Digest n q) (Bits (k*1024))) :
    Tree (Option (Bits (k*1024-2))) → Array (Fin q)
  | .leaf x => compressResidueTable A hq0 (enc.leaf x)
  | .branch a b =>
    let l := cachedRoot A hq0 enc a
    let r := cachedRoot A hq0 enc b
    compressResidueTable A hq0 (enc.branch (tableDigest hq0 l) (tableDigest hq0 r))

theorem cachedRoot_eq (A : Matrix n (k*1024) q) (hq0 : q > 0)
    (enc : Encoding (Option (Bits (k*1024-2))) (Digest n q) (Bits (k*1024)))
    (t : Tree (Option (Bits (k*1024-2)))) :
    tableDigest hq0 (cachedRoot A hq0 enc t) = root enc (compressResidue A hq0) t := by
  induction t with
  | leaf a => rfl
  | branch a b ihl ihr =>
    unfold cachedRoot root
    dsimp only
    rw [ihl,ihr]
    rfl

def hashBytesCached (A : Matrix n (k*1024) q) (hq0 : q > 0) (w : Nat)
    (hk : k > 0) (hb : 1+2*(n*w) ≤ k*1024) (hq : q ≤ 2^w)
    (m : List UInt8) : Array (Fin q) :=
  cachedRoot A hq0 (encoding (k*1024) n q w (by omega) hb hq) (listTree (frame k m))

theorem hashBytesCached_eq (A : Matrix n (k*1024) q) (hq0 : q > 0) (w : Nat)
    (hk : k > 0) (hb : 1+2*(n*w) ≤ k*1024) (hq : q ≤ 2^w) (m : List UInt8) :
    tableDigest hq0 (hashBytesCached A hq0 w hk hb hq m) = hashBytes A hq0 w hk hb hq m :=
  cachedRoot_eq A hq0 _ _

end PheroHash.Research.ParameterizedTree



