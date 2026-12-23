import PheroHash.Security.PH256Completions
import PheroHash.Security.PH256WordModel

/-!
# Separate research candidate: parameterized collision-resistant compression

The construction uses an independently uniform public matrix over Z/qZ.
A collision of the binary-input Ajtai compression, optionally composed
with an injective input transform, entails a short nonzero integer
relation in the matrix kernel. This is a reduction to SIS, not a proof
of its hardness, a new PH-256 specification, or a concrete work estimate.
-/
namespace PheroHash.Research.ParameterizedSIS
open PheroHash.General
open PheroHash.Security.PH256React
open PheroHash.Security.LocalCounts

abbrev Matrix (n m q : Nat) := Fin n → Fin m → Fin q
abbrev Bits (m : Nat) := Fin m → Bool
abbrev ZVec (m : Nat) := Fin m → Int

def memberInt (b : Bool) : Int := if b then 1 else 0

def dot (A : Matrix n m q) (z : ZVec m) (i : Fin n) : Int :=
  ((List.finRange m).map (fun j => (A i j).val * z j)).sum

def compress (A : Matrix n m q) (x : Bits m) : Fin n → Int :=
  fun i => dot A (fun j => memberInt (x j)) i % (q : Int)

/-- An injective public transform may be included without altering the
collision reduction. No pseudorandomness of the transform is assumed. -/
def transformed (A : Matrix n m q) (P : Bits m → Bits m) (x : Bits m) : Fin n → Int :=
  compress A (P x)

def difference (x y : Bits m) : ZVec m :=
  fun j => memberInt (x j) - memberInt (y j)

def validRelation (A : Matrix n m q) (z : ZVec m) : Prop :=
  (∃ j, z j ≠ 0) ∧ (∀ j, -1 ≤ z j ∧ z j ≤ 1) ∧
    (∀ i, dot A z i % (q : Int) = 0)

/-- Squared Euclidean length; a ternary relation has length at most
sqrt(m). Keep the integer bound exact, without real-number rounding. -/
def squaredNorm (z : ZVec m) : Int :=
  ((List.finRange m).map (fun j => z j*z j)).sum

theorem sum_le_length (xs : List α) (f : α → Int) (h : ∀ a ∈ xs, f a ≤ 1) :
    (xs.map f).sum ≤ (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
    omega

theorem relation_norm (A : Matrix n m q) (z : ZVec m) (h : validRelation A z) :
    squaredNorm z ≤ (m : Int) := by
  unfold squaredNorm
  have he := sum_le_length (List.finRange m) (fun j => z j*z j) (by
    intro j _
    obtain ⟨hl,hr⟩ := h.2.1 j
    have hc : z j = -1 ∨ z j = 0 ∨ z j = 1 := by omega
    rcases hc with h'|h'|h' <;> simp [h'])
  simpa using he

theorem difference_small (x y : Bits m) (j : Fin m) :
    -1 ≤ difference x y j ∧ difference x y j ≤ 1 := by
  cases hx : x j <;> cases hy : y j <;> simp [difference,memberInt,hx,hy]

theorem difference_nonzero (x y : Bits m) (h : x ≠ y) : ∃ j, difference x y j ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  funext j
  have hz : difference x y j = 0 := by
    apply Classical.byContradiction
    intro he
    exact hn ⟨j,he⟩
  cases hx : x j <;> cases hy : y j <;> simp_all [difference,memberInt]

theorem sum_sub (xs : List α) (f g : α → Int) :
    (xs.map (fun j => f j-g j)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem dot_difference (A : Matrix n m q) (x y : Bits m) (i : Fin n) :
    dot A (difference x y) i = dot A (fun j => memberInt (x j)) i -
      dot A (fun j => memberInt (y j)) i := by
  unfold dot difference
  simp only [Int.mul_sub,sum_sub]

/-- Algebraic reduction for an arbitrary matrix, independent of
any computational hardness assertion or parameter choice. -/
theorem collision_relation (A : Matrix n m q) (x y : Bits m)
    (hn : x ≠ y) (he : compress A x = compress A y) :
    validRelation A (difference x y) := by
  refine ⟨difference_nonzero x y hn,difference_small x y,?_⟩
  intro i
  rw [dot_difference]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (congrFun he i)

theorem transformed_collision_relation (A : Matrix n m q) (P : Bits m → Bits m)
    (hi : ∀ a b, P a = P b → a = b) (x y : Bits m)
    (hn : x ≠ y) (he : transformed A P x = transformed A P y) :
    validRelation A (difference (P x) (P y)) :=
  collision_relation A (P x) (P y) (fun hp => hn (hi x y hp)) he

/-- Row-major physical bit index. Existing PH-256 state representation
and full permutation are unchanged. -/
def flatten (s : S) : Bits 1024 :=
  fun i => s (Fin.ofNat 16 (i.val/64)) (indexCell (Fin.ofNat 64 (i.val%64)))

def unflatten (x : Bits 1024) : S :=
  fun j p => x ⟨j.val*64+(cellIndex p).val,by omega⟩

theorem unflatten_flatten (s : S) : unflatten (flatten s) = s := by
  funext j p
  unfold unflatten flatten
  have hj : Fin.ofNat 16 ((j.val*64+(cellIndex p).val)/64) = j := by
    apply Fin.ext
    simp [Fin.val_ofNat]
    omega
  have hp : Fin.ofNat 64 ((j.val*64+(cellIndex p).val)%64) = cellIndex p := by
    apply Fin.ext
    simp [Fin.val_ofNat]
  rw [hj,hp,index_cell]

theorem flatten_unflatten (x : Bits 1024) : flatten (unflatten x) = x := by
  funext i
  unfold flatten unflatten
  congr
  have hi : i.val/64 < 16 := by omega
  simp [Fin.val_ofNat,cell_index,Nat.mod_eq_of_lt hi]
  omega

def preprocessBlock (x : Bits 1024) : Bits 1024 :=
  flatten (PH256.permutation (unflatten x))

theorem preprocessBlock_injective (x y : Bits 1024) (h : preprocessBlock x = preprocessBlock y) :
    x = y := by
  have hh := congrArg unflatten h
  simp only [preprocessBlock,unflatten_flatten] at hh
  have he := congrArg flatten (PH256.permutation_injective _ _ hh)
  simpa only [flatten_unflatten] using he

/-- Independently permute each full 1024-bit block. This is a
bijection/injection on the whole input vector, regardless of block
count; it is not the original PH-256 sponge. -/
def blockView (x : Bits (k*1024)) (b : Fin k) (i : Fin 1024) : Bool :=
  x ⟨b.val*1024+i.val,by
    have hb := b.isLt
    have hi := i.isLt
    omega⟩

def blockIndex (i : Fin (k*1024)) : Fin k :=
  ⟨i.val/1024,by have h := i.isLt; omega⟩
def blockOffset (i : Fin (k*1024)) : Fin 1024 :=
  ⟨i.val%1024,by omega⟩

def preprocess (x : Bits (k*1024)) : Bits (k*1024) :=
  fun i => preprocessBlock (blockView x (blockIndex i)) (blockOffset i)

theorem preprocess_view (x : Bits (k*1024)) (b : Fin k) :
    blockView (preprocess x) b = preprocessBlock (blockView x b) := by
  funext i
  unfold blockView preprocess
  have hb : blockIndex (⟨b.val*1024+i.val,by have := b.isLt; have := i.isLt; omega⟩ : Fin (k*1024)) = b := by
    apply Fin.ext
    dsimp [blockIndex]
    omega
  have hi : blockOffset (⟨b.val*1024+i.val,by have := b.isLt; have := i.isLt; omega⟩ : Fin (k*1024)) = i := by
    apply Fin.ext
    dsimp [blockOffset]
    omega
  rw [hb,hi]
  rfl

theorem preprocess_injective (x y : Bits (k*1024)) (h : preprocess x = preprocess y) :
    x = y := by
  funext i
  have he := congrArg (fun z => blockView z (blockIndex i)) h
  rw [preprocess_view,preprocess_view] at he
  have hb := congrFun (preprocessBlock_injective _ _ he) (blockOffset i)
  unfold blockView blockIndex blockOffset at hb
  have e : (⟨i.val/1024*1024+i.val%1024,by have := i.isLt; omega⟩ : Fin (k*1024)) = i := by
    apply Fin.ext
    change i.val/1024*1024+i.val%1024 = i.val
    omega
  simpa only [e] using hb

/-- Efficient word-oriented evaluator for the preprocessing transform.
Each block is materialized once and the cached bits are reused across
all rows of the matrix product. The existing PH-256 word refinement
supplies the universal equivalence theorem. -/
@[noinline] def blockWords (x : Bits 1024) : PheroHash.Security.PH256WordModel.Table :=
  let words := PheroHash.Security.PH256WordModel.wPack
    (PheroHash.Security.PH256WordModel.pack (unflatten x))
  PheroHash.Security.PH256WordModel.wPrefix 44 words

def preprocessBlockFast (x : Bits 1024) : Bits 1024 :=
  flatten (PheroHash.Security.PH256WordModel.unpack
    (PheroHash.Security.PH256WordModel.wUnpack (blockWords x)))

theorem preprocessBlockFast_eq (x : Bits 1024) :
    preprocessBlockFast x = preprocessBlock x := by
  unfold preprocessBlockFast preprocessBlock blockWords
  dsimp only
  rw [PheroHash.Security.PH256WordModel.unpack_permutation,
    PheroHash.Security.PH256WordModel.unpack_pack]

abbrev BlockTable := Array PheroHash.Security.PH256WordModel.Table

@[noinline] def preprocessTable (x : Bits (k*1024)) : BlockTable :=
  Array.ofFn (n := k) (fun b => blockWords (blockView x b))

def tableBit (table : BlockTable) (i : Fin (k*1024)) : Bool :=
  flatten (PheroHash.Security.PH256WordModel.unpack
    (PheroHash.Security.PH256WordModel.wUnpack table[(blockIndex i).val]!)) (blockOffset i)

@[noinline] def preprocessCached (x : Bits (k*1024)) : Bits (k*1024) :=
  let table := preprocessTable x
  fun i => tableBit table i

theorem preprocessCached_eq (x : Bits (k*1024)) : preprocessCached x = preprocess x := by
  funext i
  unfold preprocessCached preprocessTable tableBit preprocess
  simp only [getElem!_pos,Array.size_ofFn,Array.getElem_ofFn,(blockIndex i).isLt]
  change preprocessBlockFast (blockView x (blockIndex i)) (blockOffset i) = _
  rw [preprocessBlockFast_eq]

@[noinline] def phCompression (A : Matrix n (k*1024) q) (x : Bits (k*1024)) : Fin n → Int :=
  let table := preprocessTable x
  compress A (fun j => tableBit table j)

theorem phCompression_eq (A : Matrix n (k*1024) q) (x : Bits (k*1024)) :
    phCompression A x = transformed A preprocess x := by
  change compress A (preprocessCached x) = transformed A preprocess x
  simp only [transformed,preprocessCached_eq]

theorem ph_collision_relation (A : Matrix n (k*1024) q) (x y : Bits (k*1024))
    (hn : x ≠ y) (he : phCompression A x = phCompression A y) :
    validRelation A (difference (preprocess x) (preprocess y)) :=
  transformed_collision_relation A preprocess preprocess_injective x y hn
    (by simpa only [phCompression_eq] using he)

/-! Uniform independently sampled public matrix parameters.
The enumeration is mathematical only, not an executable key
generator or a proposal to store every matrix. -/
def rows (m q : Nat) : List (Fin m → Fin q) :=
  assignments (List.finRange q) m

def matrices (n m q : Nat) : List (Matrix n m q) :=
  assignments (rows m q) n

theorem matrices_nd (n m q : Nat) : (matrices n m q).Nodup :=
  assignments_nodup _ (assignments_nodup _ (List.nodup_finRange q) m) n

theorem matrices_complete (A : Matrix n m q) : A ∈ matrices n m q :=
  assignments_complete _ (fun r =>
    assignments_complete _ (fun x => List.mem_finRange x) m r) n A

theorem matrices_length (n m q : Nat) : (matrices n m q).length = q^(m*n) := by
  rw [matrices,assignments_length,rows,assignments_length,List.length_finRange,Nat.pow_mul]

/-- A deterministic collision finder is arbitrary here. Its randomness
can be supplied as an additional independent finite seed. The
relation finder reuses the exact same public matrix. -/
abbrev Finder (n m q : Nat) := Matrix n m q → Option (Bits m × Bits m)
abbrev RelationFinder (n m q : Nat) := Matrix n m q → Option (ZVec m)

def liftFinder (P : Bits m → Bits m) (find : Finder n m q) : RelationFinder n m q :=
  fun A => (find A).map (fun (x,y) => difference (P x) (P y))

noncomputable def collisionWin (P : Bits m → Bits m) (find : Finder n m q)
    (A : Matrix n m q) : Bool := by
  classical
  exact match find A with
    | none => false
    | some (x,y) => decide (x ≠ y ∧ transformed A P x = transformed A P y)

noncomputable def relationWin (find : RelationFinder n m q) (A : Matrix n m q) : Bool := by
  classical
  exact match find A with
    | none => false
    | some z => decide (validRelation A z)

theorem lift_success (P : Bits m → Bits m) (hi : ∀ a b, P a = P b → a = b)
    (find : Finder n m q) (A : Matrix n m q)
    (h : collisionWin P find A = true) : relationWin (liftFinder P find) A = true := by
  classical
  cases hf : find A with
  | none => simp [collisionWin,hf] at h
  | some pair =>
    rcases pair with ⟨x,y⟩
    simp only [collisionWin,hf,decide_eq_true_eq] at h
    simp only [relationWin,liftFinder,hf,Option.map_some,decide_eq_true_eq]
    exact transformed_collision_relation A P hi x y h.1 h.2

/-- Exact reduction of success probability over independently uniform
public matrices. Both sides have denominator q^(m*n); no security
loss in success probability. The computational overhead of the
difference and preprocessing, and SIS hardness, are separate. -/
theorem uniform_key_reduction (P : Bits m → Bits m) (hi : ∀ a b, P a = P b → a = b)
    (find : Finder n m q) :
    (matrices n m q).countP (collisionWin P find) ≤
      (matrices n m q).countP (relationWin (liftFinder P find)) :=
  PheroHash.Security.PH256Cut.countP_mono _ _ _ (fun A _ => lift_success P hi find A)

theorem ph_uniform_key_reduction (find : Finder n (k*1024) q) :
    (matrices n (k*1024) q).countP (collisionWin preprocess find) ≤
      (matrices n (k*1024) q).countP (relationWin (liftFinder preprocess find)) :=
  uniform_key_reduction preprocess preprocess_injective find

/-- Generic finite uniform seed extension: sample the same independent
randomness with either finder. This is a game reduction, not a
quantification over resources or proof of lattice hardness. -/
theorem seeded_key_reduction (P : Bits m → Bits m) (hi : ∀ a b, P a = P b → a = b)
    (seeds : List (Finder n m q)) :
    (seeds.map (fun f => (matrices n m q).countP (collisionWin P f))).sum ≤
      (seeds.map (fun f => (matrices n m q).countP (relationWin (liftFinder P f)))).sum :=
  PheroHash.Security.PH256Cut.sum_map_le _ _ _ (fun f _ => uniform_key_reduction P hi f)

end PheroHash.Research.ParameterizedSIS

