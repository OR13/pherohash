import PheroHash.Security.PH256Batched
import PheroHash.Security.PH256Completions

/-! Exact arbitrary-pair separation on a union of finite input
slices. A 64-bit capacity-row fingerprint is used only as a
sufficient injectivity test: distinct fingerprints imply distinct
capacities. Fingerprint equality alone is not a capacity collision.
The zero input is included once, so cross-slice pairs are checked. -/
namespace PheroHash.Security.PH256CapacityFingerprint
open PheroHash.General
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256Batched
open PheroHash.Security.PH256CapacityEncoder
open PheroHash.Security.PH256MixedTranscript

def fingerprint (r : Fin 8) (s : S) : Nat :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 64 =>
    PH256.capacity s r (indexCell i))).toNat

theorem cap_fingerprint (r : Fin 8) (s t : S) (h : PH256.capacity s = PH256.capacity t) :
    fingerprint r s = fingerprint r t := by
  exact congrArg (fun cap : Fin 8 → Row 8 => (BitVec.ofBoolListLE (List.ofFn fun i : Fin 64 => cap r (indexCell i))).toNat) h

@[noinline] def batchFingers (lo k n : Nat) (r : Fin 8) : List Nat :=
  let out := bPrefix n (bInput lo k)
  List.ofFn fun i : Fin (2^k) => fingerprint r (lane (bUnpack out) i)

theorem batchFingers_eq (lo k n : Nat) (r : Fin 8) :
    batchFingers lo k n r = List.ofFn (fun i : Fin (2^k) => fingerprint r (runPrefix 0 n (laneInput lo k i))) := by
  unfold batchFingers
  dsimp only
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_ofFn,List.getElem_ofFn,lane_prefix,lane_input]

/-- Check adjacent entries of a sorted sequence. -/
def adjacentDistinct : List Nat → Bool
  | [] => true
  | [_] => true
  | a::b::xs => (a != b) && adjacentDistinct (b::xs)

theorem adjacent_nodup (xs : List Nat) (h : xs.Pairwise (· ≤ ·))
    (hd : adjacentDistinct xs = true) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b bs =>
      rw [adjacentDistinct,Bool.and_eq_true] at hd
      obtain ⟨ha,hx⟩ := List.pairwise_cons.mp h
      obtain ⟨hb,_⟩ := List.pairwise_cons.mp hx
      have hab : a < b := by
        have hle := ha b (by simp)
        have hne : a ≠ b := by simpa using hd.1
        omega
      apply List.nodup_cons.mpr
      refine ⟨?_,ih hx hd.2⟩
      intro hm
      rcases List.mem_cons.mp hm with he | he
      · omega
      · have hh := hb a he
        omega

def strictCheck (xs : List Nat) : Bool :=
  adjacentDistinct (xs.mergeSort (fun a b => a ≤ b))

theorem strictCheck_nodup (xs : List Nat) (h : strictCheck xs = true) : xs.Nodup := by
  let cmp : Nat → Nat → Bool := fun a b => a ≤ b
  have ht : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    intro a b c ha hb; simp [cmp] at *; omega
  have htot : ∀ a b, (cmp a b || cmp b a) = true := by
    intro a b; simp [cmp]; omega
  have hs : (xs.mergeSort cmp).Pairwise (· ≤ ·) := by
    have h' := List.pairwise_mergeSort ht htot xs
    exact h'.imp (fun h => by simpa [cmp] using h)
  have hn := adjacent_nodup _ hs h
  exact (List.mergeSort_perm xs cmp).nodup_iff.mp hn

def sliceInputs (lo k : Nat) : List S :=
  List.ofFn (fun i : Fin (2^k) => laneInput lo k i)

def unionInputs (los : List Nat) (k : Nat) : List S :=
  PH256.initial :: los.flatMap (fun lo => (sliceInputs lo k).tail)

/-- Materialize each slice once and drop its duplicate zero lane.
Use the actual projected capacity row, not a hash of the row. -/
@[noinline] def zeroFinger (n : Nat) (r : Fin 8) : Nat :=
  let a := PH256CachedPrefix.cachedPrefix n (PH256.packTable PH256.initial)
  fingerprint r (PH256.unpackTable a)

theorem zeroFinger_eq (n : Nat) (r : Fin 8) : zeroFinger n r = fingerprint r (runPrefix 0 n PH256.initial) := by
  simp only [zeroFinger,PH256CachedPrefix.cachedPrefix_eq,PH256.unpack_pack]

def unionFingers (los : List Nat) (k n : Nat) (r : Fin 8) : List Nat :=
  zeroFinger n r :: los.flatMap (fun lo => (batchFingers lo k n r).tail)

theorem batchFingers_map (lo k n : Nat) (r : Fin 8) :
    batchFingers lo k n r = (sliceInputs lo k).map (fingerprint r ∘ runPrefix 0 n) := by
  rw [batchFingers_eq,sliceInputs,List.map_ofFn]
  rfl

theorem unionFingers_map (los : List Nat) (k n : Nat) (r : Fin 8) :
    unionFingers los k n r = (unionInputs los k).map (fingerprint r ∘ runPrefix 0 n) := by
  unfold unionFingers unionInputs
  simp only [List.map_cons,Function.comp_apply,zeroFinger_eq,List.map_flatMap,List.map_tail]
  have he : (fun lo => (batchFingers lo k n r).tail) =
      (fun lo => ((sliceInputs lo k).map (fingerprint r ∘ runPrefix 0 n)).tail) := by
    funext lo
    rw [batchFingers_map]
  rw [he]

theorem nonzero_lane_mem_tail (lo k : Nat) (i : Fin (2^k)) (hi : i.val ≠ 0) :
    laneInput lo k i ∈ (sliceInputs lo k).tail := by
  have hidx : i.val-1 < (sliceInputs lo k).tail.length := by
    rw [List.length_tail,sliceInputs,List.length_ofFn]
    omega
  apply List.mem_of_getElem (i := i.val-1) (h := hidx)
  rw [List.getElem_tail]
  change (List.ofFn (fun j : Fin (2^k) => laneInput lo k j))[i.val-1+1]'(by rw [List.length_ofFn]; omega) = _
  rw [List.getElem_ofFn]
  congr 1
  apply Fin.eq_of_val_eq
  simp
  omega

theorem unionInputs_covers (los : List Nat) (k lo : Nat) (hlo : lo ∈ los) (s : S)
    (hs : slice lo (lo+k) s) : s ∈ unionInputs los k := by
  by_cases h : s = PH256.initial
  · simp [unionInputs,h]
  · have hi : (encodeLane lo k s).val ≠ 0 := by
      intro hz
      apply h
      exact (encodeLane_covers lo k s hs).symm.trans (laneInput_zero lo k _ hz)
    have he := nonzero_lane_mem_tail lo k (encodeLane lo k s) hi
    rw [encodeLane_covers lo k s hs] at he
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨lo,hlo,he⟩)

def unionCheck (los : List Nat) (k n : Nat) (r : Fin 8) : Bool :=
  strictCheck (unionFingers los k n r)

/-- If this finite verifier returns true, *every pair* of distinct
states in the union has different capacities, not just pairs
involving the zero anchor. The fingerprint is a sufficient test. -/
theorem union_certificate (los : List Nat) (k n : Nat) (r : Fin 8)
    (hc : unionCheck los k n r = true)
    (x y : S) (hx : x ∈ unionInputs los k) (hy : y ∈ unionInputs los k)
    (he : PH256.capacity (runPrefix 0 n x) = PH256.capacity (runPrefix 0 n y)) : x = y := by
  have hn := strictCheck_nodup _ hc
  rw [unionFingers_map] at hn
  exact map_nodup_injective_on (fingerprint r ∘ runPrefix 0 n) _ hn hx hy (cap_fingerprint r _ _ he)

/-- Full-round transfer for arbitrary inputs in any two declared
slices, allowing different slices. -/
theorem actual_union_certificate (los : List Nat) (k : Nat) (r : Fin 8)
    (hc : unionCheck los k 44 r = true)
    (lo1 lo2 : Nat) (hlo1 : lo1 ∈ los) (hlo2 : lo2 ∈ los)
    (x y : S) (hx : slice lo1 (lo1+k) x) (hy : slice lo2 (lo2+k) y)
    (he : PH256.capacity (PH256.permutation x) = PH256.capacity (PH256.permutation y)) : x = y :=
  union_certificate los k 44 r hc x y (unionInputs_covers los k lo1 hlo1 x hx)
    (unionInputs_covers los k lo2 hlo2 y hy) (by simpa only [prefix_full] using he)

end PheroHash.Security.PH256CapacityFingerprint
