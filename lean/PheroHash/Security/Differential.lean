import PheroHash.Trail

/-!
# Exact differential counts for the fixed PH-32 permutation

A model weight is not a probability. The uniform probability of a
particular realized trail in an unkeyed 128-bit permutation is its count
divided by 2^128. Every realized trail has positive count, so it cannot
have probability below 2^-128. This file makes that distinction formal.

All enumerations below are mathematical finite lists, not intended to be
executed over the full state space.
-/

namespace PheroHash.Security.Differential
open PheroHash PheroHash.Trail

/-- Encode all eight 16-bit rows without loss. -/
def pack (s : State) : BitVec 128 :=
  (((((((row s 7 ++ row s 6) ++ row s 5) ++ row s 4) ++ row s 3) ++ row s 2) ++ row s 1) ++ row s 0)

def unpack (x : BitVec 128) : State :=
  Vector.ofFn fun i : Fin 8 => x.extractLsb' (16 * i.val) 16

theorem pack_unpack (x : BitVec 128) : pack (unpack x) = x := by
  simp [pack, unpack, row, Vector.getD]
  bv_decide

theorem row_unpack (x : BitVec 128) (i : Nat) (hi : i < 8) :
    row (unpack x) i = x.extractLsb' (16*i) 16 := by
  simp [row, unpack, Vector.getD, Nat.mod_eq_of_lt hi, hi]

theorem unpack_pack (s : State) : unpack (pack s) = s := by
  apply ext_rows
  intro i hi
  rw [row_unpack _ _ hi]
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
      i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold pack <;> bv_decide

/-- A complete enumeration without duplicates, as a symbolic list.
This is never evaluated at 128 bits. -/
noncomputable def stateEnumeration : List State :=
  (List.finRange (2^128)).map fun i => unpack (BitVec.ofNat 128 i.val)

theorem stateEnumeration_length : stateEnumeration.length = 2^128 := by
  simp [stateEnumeration]

theorem stateEnumeration_nodup : stateEnumeration.Nodup := by
  unfold stateEnumeration
  apply List.Pairwise.map _ _ (List.nodup_finRange _)
  intro i j h eq
  have e := congrArg (fun s => (pack s).toNat) eq
  simp only [pack_unpack, BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] at e
  exact h (Fin.ext e)

theorem stateEnumeration_complete (s : State) : s ∈ stateEnumeration := by
  apply List.mem_map.mpr
  refine ⟨⟨(pack s).toNat, (pack s).isLt⟩, List.mem_finRange _, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, unpack_pack]

/-- Encode each intermediate difference, not merely the endpoint. -/
def key (t : List Step) : List (BitVec 128 × BitVec 128 × BitVec 128) :=
  t.map fun s => (pack s.a, pack s.b, pack s.c)

def unkey (k : List (BitVec 128 × BitVec 128 × BitVec 128)) : List Step :=
  k.map fun (a,b,c) => ⟨unpack a, unpack b, unpack c⟩

theorem unkey_key (t : List Step) : unkey (key t) = t := by
  induction t with
  | nil => rfl
  | cons step tail ih =>
    cases step
    simp [unkey, key, unpack_pack] at ih ⊢
    exact ih

theorem key_injective : Function.Injective key := by
  intro a b h
  have e := congrArg unkey h
  simpa only [unkey_key] using e

noncomputable def inputs : List Nat := List.range (2^128)

def trialKey (r n : Nat) (d : State) (x : BitVec 128) :=
  key (realTrail r n (unpack x) d)

/-- Exact number of inputs following the same trail as a given witness. -/
noncomputable def trailCount (r n : Nat) (d : State) (witness : BitVec 128) : Nat :=
  inputs.countP fun x => trialKey r n d (BitVec.ofNat 128 x) == trialKey r n d witness

theorem realized_trail_positive (r n : Nat) (d : State) (witness : BitVec 128) :
    0 < trailCount r n d witness := by
  apply List.countP_pos_iff.mpr
  refine ⟨witness.toNat, List.mem_range.mpr witness.isLt, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp

/-- A realized trail cannot have probability <= 2^-w when w > 128.
Integer cross multiplication avoids any floating-point arithmetic. -/
theorem no_uniform_weight_bound (r n w : Nat) (d : State) (witness : BitVec 128)
    (hw : 128 < w) :
    ¬ (trailCount r n d witness * 2^w ≤ 2^128) := by
  intro h
  have pos := realized_trail_positive r n d witness
  have hle := Nat.le_mul_of_pos_left (2^w) pos
  have hlt := Nat.pow_lt_pow_right (a := 2) (by decide) hw
  omega

/-- Concrete PH-32 witness: the full-round model weight for the zero
base state and a difference in its low bit exceeds the state width. -/
theorem ph32_witness_weight_exact :
    total (realTrail 0 rounds (unpack 0) (unpack 1)) = 3356 := by native_decide

theorem ph32_witness_weight :
    128 < total (realTrail 0 rounds (unpack 0) (unpack 1)) := by
  rw [ph32_witness_weight_exact]
  decide

/-- The same issue already arises over the first three rounds. -/
theorem ph32_three_round_witness_weight :
    total (realTrail 0 3 (unpack 0) (unpack 1)) = 164 := by native_decide

theorem ph32_three_round_weight_is_not_probability :
    ¬ (trailCount 0 3 (unpack 1) 0 *
      2^(total (realTrail 0 3 (unpack 0) (unpack 1))) ≤ 2^128) := by
  apply no_uniform_weight_bound
  rw [ph32_three_round_witness_weight]
  decide

theorem ph32_weight_is_not_probability :
    ¬ (trailCount 0 rounds (unpack 1) 0 *
      2^(total (realTrail 0 rounds (unpack 0) (unpack 1))) ≤ 2^128) :=
  no_uniform_weight_bound 0 rounds _ (unpack 1) 0 ph32_witness_weight

/-! ## What a multiplication argument actually requires -/

/-- The *conditional* count inequalities are sufficient to multiply
upper bounds; unconditional per-step counts are not these hypotheses.
The counts represent the population surviving each successive event. -/
theorem conditional_compose (before middle after e f : Nat)
    (first : middle * 2^e ≤ before)
    (second : after * 2^f ≤ middle) :
    after * 2^(e+f) ≤ before := by
  calc
    after * 2^(e+f) = (after * 2^f) * 2^e := by rw [Nat.pow_add]; ac_rfl
    _ ≤ middle * 2^e := Nat.mul_le_mul_right _ second
    _ ≤ before := first

/-! ## Differential hulls are sums over realized trails -/

private theorem sum_map_add (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc, Nat.add_left_comm]

private theorem sum_eq_count [BEq β] [LawfulBEq β] (ks : List β) (k : β) :
    (ks.map (fun x => if k == x then 1 else 0)).sum = ks.count k := by
  induction ks with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
    rw [show (k == x) = (x == k) from BEq.comm]
    omega

/-- A complete, duplicate-free list of labels partitions any finite
sample exactly. Distinct labels may each contribute positive mass. -/
theorem partition_count [BEq β] [LawfulBEq β] (label : α → β)
    (xs : List α) (ks : List β) (nd : ks.Nodup)
    (covered : ∀ x ∈ xs, label x ∈ ks) :
    (ks.map (fun k => xs.countP (fun x => label x == k))).sum = xs.length := by
  induction xs with
  | nil =>
      have z : ∀ l : List β, (l.map (fun _ => (0 : Nat))).sum = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons k l ih => simp [ih]
      simpa using z ks
  | cons x xs ih =>
      have seen : label x ∈ ks := covered x (by simp)
      have rem : ∀ y ∈ xs, label y ∈ ks := fun y hy => covered y (by simp [hy])
      simp only [List.countP_cons, List.length_cons]
      rw [sum_map_add, ih rem, sum_eq_count, nd.count]
      simp [seen]

def run : Nat → Nat → State → State
  | _, 0, s => s
  | r, n+1, s => run (r+1) n (round r s)

def endpoint : Nat → State → List Step → State
  | _, a, [] => a
  | r, _, t :: ts => endpoint (r+1) (lin r t.c) ts

theorem endpoint_realTrail (r n : Nat) (s a : State) :
    run r n (xorState s a) =
      xorState (run r n s) (endpoint r a (realTrail r n s a)) := by
  induction n generalizing r s a with
  | zero => rfl
  | succ n ih =>
    simp only [run, realTrail, endpoint]
    rw [(real_step r s a).2]
    exact ih (r+1) (round r s) (lin r (realStep s a).c)

theorem xor_comm (x y : State) : xorState x y = xorState y x := by
  apply ext_rows
  intro i _
  simp only [row_xorState, BitVec.xor_comm]

theorem real_difference_endpoint (r n : Nat) (s a : State) :
    xorState (run r n s) (run r n (xorState s a)) =
      endpoint r a (realTrail r n s a) := by
  rw [endpoint_realTrail, xor_comm (run r n s) (endpoint r a (realTrail r n s a)),
    xorState_cancel]

theorem key_determines_endpoint (r n : Nat) (a : State) (x y : BitVec 128)
    (h : trialKey r n a x = trialKey r n a y) :
    xorState (run r n (unpack x)) (run r n (xorState (unpack x) a)) =
    xorState (run r n (unpack y)) (run r n (xorState (unpack y) a)) := by
  rw [real_difference_endpoint, real_difference_endpoint]
  have h' := key_injective h
  rw [h']

/-- A fixed endpoint differential selects all base states with that
output difference, not just a single trail. -/
noncomputable def differentialInputs (r n : Nat) (a b : State) : List Nat :=
  inputs.filter fun i =>
    let x := unpack (BitVec.ofNat 128 i)
    xorState (run r n x) (run r n (xorState x a)) == b

/-- Exact partition identity for an actual PH-32 differential. The
hypothesis is that ks lists each realized trail key exactly once.
This does not supply a feasible enumeration or upper bound on the
number of keys, and it does not assume trail independence. -/
theorem differential_is_sum_of_trails (r n : Nat) (a b : State)
    (ks : List (List (BitVec 128 × BitVec 128 × BitVec 128)))
    (nd : ks.Nodup)
    (cover : ∀ i ∈ differentialInputs r n a b,
      trialKey r n a (BitVec.ofNat 128 i) ∈ ks) :
    (ks.map (fun k => (differentialInputs r n a b).countP
      (fun i => trialKey r n a (BitVec.ofNat 128 i) == k))).sum =
      (differentialInputs r n a b).length :=
  partition_count (fun i => trialKey r n a (BitVec.ofNat 128 i))
    (differentialInputs r n a b) ks nd cover

/-- If each listed key really reaches the chosen endpoint, counting its
fiber in the whole uniform state space gives the same count as counting
only those states selected by the endpoint. Hence the differential
probability is the sum of the actual trail probabilities (all divide
by the same 2^128), not the maximum model weight or probability. -/
theorem differential_is_sum_of_full_fibers (r n : Nat) (a b : State)
    (ks : List (List (BitVec 128 × BitVec 128 × BitVec 128)))
    (nd : ks.Nodup)
    (cover : ∀ i ∈ differentialInputs r n a b,
      trialKey r n a (BitVec.ofNat 128 i) ∈ ks)
    (realized : ∀ k ∈ ks, ∃ j ∈ differentialInputs r n a b,
      trialKey r n a (BitVec.ofNat 128 j) = k) :
    (ks.map (fun k => inputs.countP
      (fun i => trialKey r n a (BitVec.ofNat 128 i) == k))).sum =
      (differentialInputs r n a b).length := by
  rw [← differential_is_sum_of_trails r n a b ks nd cover]
  apply congrArg (List.sum : List Nat → Nat)
  apply List.map_congr_left
  intro k hk
  obtain ⟨j, hj, hjk⟩ := realized k hk
  unfold differentialInputs at hj ⊢
  rw [List.countP_filter]
  apply List.countP_congr
  intro i hi
  constructor
  · intro eq
    have e := key_determines_endpoint r n a (BitVec.ofNat 128 i) (BitVec.ofNat 128 j)
      ((beq_iff_eq.mp eq).trans hjk.symm)
    have endj := (List.mem_filter.mp hj).2
    simp only [Bool.and_eq_true]
    refine ⟨eq, ?_⟩
    exact beq_iff_eq.mpr (e.trans (beq_iff_eq.mp endj))
  · intro h
    simp only [Bool.and_eq_true] at h
    exact h.1

end PheroHash.Security.Differential
