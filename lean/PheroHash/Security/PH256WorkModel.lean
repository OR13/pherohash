import PheroHash.Security.PH256SecurityScope
import PheroHash.Security.PH256CapacityPacking

/-!
# Resource model and honest fixed-instance limits

The word "work" cannot mean only calls to an oracle for a public
function. This module separates a model's charged description,
preparation, execution and output costs. It proves an obstruction
to universal security statements for a single fixed compressing
hash and an unconditional, restricted uniform-target bound for
precommitted candidate ranges. No colliding messages are computed.
-/
namespace PheroHash.Security.PH256WorkModel
set_option exponentiation.threshold 1024
open PheroHash.General.PH256
open PheroHash.Security.PH256Goals
open PheroHash.Security.PH256SecurityScope

structure Usage where
  description : Nat
  preparation : Nat
  execution : Nat
  output : Nat

def Usage.total (u : Usage) : Nat :=
  u.description + u.preparation + u.execution + u.output

/-- A program is selected once; the evaluator receives a public input.
Its external computational semantics is left explicit rather than
silently equating query count and total cost. -/
structure WorkModel (Program Input Output : Type) where
  eval : Program → Input → Option (Output × Usage)

/-- The accounting interface can represent a genuinely charged
preparation stage. This proves the composition law, not that an
arbitrary evaluator obeys a bit-machine cost semantics. -/
def Usage.combine (a b : Usage) : Usage :=
  ⟨a.description+b.description, a.preparation+b.preparation,
    a.execution+b.execution, a.output+b.output⟩

theorem Usage.combine_total (a b : Usage) :
    (a.combine b).total = a.total + b.total := by
  simp only [Usage.combine, Usage.total]
  omega

abbrev MessagePair := List UInt8 × List UInt8

def literalBits (pair : MessagePair) : Nat :=
  8 * (pair.1.length + pair.2.length)

/-- Any model that permits constant-output programs with a charged
cost bounded by K plus twice the literal bit length is rich enough
for the fixed-instance obstruction. K is a model-specific overhead;
the theorem is not an executable construction or discovered collision. -/
def permitsLiterals {Program : Type} (M : WorkModel Program Unit MessagePair) (K : Nat) : Prop :=
  ∀ pair : MessagePair, ∃ p u, M.eval p () = some (pair,u) ∧
    u.total ≤ K + 2*literalBits pair

def collisionWin {Program : Type} (M : WorkModel Program Unit MessagePair)
    (budget : Nat) (p : Program) : Prop :=
  ∃ pair u, M.eval p () = some (pair,u) ∧ u.total ≤ budget ∧
    Collision 64 pair.1 pair.2

/-- Charging code size and copying/output does not fix an unrestricted
universal statement for a single public hash: the description can
already contain a collision. No claim about the effort of discovering
that description follows. A random public family, or a specifically
restricted computational class, is needed to give this quantification
a meaningful security interpretation. -/
theorem fixed_instance_obstruction {Program : Type}
    (M : WorkModel Program Unit MessagePair) (K budget : Nat)
    (hlit : permitsLiterals M K) (hbudget : K + 2080 ≤ budget) :
    ∃ p, collisionWin M budget p := by
  obtain ⟨pair,ha,hb,hc⟩ := fixed_digest_advice_obstruction
  obtain ⟨p,u,he,hu⟩ := hlit pair
  refine ⟨p,pair,u,he,?_,hc⟩
  have hl : literalBits pair = 1040 := by simp [literalBits,ha,hb]
  rw [hl] at hu
  omega

/-- In particular, a universal "never wins below 2^256" claim cannot
hold even when this abstract cost model charges the full literal
description and output, for any stated overhead satisfying the bound. -/
theorem fixed_256_universal_false {Program : Type}
    (M : WorkModel Program Unit MessagePair) (K : Nat)
    (hlit : permitsLiterals M K) (hK : K+2080 ≤ 2^256-1) :
    ¬ (∀ p, ¬ collisionWin M (2^256-1) p) := by
  obtain ⟨p,h⟩ := fixed_instance_obstruction M K (2^256-1) hlit hK
  exact fun h' => h' p h

/-! A different, defensible fixed-instance game samples a uniform
target independently of a precommitted set of candidate messages.
The adversary may make an arbitrary target-dependent choice *within*
that set. A bound on its size is not implied by a runtime budget. -/

noncomputable def targetWins (F : List UInt8 → List UInt8)
    (choose : List UInt8 → List UInt8) (n : Nat) : List (List UInt8) := by
  classical
  exact (messages n).filter (fun t => decide (F (choose t) = t))

theorem targetWins_nodup (F choose : List UInt8 → List UInt8) (n : Nat) :
    (targetWins F choose n).Nodup := by
  unfold targetWins
  exact List.Pairwise.filter _ (messages_nodup _)

/-- Even an arbitrarily target-dependent choice restricted to a fixed
candidate set can win on at most as many uniformly sampled targets as
there are candidate messages in that set. This is a counting result
for any deterministic function, not a work bound on general programs. -/
theorem precommitted_range_bound (F choose : List UInt8 → List UInt8) (n : Nat)
    (candidates : List (List UInt8))
    (hchoose : ∀ t ∈ messages n, choose t ∈ candidates) :
    (targetWins F choose n).length ≤ candidates.length := by
  classical
  have hs : targetWins F choose n ⊆ candidates.map F := by
    intro t ht
    have hp := List.mem_filter.mp ht
    have he : F (choose t) = t := of_decide_eq_true hp.2
    exact List.mem_map.mpr ⟨choose t,hchoose t hp.1,he⟩
  have h := (targetWins_nodup F choose n).length_le_of_subset hs
  simpa using h

/-- PH-256's 64-byte output has 2^512 possible uniformly sampled
targets. For a precommitted candidate range of size <=2^256 the
unconditional uniform-target success bound is <=2^-256.
The theorem excludes general target-dependent candidate generation. -/
theorem actual_uniform_target_256 (choose : List UInt8 → List UInt8)
    (candidates : List (List UInt8)) (hsize : candidates.length ≤ 2^256)
    (hchoose : ∀ t ∈ messages 64, choose t ∈ candidates) :
    2^256 * (targetWins (fun m => PheroHash.General.PH256.xof m 64) choose 64).length ≤
      (messages 64).length := by
  have hp := Nat.le_trans (precommitted_range_bound (fun m => PheroHash.General.PH256.xof m 64) choose 64 candidates hchoose) hsize
  have h := Nat.mul_le_mul_left (2^256) hp
  rw [messages_length]
  exact Nat.le_trans h (by decide)

/-- Uniform public-instance game: one program must be fixed outside
the sampling of the public parameter. The model can then charge
the program's preparation and execution on that parameter.
No such randomized family is introduced into PH-256 by this definition. -/
def familyWin {Program Key : Type} (M : WorkModel Program Key MessagePair)
    (digest : Key → List UInt8 → List UInt8) (budget : Nat) (p : Program) (k : Key) : Prop :=
  ∃ pair u, M.eval p k = some (pair,u) ∧ u.total ≤ budget ∧
    pair.1 ≠ pair.2 ∧ digest k pair.1 = digest k pair.2

/-- The probability obligation for a public family, with a uniform
list of parameters and one fixed program. The integer cross product
means a bound 1/denominator on success; it is a definition, not
a theorem about any concrete family. -/
def familySecure {Program Key : Type} (M : WorkModel Program Key MessagePair)
    (digest : Key → List UInt8 → List UInt8) (keys : List Key)
    (budget denominator : Nat) : Prop :=
  keys ≠ [] ∧ denominator > 0 ∧
    ∀ p, denominator * keys.countP (fun k => @decide _ (Classical.propDecidable
      (familyWin M digest budget p k))) ≤ keys.length

/-- A singleton family collapses back to the fixed public instance.
Sampling a one-element "key space" cannot restore the quantifier. -/
theorem singleton_family_obstruction {Program : Type}
    (M : WorkModel Program Unit MessagePair) (K budget denominator : Nat)
    (hlit : permitsLiterals M K) (hb : K+2080 ≤ budget) (hd : denominator > 1) :
    ¬ familySecure M (fun _ m => PheroHash.General.PH256.xof m 64) [()] budget denominator := by
  intro h
  obtain ⟨p,pair,u,he,hcost,hc⟩ := fixed_instance_obstruction M K budget hlit hb
  have hw : familyWin M (fun _ m => PheroHash.General.PH256.xof m 64) budget p () :=
    ⟨pair,u,he,hcost,hc.1,hc.2⟩
  have h' := h.2.2 p
  have hh := @decide_eq_true _ (Classical.propDecidable _) hw
  simp only [List.countP_cons,List.countP_nil,hh,ite_true,Nat.zero_add,List.length_cons,List.length_nil,
    Nat.mul_one] at h'
  omega

/-- Constant programs that ignore the public parameter are a natural
capability of a general-purpose computational model. -/
def permitsUniformLiterals {Program Key : Type}
    (M : WorkModel Program Key MessagePair) (K : Nat) : Prop :=
  ∀ pair : MessagePair, ∃ p, ∀ k, ∃ u, M.eval p k = some (pair,u) ∧
    u.total ≤ K+2*literalBits pair

/-- Merely sampling a dummy public key while retaining the same fixed
digest does not restore the security quantifier. No new keyed design
is proposed or implemented here. -/
theorem constant_family_obstruction {Program Key : Type}
    (M : WorkModel Program Key MessagePair)
    (digest : Key → List UInt8 → List UInt8) (keys : List Key)
    (K budget denominator : Nat)
    (hfixed : ∀ k ∈ keys, ∀ m, digest k m = PheroHash.General.PH256.xof m 64)
    (hlit : permitsUniformLiterals M K) (hb : K+2080 ≤ budget) (hd : denominator > 1) :
    ¬ familySecure M digest keys budget denominator := by
  intro h
  obtain ⟨pair,ha,hb',hc⟩ := fixed_digest_advice_obstruction
  obtain ⟨p,hp⟩ := hlit pair
  have hl : literalBits pair = 1040 := by simp [literalBits,ha,hb']
  have wins : ∀ k ∈ keys, familyWin M digest budget p k := by
    intro k hk
    obtain ⟨u,he,hu⟩ := hp k
    rw [hl] at hu
    refine ⟨pair,u,he,by omega,hc.1,?_⟩
    rw [hfixed k hk,hfixed k hk]
    exact hc.2
  have hw : keys.countP (fun k => @decide _ (Classical.propDecidable
      (familyWin M digest budget p k))) = keys.length := by
    rw [← List.countP_true]
    apply List.countP_congr
    intro k hk
    simp [wins k hk]
  have h' := h.2.2 p
  rw [hw] at h'
  have hlen : 0 < keys.length := List.length_pos_iff.mpr h.1
  have hd' : denominator ≤ 1 := Nat.le_of_mul_le_mul_right
    (show denominator * keys.length ≤ 1*keys.length by simpa using h') hlen
  omega

/-- A finite uniformly sampled seed can be used to choose a
precommitted range. Counting over independent uniform targets
preserves a per-seed upper bound. -/
theorem flatMap_length_bound {α β : Type} (xs : List α) (f : α → List β)
    (m : Nat) (h : ∀ x ∈ xs, (f x).length ≤ m) :
    (xs.flatMap f).length ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

noncomputable def seededTargetWins (F : List UInt8 → List UInt8)
    (seeds : List (List UInt8 → List UInt8)) (n : Nat) : List (List UInt8) :=
  seeds.flatMap fun choose => targetWins F choose n

theorem seeded_target_bound (F : List UInt8 → List UInt8)
    (seeds : List (List UInt8 → List UInt8)) (n q : Nat)
    (hrange : ∀ choose ∈ seeds, ∃ candidates : List (List UInt8),
      candidates.length ≤ q ∧ ∀ t ∈ messages n, choose t ∈ candidates) :
    (seededTargetWins F seeds n).length ≤ seeds.length * q := by
  apply flatMap_length_bound
  intro choose hc
  obtain ⟨candidates,hsize,hchoose⟩ := hrange choose hc
  exact Nat.le_trans (precommitted_range_bound F choose n candidates hchoose) hsize

theorem seeded_uniform_target_256 (seeds : List (List UInt8 → List UInt8))
    (hrange : ∀ choose ∈ seeds, ∃ candidates : List (List UInt8),
      candidates.length ≤ 2^256 ∧ ∀ t ∈ messages 64, choose t ∈ candidates) :
    2^256 * (seededTargetWins (fun m => PheroHash.General.PH256.xof m 64) seeds 64).length ≤
      seeds.length * (messages 64).length := by
  have h := Nat.mul_le_mul_left (2^256)
    (seeded_target_bound (fun m => PheroHash.General.PH256.xof m 64) seeds 64 (2^256) hrange)
  rw [messages_length]
  calc
    _ ≤ 2^256 * (seeds.length * 2^256) := h
    _ = seeds.length * (2^256 * 2^256) := by ac_rfl
    _ = _ := by rw [show 2^256 * 2^256 = 256^64 by decide]

/-! Second-preimage game with a uniformly sampled challenge and a
precommitted candidate range. Unlike uniform targets, the challenge's
digest distribution need not be uniform; an independent fiber bound
is necessary. -/
noncomputable def matchingChallenges {α β : Type} (F : α → β)
    (population : List α) (candidate : α) : List α := by
  classical
  exact population.filter (fun x => decide (F x = F candidate))

noncomputable def secondWins {α β : Type} (F : α → β)
    (population : List α) (choose : α → α) : List α := by
  classical
  exact population.filter (fun x => decide (x ≠ choose x ∧ F x = F (choose x)))

/-- A union of bounded fibers controls the uniform-challenge event,
without assuming independent candidate choices or uniform digests. -/
theorem second_range_bound {α β : Type} (F : α → β) (population candidates : List α)
    (choose : α → α) (m : Nat) (hpop : population.Nodup)
    (hchoose : ∀ x ∈ population, choose x ∈ candidates)
    (hfiber : ∀ y ∈ candidates, (matchingChallenges F population y).length ≤ m) :
    (secondWins F population choose).length ≤ candidates.length*m := by
  classical
  have hn : (secondWins F population choose).Nodup := List.Pairwise.filter _ hpop
  have hs : secondWins F population choose ⊆
      candidates.flatMap (matchingChallenges F population) := by
    intro x hx
    have hp := List.mem_filter.mp hx
    have he : x ≠ choose x ∧ F x = F (choose x) := of_decide_eq_true hp.2
    apply List.mem_flatMap.mpr
    refine ⟨choose x,hchoose x hp.1,List.mem_filter.mpr ⟨hp.1,?_⟩⟩
    exact decide_eq_true he.2
  exact Nat.le_trans (hn.length_le_of_subset hs) (flatMap_length_bound _ _ _ hfiber)

/-- Actual digest second-preimage theorem on the fixed-length 65-byte
message population, conditional on a uniform bound for every
candidate's digest fiber. The fiber hypothesis is not established
for the full permutation. -/
theorem actual_second_preimage_conditional (choose : List UInt8 → List UInt8)
    (candidates : List (List UInt8)) (q m : Nat)
    (hsize : candidates.length ≤ q)
    (hchoose : ∀ x ∈ messages 65, choose x ∈ candidates)
    (hfiber : ∀ y ∈ candidates,
      (matchingChallenges (fun x => PheroHash.General.PH256.xof x 64) (messages 65) y).length ≤ m) :
    (secondWins (fun x => PheroHash.General.PH256.xof x 64) (messages 65) choose).length ≤ q*m :=
  Nat.le_trans (second_range_bound _ _ _ _ _ (messages_nodup _) hchoose hfiber)
    (Nat.mul_le_mul_right _ hsize)

/-- Scaled form preserves rational bounds exactly, without rounding
the individual fiber cardinalities down to an integer quotient. -/
theorem second_range_scaled_bound {α β : Type} (F : α → β) (population candidates : List α)
    (choose : α → α) (k m : Nat) (hpop : population.Nodup)
    (hchoose : ∀ x ∈ population, choose x ∈ candidates)
    (hfiber : ∀ y ∈ candidates, k * (matchingChallenges F population y).length ≤ m) :
    k * (secondWins F population choose).length ≤ candidates.length*m := by
  classical
  have hn : (secondWins F population choose).Nodup := List.Pairwise.filter _ hpop
  have hs : secondWins F population choose ⊆
      candidates.flatMap (matchingChallenges F population) := by
    intro x hx
    have hp := List.mem_filter.mp hx
    have he : x ≠ choose x ∧ F x = F (choose x) := of_decide_eq_true hp.2
    exact List.mem_flatMap.mpr ⟨choose x,hchoose x hp.1,
      List.mem_filter.mpr ⟨hp.1,decide_eq_true he.2⟩⟩
  have h := Nat.mul_le_mul_left k (hn.length_le_of_subset hs)
  rw [List.length_flatMap] at h
  exact Nat.le_trans h (PheroHash.Security.PH256CapacityPacking.sum_scaled_bound _ _ _ _ hfiber)

/-- Transfer the existing restricted two-round capacity packing
certificate to a uniform row-6 challenge and a finite precommitted
candidate range. This guarantees a capacity-equality event bound only
on that domain; it is not a full-hash second-preimage theorem. -/
theorem row6_second_range
    (choose : PheroHash.Security.PH256CapacityPacking.Cube →
      PheroHash.Security.PH256CapacityPacking.Cube)
    (candidates : List PheroHash.Security.PH256CapacityPacking.Cube)
    (hchoose : ∀ x ∈ PheroHash.Security.PH256CapacityPacking.cubeInputs, choose x ∈ candidates)
    (one : Fin 64 → String) (two : Fin 64 → Fin 64 → String)
    (h1 : ∀ i : Fin 64, Std.Tactic.BVDecide.Reflect.verifyCert
       (PheroHash.Security.PH256FoldedDiff.Mask.formula 384 448 [384+i.val] 2) (one i) = true)
    (h2 : ∀ i j : Fin 64, i < j → Std.Tactic.BVDecide.Reflect.verifyCert
       (PheroHash.Security.PH256FoldedDiff.Mask.formula 384 448 [384+i.val,384+j.val] 2) (two i j) = true) :
    65 * (secondWins (PheroHash.Security.PH256CapacityPacking.cap 2)
      PheroHash.Security.PH256CapacityPacking.cubeInputs choose).length ≤
      candidates.length*2^64 := by
  apply second_range_scaled_bound _ _ _ _ _ _
    PheroHash.Security.PH256CapacityPacking.cubeInputs_nd hchoose
  intro c _
  exact PheroHash.Security.PH256CapacityPacking.row6_unordered_bound c one two h1 h2

end PheroHash.Security.PH256WorkModel



