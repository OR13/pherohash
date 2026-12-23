import PheroHash.Security.PH256MixedTranscript
import PheroHash.Security.PH256WordModel

/-! Scope of security claims for the concrete, deterministic PH-256.
These theorems are counting and game-reduction facts, not a method
to find a collision or a cryptanalytic work estimate. -/
namespace PheroHash.Security.PH256SecurityScope
set_option exponentiation.threshold 1024
open PheroHash.General
open PheroHash.General.PH256
open PheroHash.Security.LocalCounts
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Goals
open PheroHash.Security.PH256MixedTranscript
open PheroHash.Security.PH256Transcript
open PheroHash.Security.UniformSampler

def byteAlphabet : List UInt8 := bytes.map UInt8.ofBitVec

theorem alphabet_nodup : byteAlphabet.Nodup := by
  unfold byteAlphabet
  apply List.Pairwise.map _ _ bytes_nodup
  intro a b h e
  exact h (by simpa using congrArg UInt8.toBitVec e)

theorem alphabet_complete (b : UInt8) : b ∈ byteAlphabet := by
  unfold byteAlphabet
  exact List.mem_map.mpr ⟨b.toBitVec,bytes_complete _,by simp⟩

theorem alphabet_length : byteAlphabet.length = 256 := by
  simp [byteAlphabet,bytes]

def messages (n : Nat) : List (List UInt8) :=
  (assignments byteAlphabet n).map List.ofFn

theorem messages_length (n : Nat) : (messages n).length = 256^n := by
  rw [messages,List.length_map,assignments_length,alphabet_length]

theorem ofFn_inj {α : Type} {n : Nat} (f g : Fin n → α)
    (h : List.ofFn f = List.ofFn g) : f = g := by
  funext i
  have hi : i.val < (List.ofFn f).length := by simp
  have he := List.getElem_of_eq h hi
  simpa using he

theorem messages_nodup (n : Nat) : (messages n).Nodup := by
  unfold messages
  exact List.Pairwise.map _ (fun a b h e => h (ofFn_inj a b e))
    (assignments_nodup byteAlphabet alphabet_nodup n)

theorem messages_sound (n : Nat) (m : List UInt8) (h : m ∈ messages n) :
    m.length = n := by
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp h
  simp

theorem messages_complete (n : Nat) (m : List UInt8) (h : m.length = n) :
    m ∈ messages n := by
  let f : Fin n → UInt8 := fun i => m[i.val]'(by omega)
  apply List.mem_map.mpr
  refine ⟨f,assignments_complete byteAlphabet alphabet_complete n f,?_⟩
  apply List.ext_getElem
  · simpa using h.symm
  · intro i hi hi'
    simp [f]

/-- No function from (n+1)-byte strings to n-byte strings can be
injective. The proof is nonconstructive: no colliding values are
computed or returned by an executable search. -/
theorem finite_output_collision (F : List UInt8 → List UInt8) (n : Nat)
    (hlen : ∀ m, (F m).length = n) :
    ∃ a b : List UInt8, a.length = n+1 ∧ b.length = n+1 ∧ a ≠ b ∧ F a = F b := by
  classical
  apply Classical.byContradiction
  intro hc
  have hn : ((messages (n+1)).map F).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply (messages_nodup (n+1)).imp_of_mem
    intro a b ha hb hab he
    exact hc ⟨a,b,messages_sound _ _ ha,messages_sound _ _ hb,hab,he⟩
  have hs : (messages (n+1)).map F ⊆ messages n := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact messages_complete n (F a) (hlen a)
  have he := hn.length_le_of_subset hs
  rw [List.length_map,messages_length,messages_length,Nat.pow_succ] at he
  have hp : 0 < 256^n := Nat.pow_pos (by decide)
  omega

theorem actual_digest_collision_exists (n : Nat) :
    ∃ a b, a.length = n+1 ∧ b.length = n+1 ∧ Collision n a b :=
  finite_output_collision (fun m => PH256.xof m n) n (fun m => xof_length m n)

/-- A concrete fixed function cannot have collision resistance against
unrestricted non-uniform advice. This is an existence statement, and
does not provide any collision value. -/
theorem fixed_digest_advice_obstruction :
    ∃ advice : List UInt8 × List UInt8,
      advice.1.length = 65 ∧ advice.2.length = 65 ∧ Collision 64 advice.1 advice.2 := by
  obtain ⟨a,b,ha,hb,hc⟩ := actual_digest_collision_exists 64
  exact ⟨(a,b),ha,hb,hc⟩

/-- In an unconstrained model allowing arbitrary advice specific to
this one public hash, there exists a constant-output strategy that wins
the collision game without evaluating the hash at run time. This is
a nonconstructive pigeonhole consequence, not an algorithm for producing
the advice. A meaningful work claim must charge its generation or
exclude it through a stated adversary model. -/
theorem constant_advice_wins :
    ∃ strategy : Unit → List UInt8 × List UInt8,
      ∀ seed, Collision 64 (strategy seed).1 (strategy seed).2 ∧
        (strategy seed).1.length + (strategy seed).2.length = 130 := by
  obtain ⟨advice,ha,hb,hc⟩ := fixed_digest_advice_obstruction
  exact ⟨fun _ => advice,fun _ => ⟨hc,by simp [ha,hb]⟩⟩

/-- Exact rational transfer: if the ideal event probability is at most
B/D and the real-minus-ideal advantage is at most a/b, the real event
probability is at most B/D + a/b. Cross products avoid rounding. -/
theorem rational_transfer (r R i I B D a b : Nat) (hI : I > 0)
    (ideal : i*D ≤ I*B) (gap : b*r*I ≤ b*i*R+a*R*I) :
    r*D*b ≤ R*(B*b+D*a) := by
  have h := Nat.mul_le_mul_right D gap
  have hi := Nat.mul_le_mul_left (b*R) ideal
  have hx : r*D*b*I ≤ R*(B*b+D*a)*I := by
    calc
      _ = b*r*I*D := by ac_rfl
      _ ≤ (b*i*R+a*R*I)*D := h
      _ = (b*R)*(i*D)+a*R*I*D := by rw [Nat.add_mul]; ac_rfl
      _ ≤ (b*R)*(I*B)+a*R*I*D := Nat.add_le_add_right hi _
      _ = R*(B*b+D*a)*I := by rw [Nat.mul_add,Nat.add_mul]; ac_rfl
  exact Nat.le_of_mul_le_mul_right hx hI

/-- Generic additive probability transfer from a finite ideal game to
a finite real game. The cross-product hypothesis is exactly the
one-sided advantage bound Pr[real] - Pr[ideal] ≤ 1/8. -/
theorem transfer_one_eighth (r R i I : Nat) (hI : I > 0)
    (ideal : 8*i ≤ I) (gap : 8*r*I ≤ 8*i*R+R*I) :
    4*r ≤ R := by
  have h := Nat.mul_le_mul_right R ideal
  have hh : 8*r*I ≤ 2*R*I := by
    have hi : 8*i*R+R*I ≤ 2*R*I := by
      calc
        _ ≤ I*R+R*I := Nat.add_le_add_right h _
        _ = _ := by rw [Nat.mul_comm I R,Nat.two_mul,Nat.add_mul]
    exact Nat.le_trans gap hi
  have hc : 8*r ≤ 2*R := (Nat.le_of_mul_le_mul_right hh hI)
  omega

/-- The concrete collision event includes entry coverage for both
messages, so its witness is a win in the existing mixed transcript
monitor. The policy and list of transcripts are abstract: a future
computational model must justify their actual distribution and cost. -/
def realCollisionEvent (policy : List S → Query) (xs : List S) : Prop :=
  ∃ a b, Collision 64 a b ∧
    stepsCover PH256.permutation (entries policy xs) PH256.initial (blocks a) ∧
    stepsCover PH256.permutation (entries policy xs) PH256.initial (blocks b)

theorem realCollision_detect (policy : List S → Query) (xs : List S)
    (h : realCollisionEvent policy xs) : badPath [PH256.initial] xs = true := by
  obtain ⟨a,b,hc,ha,hb⟩ := h
  apply mixedCollisionEvent_detect policy xs
  refine ⟨PH256.permutation,PH256.permutation_injective,a,b,hc.1,?_,ha,hb⟩
  simpa only [digestUnder_actual] using hc.2

theorem falling_positive (N q : Nat) (hq : q ≤ N) : 0 < falling N q := by
  induction q generalizing N with
  | zero => simp [falling]
  | succ q ih =>
    rw [falling]
    exact Nat.mul_pos (by omega) (ih _ (by omega))

theorem ideal_paths_positive (policy : List S → Query) (q : Nat) (hq : q ≤ 2^1024) :
    0 < (mixedPaths policy q).length := by
  rw [mixedPaths_length policy q hq]
  exact falling_positive _ _ hq

theorem ideal_bad_254 (policy : List S → Query) (q : Nat) (hq : q ≤ 2^254) :
    8 * (mixedPaths policy q).countP (badPath [PH256.initial]) ≤ (mixedPaths policy q).length := by
  have hqn : q ≤ 2^1024 := Nat.le_trans hq (by decide)
  have h := mixed_bad_bound policy q hqn
  rw [Nat.mul_comm 8]
  apply probability_ratio_bound _ _ (2^1024-q+1) (q*(q+1)*2^512) 8 (by omega) h
  calc
    _ ≤ 8*((2^254)*(2^254+1)*2^512) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hq (Nat.add_le_add_right hq 1)))
    _ ≤ 2^1024-2^254+1 := by decide
    _ ≤ _ := Nat.add_le_add_right (Nat.sub_le_sub_left hq _) _

/-- The complete symbolic real collision bound under a stated
advantage hypothesis a/b (with b>0 for probability interpretation).
D = 2^1024-q+1 is the ideal fresh-response denominator. -/
theorem concrete_collision_quantitative (policy : List S → Query) (q : Nat)
    (hq : q ≤ 2^1024) (real : List (List S)) (a b : Nat)
    (gap : b * real.countP (badPath [PH256.initial]) * (mixedPaths policy q).length ≤
      b * (mixedPaths policy q).countP (badPath [PH256.initial]) * real.length +
      a * real.length * (mixedPaths policy q).length) :
    real.countP (fun xs => @decide _ (Classical.propDecidable (realCollisionEvent policy xs))) *
      (2^1024-q+1) * b ≤
      real.length * ((q*(q+1)*2^512)*b + (2^1024-q+1)*a) := by
  have hp := ideal_paths_positive policy q hq
  have hm := rational_transfer _ _ _ _ _ _ a b hp (mixed_bad_bound policy q hq) gap
  apply Nat.le_trans (Nat.mul_le_mul_right b (Nat.mul_le_mul_right _ (PH256Cut.countP_mono _ _ _ ?_))) hm
  intro xs _ h
  exact realCollision_detect policy xs (@of_decide_eq_true _ (Classical.propDecidable _) h)

/-- Concrete-to-ideal bridge. The only cryptographic hypothesis here
is an explicit one-sided bound on the monitored event's distinguishing
advantage, not an assertion that the ideal game describes PH-256.

For a uniformly weighted list of concrete runs and at most 2^254
fresh queries, if the rate/capacity-hit advantage is <= 1/8 then the
probability of a covered concrete collision is <= 1/4. All arithmetic
and event transfer are exact, but that advantage hypothesis has NOT
been established for the fixed permutation or any general adversary. -/
theorem concrete_collision_conditional (policy : List S → Query) (q : Nat)
    (hq : q ≤ 2^254) (real : List (List S))
    (gap : 8 * real.countP (badPath [PH256.initial]) * (mixedPaths policy q).length ≤
      8 * (mixedPaths policy q).countP (badPath [PH256.initial]) * real.length +
      real.length * (mixedPaths policy q).length) :
    4 * real.countP (fun xs => @decide _ (Classical.propDecidable (realCollisionEvent policy xs))) ≤
      real.length := by
  have hp := ideal_paths_positive policy q (Nat.le_trans hq (by decide))
  have hm := transfer_one_eighth _ _ _ _ hp (ideal_bad_254 policy q hq) gap
  apply Nat.le_trans (Nat.mul_le_mul_left 4 (PH256Cut.countP_mono _ _ _ ?_)) hm
  intro xs _ h
  exact realCollision_detect policy xs (@of_decide_eq_true _ (Classical.propDecidable _) h)

def realSecondPreimageEvent (policy : List S → Query) (challenge : List UInt8)
    (xs : List S) : Prop :=
  ∃ m, SecondPreimage 64 challenge m ∧
    stepsCover PH256.permutation (entries policy xs) PH256.initial (blocks challenge) ∧
    stepsCover PH256.permutation (entries policy xs) PH256.initial (blocks m)

theorem concrete_second_preimage_conditional (policy : List S → Query) (q : Nat)
    (hq : q ≤ 2^254) (real : List (List S)) (challenge : List UInt8)
    (gap : 8 * real.countP (badPath [PH256.initial]) * (mixedPaths policy q).length ≤
      8 * (mixedPaths policy q).countP (badPath [PH256.initial]) * real.length +
      real.length * (mixedPaths policy q).length) :
    4 * real.countP (fun xs => @decide _ (Classical.propDecidable
      (realSecondPreimageEvent policy challenge xs))) ≤ real.length := by
  apply Nat.le_trans (Nat.mul_le_mul_left 4 (PH256Cut.countP_mono _ _ _ ?_))
    (concrete_collision_conditional policy q hq real gap)
  intro xs _ h
  obtain ⟨m,hm,ha,hb⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  exact @decide_eq_true _ (Classical.propDecidable _) ⟨challenge,m,hm,ha,hb⟩

noncomputable def preimageMonitor (target : List UInt8) (xs : List S) : Bool :=
  badPath [PH256.initial] xs || pathHit (targetHit target) [] xs

def realPreimageEvent (policy : List S → Query) (target : List UInt8)
    (xs : List S) : Prop :=
  ∃ m, Preimage 64 target m ∧ stepsCover PH256.permutation (entries policy xs)
    PH256.initial (blocks m)

theorem realPreimage_detect (policy : List S → Query) (target : List UInt8) (xs : List S)
    (h : realPreimageEvent policy target xs) : preimageMonitor target xs = true := by
  obtain ⟨m,hm,hc⟩ := h
  apply mixedPreimageEvent_detect policy target xs
  refine ⟨PH256.permutation,m,?_,hc⟩
  simpa only [digestUnder_actual] using hm.2

theorem ideal_preimageMonitor_bound (policy : List S → Query) (q : Nat) (hq : q ≤ 2^1024)
    (target : List UInt8) :
    (mixedPaths policy q).countP (preimageMonitor target) * (2^1024-q+1) ≤
      (mixedPaths policy q).length * (q*(q+1)*2^512+q*2^512) := by
  have h1 := mixed_bad_bound policy q hq
  have h2 := mixed_target_bound policy q hq target
  have hcount := countP_or_le (mixedPaths policy q) (badPath [PH256.initial]) (pathHit (targetHit target) [])
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ hcount
    _ = _ := Nat.add_mul ..
    _ ≤ _ := Nat.add_le_add h1 h2
    _ = _ := (Nat.mul_add ..).symm

theorem ideal_preimageMonitor_254 (policy : List S → Query) (q : Nat) (hq : q ≤ 2^254)
    (target : List UInt8) :
    8 * (mixedPaths policy q).countP (preimageMonitor target) ≤ (mixedPaths policy q).length := by
  have hqn : q ≤ 2^1024 := Nat.le_trans hq (by decide)
  have h := ideal_preimageMonitor_bound policy q hqn target
  rw [Nat.mul_comm 8]
  apply probability_ratio_bound _ _ (2^1024-q+1) (q*(q+1)*2^512+q*2^512) 8 (by omega) h
  calc
    _ ≤ 8*((2^254)*(2^254+1)*2^512+(2^254)*2^512) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hq (Nat.add_le_add_right hq 1)))
        (Nat.mul_le_mul_right _ hq))
    _ ≤ 2^1024-2^254+1 := by decide
    _ ≤ _ := Nat.add_le_add_right (Nat.sub_le_sub_left hq _) _

theorem concrete_preimage_quantitative (policy : List S → Query) (q : Nat)
    (hq : q ≤ 2^1024) (real : List (List S)) (target : List UInt8) (a b : Nat)
    (gap : b * real.countP (preimageMonitor target) * (mixedPaths policy q).length ≤
      b * (mixedPaths policy q).countP (preimageMonitor target) * real.length +
      a * real.length * (mixedPaths policy q).length) :
    real.countP (fun xs => @decide _ (Classical.propDecidable (realPreimageEvent policy target xs))) *
      (2^1024-q+1) * b ≤
      real.length * ((q*(q+1)*2^512+q*2^512)*b + (2^1024-q+1)*a) := by
  have hp := ideal_paths_positive policy q hq
  have hm := rational_transfer _ _ _ _ _ _ a b hp (ideal_preimageMonitor_bound policy q hq target) gap
  apply Nat.le_trans (Nat.mul_le_mul_right b (Nat.mul_le_mul_right _ (PH256Cut.countP_mono _ _ _ ?_))) hm
  intro xs _ h
  exact realPreimage_detect policy target xs (@of_decide_eq_true _ (Classical.propDecidable _) h)

theorem concrete_preimage_conditional (policy : List S → Query) (q : Nat)
    (hq : q ≤ 2^254) (real : List (List S)) (target : List UInt8)
    (gap : 8 * real.countP (preimageMonitor target) * (mixedPaths policy q).length ≤
      8 * (mixedPaths policy q).countP (preimageMonitor target) * real.length +
      real.length * (mixedPaths policy q).length) :
    4 * real.countP (fun xs => @decide _ (Classical.propDecidable
      (realPreimageEvent policy target xs))) ≤ real.length := by
  have hp := ideal_paths_positive policy q (Nat.le_trans hq (by decide))
  have hm := transfer_one_eighth _ _ _ _ hp (ideal_preimageMonitor_254 policy q hq target) gap
  apply Nat.le_trans (Nat.mul_le_mul_left 4 (PH256Cut.countP_mono _ _ _ ?_)) hm
  intro xs _ h
  exact realPreimage_detect policy target xs (@of_decide_eq_true _ (Classical.propDecidable _) h)

/-! A randomized adversary can be represented by a finite uniform seed
list of policies. Each seed has one concrete transcript; the ideal
game enumerates all equally weighted fresh response paths for that
same policy. No independence of the chosen query sequence is assumed. -/
abbrev Policy := List S → Query
abbrev Run := Policy × List S

noncomputable def idealRuns (seeds : List Policy) (q : Nat) : List Run :=
  seeds.flatMap fun p => (mixedPaths p q).map (fun xs => (p,xs))

def consistentRun (q : Nat) (r : Run) : Prop :=
  r.2.length = q ∧ freshPolicy r.1 ∧ valid (entries r.1 r.2) ∧
    ∀ e ∈ entries r.1 r.2, PH256.permutation e.input = e.output

theorem ideal_runs_length (seeds : List Policy) (q : Nat) (hq : q ≤ 2^1024) :
    (idealRuns seeds q).length = seeds.length * falling (2^1024) q := by
  unfold idealRuns
  exact flatMap_length _ _ _ (fun p => by simp [mixedPaths_length p q hq])

theorem ideal_runs_monitor_bound (seeds : List Policy) (q : Nat)
    (monitor : List S → Bool)
    (bound : ∀ p : Policy, 8 * (mixedPaths p q).countP monitor ≤ (mixedPaths p q).length) :
    8 * (idealRuns seeds q).countP (fun r => monitor r.2) ≤ (idealRuns seeds q).length := by
  induction seeds with
  | nil => simp [idealRuns]
  | cons p ps ih =>
    have hp := bound p
    simp only [idealRuns,List.flatMap_cons,List.countP_append,List.countP_map,List.length_append,
      List.length_map,Nat.mul_add,Function.comp_def] at ih ⊢
    exact Nat.add_le_add hp ih

/-- Generic finite-seed transfer for any monitor and winning event
with a deterministic soundness implication. -/
theorem seeded_transfer (real : List Run) (q : Nat) (hq : q ≤ 2^1024) (hn : real ≠ [])
    (monitor : List S → Bool) (event : Run → Prop)
    (det : ∀ r, event r → monitor r.2 = true)
    (ideal : ∀ p : Policy, 8 * (mixedPaths p q).countP monitor ≤ (mixedPaths p q).length)
    (gap : 8 * real.countP (fun r => monitor r.2) * (idealRuns (real.map Prod.fst) q).length ≤
      8 * (idealRuns (real.map Prod.fst) q).countP (fun r => monitor r.2) * real.length +
      real.length * (idealRuns (real.map Prod.fst) q).length) :
    4 * real.countP (fun r => @decide _ (Classical.propDecidable (event r))) ≤ real.length := by
  have hp : 0 < (idealRuns (real.map Prod.fst) q).length := by
    rw [ideal_runs_length _ _ hq,List.length_map]
    exact Nat.mul_pos (List.length_pos_iff.mpr hn) (falling_positive _ _ hq)
  have hi := ideal_runs_monitor_bound (real.map Prod.fst) q monitor ideal
  have hm := transfer_one_eighth _ _ _ _ hp hi gap
  apply Nat.le_trans (Nat.mul_le_mul_left 4 (PH256Cut.countP_mono _ _ _ ?_)) hm
  intro r _ h
  exact det r (@of_decide_eq_true _ (Classical.propDecidable _) h)

/-- The finite seed coupling is explicit. The real side contains one
actual, consistent transcript per seed; the ideal side uses the same
seeds, with a balanced number of paths for each seed. The gap remains
an unproven computational hypothesis. -/
theorem seeded_concrete_collision_conditional (real : List Run) (q : Nat)
    (hq : q ≤ 2^254) (hn : real ≠ [])
    (_hv : ∀ r ∈ real, consistentRun q r)
    (gap : 8 * real.countP (fun r => badPath [PH256.initial] r.2) *
        (idealRuns (real.map Prod.fst) q).length ≤
      8 * (idealRuns (real.map Prod.fst) q).countP (fun r => badPath [PH256.initial] r.2) *
        real.length + real.length * (idealRuns (real.map Prod.fst) q).length) :
    4 * real.countP (fun r => @decide _ (Classical.propDecidable (realCollisionEvent r.1 r.2))) ≤
      real.length := by
  exact seeded_transfer real q (Nat.le_trans hq (by decide)) hn (badPath [PH256.initial])
    (fun r => realCollisionEvent r.1 r.2) (fun r => realCollision_detect r.1 r.2)
    (fun p => ideal_bad_254 p q hq) gap

theorem seeded_concrete_second_preimage_conditional (real : List Run) (q : Nat)
    (hq : q ≤ 2^254) (hn : real ≠ []) (_hv : ∀ r ∈ real, consistentRun q r)
    (challenge : List UInt8)
    (gap : 8 * real.countP (fun r => badPath [PH256.initial] r.2) *
        (idealRuns (real.map Prod.fst) q).length ≤
      8 * (idealRuns (real.map Prod.fst) q).countP (fun r => badPath [PH256.initial] r.2) *
        real.length + real.length * (idealRuns (real.map Prod.fst) q).length) :
    4 * real.countP (fun r => @decide _ (Classical.propDecidable
      (realSecondPreimageEvent r.1 challenge r.2))) ≤ real.length := by
  apply Nat.le_trans (Nat.mul_le_mul_left 4 (PH256Cut.countP_mono _ _ _ ?_))
    (seeded_concrete_collision_conditional real q hq hn _hv gap)
  intro r _ h
  obtain ⟨m,hm,ha,hb⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  exact @decide_eq_true _ (Classical.propDecidable _) ⟨challenge,m,hm,ha,hb⟩

theorem seeded_concrete_preimage_conditional (real : List Run) (q : Nat)
    (hq : q ≤ 2^254) (hn : real ≠ []) (_hv : ∀ r ∈ real, consistentRun q r)
    (target : List UInt8)
    (gap : 8 * real.countP (fun r => preimageMonitor target r.2) *
        (idealRuns (real.map Prod.fst) q).length ≤
      8 * (idealRuns (real.map Prod.fst) q).countP (fun r => preimageMonitor target r.2) *
        real.length + real.length * (idealRuns (real.map Prod.fst) q).length) :
    4 * real.countP (fun r => @decide _ (Classical.propDecidable
      (realPreimageEvent r.1 target r.2))) ≤ real.length := by
  exact seeded_transfer real q (Nat.le_trans hq (by decide)) hn (preimageMonitor target)
    (fun r => realPreimageEvent r.1 target r.2) (fun r => realPreimage_detect r.1 target r.2)
    (fun p => ideal_preimageMonitor_254 p q hq target) gap

end PheroHash.Security.PH256SecurityScope
