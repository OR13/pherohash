import PheroHash.Security.PH256Goals
import PheroHash.Security.PH256Cut
import PheroHash.Security.UniformSampler

/-!
# Deterministic sponge transcript reductions and balanced projections

The reduction concerns the real PH-256 sponge. Counting of fresh
uniform states is a separate ideal-forward-permutation assumption;
it is not a theorem about the randomness of the fixed PH-256 round.
-/
namespace PheroHash.Security.PH256Transcript
set_option exponentiation.threshold 1024
open PheroHash.General
open PheroHash.General.PH256
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Goals
open PheroHash.Security.LocalCounts

def selected (low : Bool) (j : Fin 16) : Bool := (decide (j.val < 8)) == low

def partEq (low : Bool) (s t : S) : Prop :=
  ∀ j p, selected low j = true → s j p = t j p

theorem partEq_rate (s t : S) (h : PH256Goals.rateBytes s = PH256Goals.rateBytes t) : partEq true s t := by
  intro j p hj
  have hj' : j.val < 8 := by simpa [selected] using hj
  exact equal_rate_bits s t h j p hj'

theorem partEq_capacity (s t : S) (h : capacity s = capacity t) : partEq false s t := by
  intro j p hj
  have hj' : ¬ j.val < 8 := by simpa [selected] using hj
  let i : Fin 8 := ⟨j.val-8,by omega⟩
  have e := congrFun (congrFun h i) p
  have ej : (⟨8+i.val,by omega⟩ : Fin 16) = j := by
    apply Fin.eq_of_val_eq
    simp [i]
    omega
  unfold capacity at e
  rwa [ej] at e

def blocks (m : List UInt8) : List (List UInt8) :=
  PheroHash.General.Sponge.chunks PH256.rate (PheroHash.General.Sponge.pad PH256.rate PH256.domain m).length (PheroHash.General.Sponge.pad PH256.rate PH256.domain m)

def prefixState (bs : List (List UInt8)) : S :=
  PheroHash.General.Sponge.absorbB permutation PH256.xorBlock initial bs

/-- The actual transcript must cover every nonempty absorbed block
prefix of a message. It may contain unrelated permutation responses. -/
def covers (out : List S) (m : List UInt8) : Prop :=
  ∀ q t : List (List UInt8), blocks m = q ++ t → q ≠ [] → prefixState q ∈ out

theorem pad_nonempty (m : List UInt8) : PheroHash.General.Sponge.pad PH256.rate PH256.domain m ≠ [] := by
  unfold PheroHash.General.Sponge.pad
  dsimp only
  split <;> simp

theorem blocks_nonempty (m : List UInt8) : blocks m ≠ [] := by
  unfold blocks
  generalize he : PheroHash.General.Sponge.pad PH256.rate PH256.domain m = p
  cases p with
  | nil => exact False.elim (pad_nonempty m he)
  | cons a as => simp [PheroHash.General.Sponge.chunks]

theorem absorbed_prefix (m : List UInt8) : absorbed m = prefixState (blocks m) := by
  unfold absorbed PheroHash.General.Sponge.absorbed prefixState blocks
  exact PheroHash.General.Sponge.absorb_chunks _ _ _

theorem final_in_outputs (out : List S) (m : List UInt8) (hc : covers out m) :
    absorbed m ∈ out := by
  rw [absorbed_prefix]
  exact hc (blocks m) [] (by simp) (blocks_nonempty m)

theorem covered_prefix (out : List S) (m : List UInt8) (hc : covers out m)
    (q t : List (List UInt8)) (he : blocks m = q ++ t) :
    prefixState q ∈ initial :: out := by
  by_cases hq : q = []
  · subst q
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (hc q t he hq)

/-- Include the initial state as a sentinel. A return to it or a
rate/capacity equality between distinct observed states is bad. -/
def badTranscript (out : List S) : Prop :=
  initial ∈ out ∨
    ∃ s ∈ initial::out, ∃ t ∈ initial::out, s ≠ t ∧
      (partEq true s t ∨ partEq false s t)

/-- Every 64-byte collision of the real sponge implies a return to
the initial state or a rate/capacity collision in its covering
transcript. This reduction is deterministic, with no ideal assumption. -/
theorem collision64_badTranscript (out : List S) (m m' : List UInt8)
    (hc : Collision 64 m m') (hm : covers out m) (hm' : covers out m') :
    badTranscript out := by
  by_cases e : absorbed m = absorbed m'
  · obtain ⟨q,t,q',t',h,h',hq,hbad⟩ := message_collision m m' hc.1 e
    change blocks m = q ++ t at h
    change blocks m' = q' ++ t' at h'
    rcases hbad with ⟨hne,hcap⟩ | ⟨hr,hqn,_⟩ | ⟨hr,hqn,_⟩
    · exact Or.inr ⟨prefixState q,covered_prefix out m hm q t h,
        prefixState q',covered_prefix out m' hm' q' t' h',hne,Or.inr (partEq_capacity _ _ hcap)⟩
    · have hh := hm q t h hqn
      left
      unfold prefixState at hh
      rwa [hr] at hh
    · have hh := hm' q' t' h' hqn
      left
      unfold prefixState at hh
      rwa [hr] at hh
  · right
    refine ⟨absorbed m,List.mem_cons_of_mem _ (final_in_outputs out m hm),
      absorbed m',List.mem_cons_of_mem _ (final_in_outputs out m' hm'),e,Or.inl ?_⟩
    have hd := hc.2
    rw [xof_rate,xof_rate] at hd
    exact partEq_rate _ _ hd

theorem secondPreimage64_badTranscript (out : List S) (challenge candidate : List UInt8)
    (h : SecondPreimage 64 challenge candidate) (hc : covers out challenge) (hm : covers out candidate) :
    badTranscript out :=
  collision64_badTranscript out challenge candidate h hc hm

theorem preimage64_hit (out : List S) (target m : List UInt8)
    (h : Preimage 64 target m) (hc : covers out m) :
    ∃ s ∈ out, PH256Goals.rateBytes s = target := by
  refine ⟨absorbed m,final_in_outputs out m hc,?_⟩
  have e := h.2
  rwa [xof_rate] at e

/-! Exact balanced projection cardinalities. -/

def cellPartMatch (low : Bool) (t x : Chemical) : Bool :=
  accepts (fun j b => if selected low j then b == t j else true) x

theorem cellPartMatch_iff (low : Bool) (t x : Chemical) :
    cellPartMatch low t x = true ↔ ∀ j, selected low j = true → x j = t j := by
  unfold cellPartMatch
  rw [accepts_iff]
  constructor
  · intro h j hj
    simpa [hj] using h j
  · intro h j
    by_cases hj : selected low j = true
    · simp [hj,h j hj]
    · simp [hj]

theorem cellPartCount (low : Bool) (t : Chemical) :
    cellInputs.countP (cellPartMatch low t) = 256 := by
  unfold cellInputs cellPartMatch
  rw [assignment_count]
  have h : (List.ofFn fun j : Fin 16 => bools.countP
      (fun b => if selected low j then b == t j else true)) =
      List.ofFn (fun j : Fin 16 => if selected low j then 1 else 2) := by
    apply congrArg List.ofFn
    funext j
    cases selected low j <;> cases t j <;> simp [bools]
  rw [h]
  cases low <;> decide

noncomputable def partCount (low : Bool) (t : S) : Nat := by
  classical
  exact stateInputs.countP (fun s => decide (partEq low s t))

set_option exponentiation.threshold 1024 in
/-- Each fixed 512-bit half of the 1024-bit state has exactly 2^512
preimages among all states. The proof factors through independent cell
coordinate enumeration, not permutation or differential assumptions. -/
theorem partCount_exact (low : Bool) (t : S) :
    partCount low t = 2^512 := by
  classical
  have eq : partCount low t =
      (List.ofFn fun i : Fin 64 => cellInputs.countP (cellPartMatch low (cellView t i))).prod := by
    unfold partCount stateInputs
    rw [List.countP_map,← assignment_count cellInputs 64]
    apply List.countP_congr
    intro f _
    simp only [Function.comp_apply,decide_eq_true_eq,accepts_iff]
    constructor
    · intro h i
      apply (cellPartMatch_iff _ _ _).mpr
      intro j hj
      have e := h j (indexCell i) hj
      simpa [stateView,cellView,PheroHash.General.cellOf,cell_index] using e
    · intro h j p hj
      have e := (cellPartMatch_iff _ _ _).mp (h (cellIndex p)) j hj
      simpa [stateView,cellView,PheroHash.General.cellOf,index_cell] using e
  rw [eq]
  have el : (List.ofFn fun i : Fin 64 => cellInputs.countP (cellPartMatch low (cellView t i))) =
      List.replicate 64 256 := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_ofFn,cellPartCount,List.getElem_replicate]
  rw [el,List.prod_replicate_nat]

/-! Upper counting bounds for each fresh uniform oracle response. -/

noncomputable def halfHit (t s : S) : Bool := by
  classical
  exact decide (partEq true s t ∨ partEq false s t)

noncomputable def seenHit (seen : List S) (s : S) : Bool := seen.any (fun t => halfHit t s)

theorem halfHit_iff (t s : S) : halfHit t s = true ↔
    partEq true s t ∨ partEq false s t := by
  classical
  simp [halfHit]

theorem seenHit_iff (seen : List S) (s : S) : seenHit seen s = true ↔
    ∃ t ∈ seen, partEq true s t ∨ partEq false s t := by
  classical
  simp [seenHit,List.any_eq_true,halfHit_iff]

theorem partEq_symm (low : Bool) (s t : S) (h : partEq low s t) : partEq low t s :=
  fun j p hj => (h j p hj).symm

theorem seenHit_self (seen : List S) (s : S) (h : s ∈ seen) : seenHit seen s = true :=
  (seenHit_iff _ _).mpr ⟨s,h,Or.inl (fun _ _ _ => rfl)⟩

theorem countP_or_le {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem halfHit_count (t : S) : stateInputs.countP (halfHit t) ≤ 2^512+2^512 := by
  classical
  have h := countP_or_le stateInputs (fun s => decide (partEq true s t))
    (fun s => decide (partEq false s t))
  change _ ≤ partCount true t + partCount false t at h
  rw [partCount_exact,partCount_exact] at h
  have he : stateInputs.countP (halfHit t) =
      stateInputs.countP (fun s => decide (partEq true s t) || decide (partEq false s t)) := by
    apply List.countP_congr
    intro s _
    simp [halfHit_iff]
  rwa [he]

theorem seenHit_count (seen : List S) :
    stateInputs.countP (seenHit seen) ≤ seen.length * (2^512+2^512) := by
  classical
  induction seen with
  | nil =>
    unfold seenHit
    simp
  | cons t ts ih =>
    have h := countP_or_le stateInputs (halfHit t) (seenHit ts)
    have he : stateInputs.countP (seenHit (t::ts)) =
      stateInputs.countP (fun x => halfHit t x || seenHit ts x) := rfl
    rw [he,List.length_cons,Nat.add_mul,Nat.one_mul]
    have ht := halfHit_count t
    omega

/-- Fresh output space in a forward-only ideal permutation experiment,
given all previous distinct responses. -/
noncomputable def available (out : List S) : List S := by
  classical
  exact stateInputs.filter (fun s => decide (s ∉ out))

theorem state_single_count (s : S) :
    stateInputs.countP (fun x => @decide _ (Classical.propDecidable (x = s))) = 1 := by
  classical
  letI : DecidableEq S := fun a b => Classical.propDecidable (a = b)
  letI : BEq S := instBEqOfDecidableEq
  letI : LawfulBEq S := inferInstance
  have h := stateInputs_nodup.count (a := s)
  rw [ite_eq_left (stateInputs_complete s),List.count_eq_countP] at h
  exact h

theorem used_count (out : List S) (h : out.Nodup) :
    stateInputs.countP (fun s => @decide _ (Classical.propDecidable (s ∈ out))) = out.length := by
  classical
  have he := PH256Cut.selected_partition stateInputs out (fun s => s) h
  have hm : (out.map (fun s => stateInputs.countP (fun x => decide (x = s)))).sum = out.length := by
    have e : out.map (fun s => stateInputs.countP (fun x => decide (x = s))) =
      List.replicate out.length 1 := by
      calc
        _ = out.map (fun _ => 1) := List.map_congr_left (fun s _ => state_single_count s)
        _ = _ := List.map_const
    rw [e,List.sum_replicate_nat,Nat.mul_one]
  have hm' := he.symm.trans hm
  have he' : stateInputs.countP (fun s => @decide _ (Classical.propDecidable (s ∈ out))) =
      stateInputs.countP (fun s => decide (s ∈ out)) := by
    apply List.countP_congr
    intro s _
    simp only [decide_eq_true_eq]
  exact he'.trans hm'

theorem available_length (out : List S) (h : out.Nodup) :
    (available out).length = 2^1024-out.length := by
  classical
  unfold available
  rw [← List.countP_eq_length_filter]
  have h1 := count_complement stateInputs (fun s => @decide _ (Classical.propDecidable (s ∈ out)))
  have h2 : stateInputs.countP (fun s => decide (s ∉ out)) =
      stateInputs.countP (fun s => !(@decide _ (Classical.propDecidable (s ∈ out)))) := by
    apply List.countP_congr
    intro s _
    simp
  rw [used_count out h,stateInputs_length] at h1
  rw [h2]
  omega

/-- The numerator of the conditional bad-event probability in a
fresh-uniform-output experiment. It counts rate and capacity
projection collisions with any prior state, including the initial
sentinel. Denominator is the number of unused outputs. -/
theorem fresh_bad_count (out : List S) :
    (available out).countP (seenHit (initial::out)) ≤
      (out.length+1)*(2^512+2^512) := by
  apply Nat.le_trans (List.filter_sublist.countP_le)
  exact seenHit_count (initial::out)

/-- For a fixed 64-byte target, at most 2^512 possible states have
that serialized rate, even if the target itself has no preimage. -/
theorem rate_target_count (target : List UInt8) :
    stateInputs.countP (fun s => @decide _ (Classical.propDecidable (PH256Goals.rateBytes s = target))) ≤ 2^512 := by
  classical
  by_cases ht : ∃ s : S, PH256Goals.rateBytes s = target
  · obtain ⟨t,ht⟩ := ht
    rw [← partCount_exact true t]
    apply PH256Cut.countP_mono
    intro s _ h
    have e : PH256Goals.rateBytes s = target := @of_decide_eq_true _ (Classical.propDecidable _) h
    exact decide_eq_true (partEq_rate _ _ (e.trans ht.symm))
  · have he : stateInputs.countP (fun s => @decide _ (Classical.propDecidable (PH256Goals.rateBytes s = target))) =
        stateInputs.countP (fun _ => false) := by
      apply List.countP_congr
      intro s _
      simp only [decide_eq_true_eq,Bool.false_eq_true]
      exact ⟨fun h => ht ⟨s,h⟩,False.elim⟩
    rw [he]
    simp

theorem fresh_preimage_count (out : List S) (target : List UInt8) :
    (available out).countP (fun s => @decide _ (Classical.propDecidable (PH256Goals.rateBytes s = target))) ≤ 2^512 :=
  Nat.le_trans List.filter_sublist.countP_le (rate_target_count target)

/-- Monitor projection hits among ordered fresh oracle responses. -/
noncomputable def badPath : List S → List S → Bool
  | _, [] => false
  | seen, x::xs => seenHit seen x || badPath (x::seen) xs

theorem halfHit_symm (a b : S) (h : halfHit a b = true) : halfHit b a = true := by
  rw [halfHit_iff] at h ⊢
  exact h.elim (fun e => Or.inl (partEq_symm _ _ _ e)) (fun e => Or.inr (partEq_symm _ _ _ e))

theorem badPath_false (seen xs : List S) (h : badPath seen xs = false) :
    (∀ a ∈ xs, ∀ b ∈ seen, halfHit b a = false) ∧
    (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → halfHit b a = false) := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [badPath,Bool.or_eq_false_iff] at h
    obtain ⟨hp,hq⟩ := ih (x::seen) h.2
    have hx (b : S) (hb : b ∈ seen) : halfHit b x = false := by
      cases he : halfHit b x
      · rfl
      · have hbad := (seenHit_iff _ _).mpr ⟨b,hb,(halfHit_iff _ _).mp he⟩
        rw [h.1] at hbad
        contradiction
    constructor
    · intro a ha b hb
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hx b hb
      · exact hp a ha b (List.mem_cons_of_mem _ hb)
    · intro a ha b hb hne
      rcases List.mem_cons.mp ha with hea | ha
      · subst a
        rcases List.mem_cons.mp hb with heb | hb
        · subst b
          exact False.elim (hne rfl)
        · have e := hp b hb x List.mem_cons_self
          cases he : halfHit b x
          · rfl
          · have hbad := halfHit_symm b x he
            rw [e] at hbad
            contradiction
      · rcases List.mem_cons.mp hb with heb | hb
        · subst b
          exact hp a ha x List.mem_cons_self
        · exact hq a ha b hb hne

/-- The monitor includes the initial sentinel. Every deterministic
collision/second-preimage bad transcript triggers the monitor. -/
theorem badTranscript_detected (out : List S) (h : badTranscript out) :
    badPath [initial] out = true := by
  cases e : badPath [initial] out
  · obtain ⟨hprev,hpair⟩ := badPath_false [initial] out e
    rcases h with hi | ⟨s,hs,t,ht,hne,he⟩
    · have hh := hprev initial hi initial (by simp)
      have hs := (halfHit_iff initial initial).mpr (Or.inl (fun _ _ _ => rfl))
      rw [hh] at hs
      contradiction
    · have hhit := (halfHit_iff t s).mpr he
      rcases List.mem_cons.mp hs with rfl | hs
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact False.elim (hne rfl)
        · have hh := hprev t ht initial (by simp)
          have hh' := halfHit_symm t initial hhit
          rw [hh] at hh'
          contradiction
      · rcases List.mem_cons.mp ht with rfl | ht
        · have hh := hprev s hs initial (by simp)
          rw [hh] at hhit
          contradiction
        · have hh := hpair s hs t ht hne
          rw [hh] at hhit
          contradiction
  · rfl

/-! Path-level bounds in an ideal *forward-output* experiment.

We explicitly count the equally weighted ordered lists of q distinct
uniform output states, rather than claiming that actual PH-256 states
are uniform. A proof that an adaptive experiment has this distribution
or that the fixed permutation satisfies it is a separate obligation.
-/
open PheroHash.Security.UniformSampler

noncomputable def forwardPaths (q : Nat) : List (List S) := by
  classical
  letI : DecidableEq S := fun a b => Classical.propDecidable (a = b)
  letI : BEq S := instBEqOfDecidableEq
  letI : LawfulBEq S := inferInstance
  exact paths stateInputs q

theorem forwardPaths_length (q : Nat) :
    (forwardPaths q).length = falling (2^1024) q := by
  classical
  unfold forwardPaths
  rw [paths_length,stateInputs_length]

theorem forwardPaths_nodup (q : Nat) : (forwardPaths q).Nodup := by
  classical
  exact paths_nodup q stateInputs stateInputs_nodup

theorem badPath_eq (seen xs : List S) :
    badPath seen xs = pathHit seenHit seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih => simp only [badPath,pathHit,ih]

/-- The ideal forward generic collision bad-event bound for q distinct
uniform states, expressed by cross-multiplying finite counts:
Pr[bad] ≤ q(q+1)·2^512/(2^1024-q+1). This includes the initial
sentinel. It does not model chosen inverse queries. -/
theorem forward_bad_bound (q : Nat) (hq : q ≤ 2^1024) :
    (forwardPaths q).countP (badPath [initial]) * (2^1024-q+1) ≤
      (forwardPaths q).length * (q*(q+1)*2^512) := by
  classical
  letI : DecidableEq S := fun a b => Classical.propDecidable (a = b)
  letI : BEq S := instBEqOfDecidableEq
  letI : LawfulBEq S := inferInstance
  have hD : (2^1024-q+1)+q ≤ stateInputs.length+1 := by rw [stateInputs_length]; omega
  have h := path_union_bound seenHit stateInputs stateInputs [initial] q (2^1024-q+1)
    (fun k => k*(2^512+2^512)) (List.Sublist.refl _) (by rwa [stateInputs_length]) hD seenHit_count
  rw [List.length_singleton,budget_linear (2^512) 1 q (by decide),
      show 2*1+q-1 = q+1 by omega] at h
  have he : badPath [initial] = pathHit seenHit [initial] := funext (badPath_eq [initial])
  rw [he]
  exact h

noncomputable def targetHit (target : List UInt8) (_ : List S) (s : S) : Bool :=
  @decide _ (Classical.propDecidable (PH256Goals.rateBytes s = target))

theorem targetPath_iff (target : List UInt8) (seen out : List S) :
    pathHit (targetHit target) seen out = true ↔ ∃ s ∈ out, PH256Goals.rateBytes s = target := by
  classical
  induction out generalizing seen with
  | nil => simp [pathHit]
  | cons s out ih =>
    simp only [pathHit,Bool.or_eq_true,ih,targetHit,decide_eq_true_eq,List.mem_cons]
    constructor
    · intro h
      rcases h with h | ⟨t,ht,h⟩
      · exact ⟨s,Or.inl rfl,h⟩
      · exact ⟨t,Or.inr ht,h⟩
    · rintro ⟨t,rfl | ht,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t,ht,h⟩

/-- Fixed-target preimage hit bound for q distinct uniform forward
outputs: Pr[hit] ≤ q·2^512/(2^1024-q+1). The target is fixed before
sampling; the result does not address chosen targets or inverse calls. -/
theorem forward_preimage_bound (q : Nat) (hq : q ≤ 2^1024) (target : List UInt8) :
    (forwardPaths q).countP (pathHit (targetHit target) []) * (2^1024-q+1) ≤
      (forwardPaths q).length * (q*2^512) := by
  classical
  letI : DecidableEq S := fun a b => Classical.propDecidable (a = b)
  letI : BEq S := instBEqOfDecidableEq
  letI : LawfulBEq S := inferInstance
  have hD : (2^1024-q+1)+q ≤ stateInputs.length+1 := by rw [stateInputs_length]; omega
  have h := path_union_bound (targetHit target) stateInputs stateInputs [] q (2^1024-q+1)
    (fun _ => 2^512) (List.Sublist.refl _) (by rwa [stateInputs_length]) hD (fun _ => rate_target_count target)
  rw [budget_constant] at h
  exact h

/-! The same sponge reduction for any injective ideal-oracle
permutation, with exactly PH-256's rate, capacity and padding. -/

def prefixUnder (P : S → S) (bs : List (List UInt8)) : S :=
  PheroHash.General.Sponge.absorbB P PH256.xorBlock initial bs

def absorbedUnder (P : S → S) (m : List UInt8) : S :=
  PheroHash.General.Sponge.absorbed P PH256.xorBlock PH256.rate PH256.domain initial m

def digestUnder (P : S → S) (m : List UInt8) : List UInt8 :=
  PH256Goals.rateBytes (absorbedUnder P m)

def coversUnder (P : S → S) (out : List S) (m : List UInt8) : Prop :=
  ∀ q t : List (List UInt8), blocks m = q ++ t → q ≠ [] → prefixUnder P q ∈ out

theorem absorbedUnder_prefix (P : S → S) (m : List UInt8) :
    absorbedUnder P m = prefixUnder P (blocks m) := by
  unfold absorbedUnder PheroHash.General.Sponge.absorbed prefixUnder blocks
  exact PheroHash.General.Sponge.absorb_chunks _ _ _

theorem digestUnder_actual (m : List UInt8) :
    digestUnder permutation m = PH256.xof m 64 := (xof_rate m).symm

theorem finalUnder_in_outputs (P : S → S) (out : List S) (m : List UInt8)
    (hc : coversUnder P out m) : absorbedUnder P m ∈ out := by
  rw [absorbedUnder_prefix]
  exact hc (blocks m) [] (by simp) (blocks_nonempty m)

theorem coveredUnder_prefix (P : S → S) (out : List S) (m : List UInt8)
    (hc : coversUnder P out m) (q t : List (List UInt8)) (he : blocks m = q ++ t) :
    prefixUnder P q ∈ initial :: out := by
  by_cases hq : q = []
  · subst q
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (hc q t he hq)

theorem equality_both_parts (s t : S)
    (hr : PH256Goals.rateBytes s = PH256Goals.rateBytes t)
    (hc : capacity s = capacity t) : s = t := by
  funext j p
  by_cases hj : j.val < 8
  · exact equal_rate_bits _ _ hr j p hj
  · exact partEq_capacity _ _ hc j p (by simp [selected,hj])

theorem collisionUnder_bad (P : S → S) (hP : ∀ s t, P s = P t → s = t)
    (out : List S) (m m' : List UInt8) (hne : m ≠ m')
    (hc : digestUnder P m = digestUnder P m') (hm : coversUnder P out m)
    (hm' : coversUnder P out m') : badTranscript out := by
  by_cases e : absorbedUnder P m = absorbedUnder P m'
  · have partsP : PheroHash.General.Sponge.Parts P PH256.xorBlock capacity PH256.rate :=
      ⟨hP,fun s b _ => capacity_preserved s b, xorBlock_block⟩
    obtain ⟨q,t,q',t',h,h',hq,hbad⟩ :=
      PheroHash.General.Sponge.message_collision partsP (by decide) PH256.domain (by decide)
        initial m m' hne e
    change blocks m = q ++ t at h
    change blocks m' = q' ++ t' at h'
    rcases hbad with ⟨hne,hcap⟩ | ⟨hr,hqn,_⟩ | ⟨hr,hqn,_⟩
    · exact Or.inr ⟨prefixUnder P q,coveredUnder_prefix P out m hm q t h,
        prefixUnder P q',coveredUnder_prefix P out m' hm' q' t' h',hne,Or.inr (partEq_capacity _ _ hcap)⟩
    · have hh := hm q t h hqn
      left
      unfold prefixUnder at hh
      rwa [hr] at hh
    · have hh := hm' q' t' h' hqn
      left
      unfold prefixUnder at hh
      rwa [hr] at hh
  · right
    exact ⟨absorbedUnder P m,List.mem_cons_of_mem _ (finalUnder_in_outputs P out m hm),
      absorbedUnder P m',List.mem_cons_of_mem _ (finalUnder_in_outputs P out m' hm'),e,
      Or.inl (partEq_rate _ _ hc)⟩

/-- This event is deliberately permissive: there exist an injective
permutation and two distinct messages with equal digest whose
absorbing prefixes are covered by the output list. Any successful
forward-only oracle execution is contained in it. -/
def collisionEvent (out : List S) : Prop :=
  ∃ P : S → S, (∀ s t, P s = P t → s = t) ∧
    ∃ m m', m ≠ m' ∧ digestUnder P m = digestUnder P m' ∧
      coversUnder P out m ∧ coversUnder P out m'

def preimageEvent (target : List UInt8) (out : List S) : Prop :=
  ∃ P : S → S, ∃ m, digestUnder P m = target ∧ coversUnder P out m

theorem collisionEvent_detect (out : List S) (h : collisionEvent out) :
    badPath [initial] out = true := by
  obtain ⟨P,hP,m,m',hne,hc,hm,hm'⟩ := h
  exact badTranscript_detected _ (collisionUnder_bad P hP out m m' hne hc hm hm')

theorem preimageEvent_detect (target : List UInt8) (out : List S) (h : preimageEvent target out) :
    pathHit (targetHit target) [] out = true := by
  obtain ⟨P,m,hd,hm⟩ := h
  exact (targetPath_iff target [] out).mpr
    ⟨absorbedUnder P m,finalUnder_in_outputs P out m hm,hd⟩

/-- Generic 64-byte collision (and covered second-preimage) success
bound for the explicitly uniform forward-output path space.
No assumption is made that the *fixed* PH-256 permutation realizes
that path distribution. Chosen inverse queries are not modeled. -/
theorem ideal_forward_collision (q : Nat) (hq : q ≤ 2^1024) :
    (forwardPaths q).countP (fun out => @decide _ (Classical.propDecidable (collisionEvent out))) *
        (2^1024-q+1) ≤ (forwardPaths q).length * (q*(q+1)*2^512) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (PH256Cut.countP_mono _ _ _ ?_)) (forward_bad_bound q hq)
  intro out _ h
  exact collisionEvent_detect out (@of_decide_eq_true _ (Classical.propDecidable _) h)

/-- Generic fixed-target 64-byte preimage bound in the same explicit
path model. The target must be fixed independently of the samples
and every absorption output involved in the candidate must be covered. -/
theorem ideal_forward_preimage (q : Nat) (hq : q ≤ 2^1024) (target : List UInt8) :
    (forwardPaths q).countP (fun out => @decide _ (Classical.propDecidable (preimageEvent target out))) *
        (2^1024-q+1) ≤ (forwardPaths q).length * (q*2^512) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (PH256Cut.countP_mono _ _ _ ?_)) (forward_preimage_bound q hq target)
  intro out _ h
  exact preimageEvent_detect target out (@of_decide_eq_true _ (Classical.propDecidable _) h)

theorem probability_ratio_bound (success total D B k : Nat)
    (hd : 0 < D) (h : success*D ≤ total*B) (hk : k*B ≤ D) :
    success*k ≤ total := by
  by_cases hb : B = 0
  · rw [hb,Nat.mul_zero] at h
    have hz : success*D = 0 := by omega
    have hs : success = 0 := (Nat.mul_eq_zero.mp hz).resolve_right (by omega)
    simp [hs]
  · apply Nat.le_of_mul_le_mul_right (c := B) _ (by omega)
    calc
      success*k*B = success*(k*B) := Nat.mul_assoc _ _ _
      _ ≤ success*D := Nat.mul_le_mul_left _ hk
      _ ≤ total*B := h

/-- A concrete constant-probability query lower bound in the ideal
forward-output model: at most 2^254 fresh outputs give collision
success probability at most 1/8. This supports the generic 256-bit
birthday scale, not a security claim about the fixed permutation. -/
theorem ideal_forward_collision_254 (q : Nat) (hq : q ≤ 2^254) :
    (forwardPaths q).countP (fun out => @decide _ (Classical.propDecidable (collisionEvent out))) * 8 ≤
      (forwardPaths q).length := by
  have hqn : q ≤ 2^1024 := Nat.le_trans hq (by decide)
  have h := ideal_forward_collision q hqn
  apply probability_ratio_bound _ _ (2^1024-q+1) (q*(q+1)*2^512) 8 (by omega) h
  calc
    _ ≤ 8*((2^254)*(2^254+1)*2^512) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hq (Nat.add_le_add_right hq 1)))
    _ ≤ 2^1024-2^254+1 := by decide
    _ ≤ _ := Nat.add_le_add_right (Nat.sub_le_sub_left hq _) _

/-- Fixed-target preimage success probability in this restricted
forward-output model remains at most 2^-255 through 2^256 fresh
outputs. This is not a bound for an adversary with inverse queries. -/
theorem ideal_forward_preimage_256 (q : Nat) (hq : q ≤ 2^256) (target : List UInt8) :
    (forwardPaths q).countP (fun out => @decide _ (Classical.propDecidable (preimageEvent target out))) * 2^255 ≤
      (forwardPaths q).length := by
  have hqn : q ≤ 2^1024 := Nat.le_trans hq (by decide)
  have h := ideal_forward_preimage q hqn target
  apply probability_ratio_bound _ _ (2^1024-q+1) (q*2^512) (2^255) (by omega) h
  calc
    _ ≤ (2^255)*((2^256)*2^512) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)
    _ ≤ 2^1024-2^256+1 := by decide
    _ ≤ _ := Nat.add_le_add_right (Nat.sub_le_sub_left hq _) _

def secondPreimageEvent (challenge : List UInt8) (out : List S) : Prop :=
  ∃ P : S → S, (∀ s t, P s = P t → s = t) ∧
    ∃ candidate, challenge ≠ candidate ∧ digestUnder P challenge = digestUnder P candidate ∧
      coversUnder P out challenge ∧ coversUnder P out candidate

theorem ideal_forward_second_preimage (q : Nat) (hq : q ≤ 2^1024) (challenge : List UInt8) :
    (forwardPaths q).countP (fun out => @decide _ (Classical.propDecidable (secondPreimageEvent challenge out))) *
        (2^1024-q+1) ≤ (forwardPaths q).length * (q*(q+1)*2^512) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (PH256Cut.countP_mono _ _ _ ?_)) (ideal_forward_collision q hq)
  intro out _ h
  obtain ⟨P,hP,candidate,hne,he,hc,hm⟩ :=
    @of_decide_eq_true _ (Classical.propDecidable _) h
  exact @decide_eq_true _ (Classical.propDecidable _) ⟨P,hP,challenge,candidate,hne,he,hc,hm⟩

/-! A concrete warning about why the generic assumption is essential.
A bijective permutation alone is not enough, despite correct padding. -/

def identityMessage0 : List UInt8 := List.replicate 64 0 ++ List.replicate 64 1
def identityMessage1 : List UInt8 := List.replicate 64 1 ++ List.replicate 64 0

theorem identitySponge_collision :
    identityMessage0 ≠ identityMessage1 ∧
      digestUnder id identityMessage0 = digestUnder id identityMessage1 := by native_decide

end PheroHash.Security.PH256Transcript
