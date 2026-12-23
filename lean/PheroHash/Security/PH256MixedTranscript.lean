import PheroHash.Security.PH256Transcript
import PheroHash.Security.AdaptiveSampler

/-! A lazy two-sided permutation transcript. Fresh forward responses
are outputs and fresh inverse responses are inputs. Only the *sampled*
side of each entry is included in the projection-collision monitor.
An inverse-created edge cannot be the first inverse edge of a sponge
path unless a capacity hit occurs between random responses (or the
initial state). This is a deterministic reduction; the probability
model is a separate adaptive uniform-pool experiment. -/
namespace PheroHash.Security.PH256MixedTranscript
set_option exponentiation.threshold 1024

open PheroHash.General
open PheroHash.General.PH256
open PheroHash.Security.PH256React
open PH256Transcript
open UniformSampler

structure Entry where
  input : S
  output : S
  inverse : Bool

def Entry.response (e : Entry) : S := if e.inverse then e.input else e.output

def forwardOutputs (es : List Entry) : List S :=
  es.filterMap fun e => if e.inverse then none else some e.output

theorem mem_forwardOutputs (es : List Entry) (s : S) :
    s ∈ forwardOutputs es ↔ ∃ e ∈ es, e.inverse = false ∧ e.output = s := by
  unfold forwardOutputs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e,he,h⟩
    cases hi : e.inverse <;> simp [hi] at h
    exact ⟨e,he,hi,h⟩
  · rintro ⟨e,he,hi,rfl⟩
    exact ⟨e,he,by simp [hi]⟩

theorem forward_subset_responses (es : List Entry) :
    forwardOutputs es ⊆ es.map Entry.response := by
  intro s hs
  obtain ⟨e,he,hi,rfl⟩ := (mem_forwardOutputs _ _).mp hs
  exact List.mem_map.mpr ⟨e,he,by simp [Entry.response,hi]⟩

theorem badPath_false_nodup (seen xs : List S) (h : badPath seen xs = false) :
    xs.Nodup := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [badPath,Bool.or_eq_false_iff] at h
    apply List.nodup_cons.mpr
    refine ⟨?_,ih _ h.2⟩
    intro hx
    have hh := (badPath_false (x::seen) xs h.2).1 x hx x (by simp)
    have he := (halfHit_iff x x).mpr (Or.inr (fun _ _ _ => rfl))
    rw [hh] at he
    contradiction

theorem map_nodup_injective_on {α β : Type} (f : α → β) (es : List α)
    (hn : (es.map f).Nodup) {e e' : α} (he : e ∈ es) (he' : e' ∈ es)
    (h : f e = f e') : e = e' := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    obtain ⟨ha,hrest⟩ := List.nodup_cons.mp (show (f a :: es.map f).Nodup from hn)
    rcases List.mem_cons.mp he with hea | he
    · rcases List.mem_cons.mp he' with hea' | he'
      · exact hea.trans hea'.symm
      · have hh : f e' = f a := h.symm.trans (congrArg f hea)
        exact False.elim (ha (List.mem_map.mpr ⟨e',he',hh⟩))
    · rcases List.mem_cons.mp he' with hea' | he'
      · have hh : f e = f a := h.trans (congrArg f hea')
        exact False.elim (ha (List.mem_map.mpr ⟨e,he,hh⟩))
      · exact ih hrest he he'

/-- Full entry coverage for each absorption edge; cached queries
may reuse any entry, including one PH256.initially created by an inverse
query. -/
def stepsCover (P : S → S) (es : List Entry) (s : S) : List (List UInt8) → Prop
  | [] => True
  | b::bs => (∃ e ∈ es, e.input = PH256.xorBlock s b ∧ e.output = P (PH256.xorBlock s b)) ∧
      stepsCover P es (P (PH256.xorBlock s b)) bs

/-- With no random-response projection hit, a reachable state
cannot use an inverse-created entry. The predecessor's capacity
is unchanged by rate-block XOR. -/
theorem reachable_edge_forward (es : List Entry) (responses : List S)
    (hr : responses = es.map Entry.response) (hbad : badPath [PH256.initial] responses = false)
    (s : S) (hs : s ∈ PH256.initial::forwardOutputs es) (b : List UInt8)
    (e : Entry) (he : e ∈ es) (hx : e.input = PH256.xorBlock s b) :
    e.inverse = false := by
  cases hi : e.inverse
  · rfl
  · have hc : PH256.capacity e.input = PH256.capacity s := hx.symm ▸ PH256.capacity_preserved s b
    have hresp : e.response = e.input := by simp [Entry.response,hi]
    have hm : e.response ∈ responses := by rw [hr]; exact List.mem_map.mpr ⟨e,he,rfl⟩
    have hit : halfHit s e.response = true := by
      apply (halfHit_iff _ _).mpr
      right
      rw [hresp]
      exact partEq_capacity _ _ hc
    obtain ⟨hinit,hpair⟩ := badPath_false [PH256.initial] responses hbad
    rcases List.mem_cons.mp hs with rfl | hs
    · have hh := hinit e.response hm PH256.initial (by simp)
      rw [hh] at hit
      contradiction
    · obtain ⟨ef,hef,hif,heof⟩ := (mem_forwardOutputs _ _).mp hs
      have hfresp : ef.response = s := by simp [Entry.response,hif,heof]
      have hfm : s ∈ responses := by
        rw [← hfresp,hr]
        exact List.mem_map.mpr ⟨ef,hef,rfl⟩
      have hne : e.response ≠ s := by
        intro heq
        have hn := badPath_false_nodup _ _ hbad
        rw [hr] at hn
        have heef := map_nodup_injective_on Entry.response es hn he hef (heq.trans hfresp.symm)
        have hh := congrArg Entry.inverse heef
        rw [hi,hif] at hh
        contradiction
      have hh := hpair e.response hm s hfm hne
      rw [hh] at hit
      contradiction

theorem covered_forward_prefix (P : S → S) (es : List Entry) (responses : List S)
    (hr : responses = es.map Entry.response) (hbad : badPath [PH256.initial] responses = false)
    (s : S) (hs : s ∈ PH256.initial::forwardOutputs es)
    (q t : List (List UInt8)) (hq : q ≠ []) (hc : stepsCover P es s (q++t)) :
    PheroHash.General.Sponge.absorbB P PH256.xorBlock s q ∈ forwardOutputs es := by
  induction q generalizing s with
  | nil => contradiction
  | cons b bs ih =>
    change stepsCover P es s (b::(bs++t)) at hc
    obtain ⟨⟨e,he,hx,hy⟩,ht⟩ := hc
    have hi := reachable_edge_forward es responses hr hbad s hs b e he hx
    have hout : P (PH256.xorBlock s b) ∈ forwardOutputs es :=
      (mem_forwardOutputs _ _).mpr ⟨e,he,hi,hy⟩
    change PheroHash.General.Sponge.absorbB P PH256.xorBlock (P (PH256.xorBlock s b)) bs ∈ forwardOutputs es
    by_cases hb : bs = []
    · subst bs; exact hout
    · exact ih (P (PH256.xorBlock s b)) (List.mem_cons_of_mem _ hout) hb ht

theorem covered_forward (P : S → S) (es : List Entry) (responses : List S)
    (hr : responses = es.map Entry.response) (hbad : badPath [PH256.initial] responses = false)
    (m : List UInt8) (hc : stepsCover P es PH256.initial (blocks m)) :
    coversUnder P (forwardOutputs es) m := by
  intro q t he hq
  rw [he] at hc
  exact covered_forward_prefix P es responses hr hbad PH256.initial (by simp) q t hq hc

/-- A collision in a fully entry-covered mixed transcript forces a
hit among the sampled (not adversary-chosen) endpoints. -/
theorem mixed_collision_detect (P : S → S) (hP : ∀ s t, P s = P t → s = t)
    (es : List Entry) (m m' : List UInt8) (hne : m ≠ m')
    (hc : digestUnder P m = digestUnder P m')
    (hm : stepsCover P es PH256.initial (blocks m)) (hm' : stepsCover P es PH256.initial (blocks m')) :
    badPath [PH256.initial] (es.map Entry.response) = true := by
  cases hbad : badPath [PH256.initial] (es.map Entry.response)
  · have h := collisionUnder_bad P hP (forwardOutputs es) m m' hne hc
      (covered_forward P es _ rfl hbad m hm) (covered_forward P es _ rfl hbad m' hm')
    have hsub := forward_subset_responses es
    have hbad' : badTranscript (es.map Entry.response) := by
      rcases h with h | ⟨s,hs,t,ht,hn,hh⟩
      · exact Or.inl (hsub h)
      · right
        refine ⟨s,?_,t,?_,hn,hh⟩
        · rcases List.mem_cons.mp hs with rfl | hs
          · simp
          · exact List.mem_cons_of_mem _ (hsub hs)
        · rcases List.mem_cons.mp ht with rfl | ht
          · simp
          · exact List.mem_cons_of_mem _ (hsub ht)
    have hdet := badTranscript_detected _ hbad'
    rw [hbad] at hdet
    contradiction
  · rfl

/-! Concrete replay of adaptive fresh queries and their response pools.
The deterministic policy sees the ordered history of fresh responses
(latest first); that history uniquely determines its earlier choices.
Cached queries reveal no new response and are not new entries. -/

structure Query where
  inverse : Bool
  chosen : S

def Query.entry (q : Query) (response : S) : Entry :=
  if q.inverse then ⟨response,q.chosen,true⟩ else ⟨q.chosen,response,false⟩

theorem Query.response_entry (q : Query) (r : S) : (q.entry r).response = r := by
  cases h : q.inverse <;> simp [Query.entry,Entry.response,h]

def replay (policy : List S → Query) : List S → List Entry
  | [] => []
  | x::xs => (policy xs).entry x :: replay policy xs

theorem replay_responses (policy : List S → Query) (hist : List S) :
    (replay policy hist).map Entry.response = hist := by
  induction hist with
  | nil => rfl
  | cons x xs ih => simp [replay,Query.response_entry,ih]

theorem replay_length (policy : List S → Query) (hist : List S) :
    (replay policy hist).length = hist.length := by
  induction hist with
  | nil => rfl
  | cons x xs ih => simp [replay,ih]

def valid (es : List Entry) : Prop :=
    (es.map Entry.input).Nodup ∧ (es.map Entry.output).Nodup

def querySide (q : Query) (es : List Entry) : List S :=
  if q.inverse then es.map Entry.output else es.map Entry.input

def responseSide (q : Query) (es : List Entry) : List S :=
  if q.inverse then es.map Entry.input else es.map Entry.output

def freshPolicy (policy : List S → Query) : Prop :=
  ∀ hist, hist.length < 2^1024 → valid (replay policy hist) →
    (policy hist).chosen ∉ querySide (policy hist) (replay policy hist)

/-- For a valid partial bijection, draw uniformly from the unused
side. The fallback on invalid histories only totalizes the tree
definition: fresh policies never take such a branch. -/
noncomputable def pool (policy : List S → Query) (hist : List S) : List S := by
  classical
  exact if valid (replay policy hist) then
    available (responseSide (policy hist) (replay policy hist))
  else stateInputs.take (2^1024-hist.length)

theorem responseSide_length (q : Query) (es : List Entry) :
    (responseSide q es).length = es.length := by
  cases h : q.inverse <;> simp [responseSide,h]

theorem responseSide_nodup (q : Query) (es : List Entry) (hv : valid es) :
    (responseSide q es).Nodup := by
  cases h : q.inverse
  · exact (by simpa [responseSide,h] using hv.2)
  · exact (by simpa [responseSide,h] using hv.1)

theorem pool_length (policy : List S → Query) (hist : List S) (_h : hist.length < 2^1024) :
    (pool policy hist).length = 2^1024-hist.length := by
  classical
  unfold pool
  split
  · rename_i hv
    rw [available_length _ (responseSide_nodup _ _ hv),responseSide_length,replay_length]
  · rw [List.length_take,stateInputs_length,Nat.min_eq_left (Nat.sub_le ..)]

theorem pool_sublist (policy : List S → Query) (hist : List S) :
    (pool policy hist).Sublist stateInputs := by
  classical
  unfold pool
  split
  · exact List.filter_sublist
  · exact List.take_sublist _ _

theorem pool_nodup (policy : List S → Query) (hist : List S) :
    (pool policy hist).Nodup := (pool_sublist policy hist).nodup stateInputs_nodup

theorem valid_cons (policy : List S → Query) (hf : freshPolicy policy) (hist : List S)
    (hv : valid (replay policy hist)) (hn : hist.length < 2^1024) (x : S)
    (hx : x ∈ pool policy hist) : valid (replay policy (x::hist)) := by
  classical
  have hq := hf hist hn hv
  have hr : x ∉ responseSide (policy hist) (replay policy hist) := by
    simp only [pool,ite_eq_left hv,available,List.mem_filter,decide_eq_true_eq] at hx
    exact hx.2
  cases hi : (policy hist).inverse <;>
    simp [querySide,responseSide,hi] at hq hr <;>
    simp [replay,Query.entry,hi,valid,hv.1,hv.2]
  · exact ⟨hq,hr⟩
  · exact ⟨hr,hq⟩

theorem paths_valid (policy : List S → Query) (hf : freshPolicy policy)
    (n : Nat) (hist : List S) (hv : valid (replay policy hist))
    (hn : hist.length+n ≤ 2^1024) (xs : List S)
    (hx : xs ∈ AdaptiveSampler.paths (pool policy) hist n) :
    valid (replay policy (xs.reverse++hist)) := by
  induction n generalizing hist xs with
  | zero =>
    simp [AdaptiveSampler.paths] at hx
    subst xs
    exact hv
  | succ n ih =>
    obtain ⟨x,hx',hrest⟩ := List.mem_flatMap.mp hx
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hrest
    have hnext := valid_cons policy hf hist hv (by omega) x hx'
    have he := ih (x::hist) hnext (by simp; omega) ys hys
    simpa [List.reverse_cons,List.append_assoc] using he

def entries (policy : List S → Query) (xs : List S) : List Entry :=
    (replay policy xs.reverse).reverse

theorem entries_responses (policy : List S → Query) (xs : List S) :
    (entries policy xs).map Entry.response = xs := by
  simp [entries,List.map_reverse,replay_responses]

noncomputable def mixedPaths (policy : List S → Query) (q : Nat) : List (List S) :=
  AdaptiveSampler.paths (pool policy) [] q

theorem mixedPaths_length (policy : List S → Query) (q : Nat) (hq : q ≤ 2^1024) :
    (mixedPaths policy q).length = falling (2^1024) q := by
  unfold mixedPaths
  exact AdaptiveSampler.paths_length (pool policy) _ _ [] (pool_length policy) (by simpa using hq)

theorem mixedPaths_nodup (policy : List S → Query) (q : Nat) :
    (mixedPaths policy q).Nodup :=
  AdaptiveSampler.paths_nodup (pool policy) q [] (pool_nodup policy)

theorem mixedPaths_valid (policy : List S → Query) (hf : freshPolicy policy)
    (q : Nat) (hq : q ≤ 2^1024) (xs : List S) (hx : xs ∈ mixedPaths policy q) :
    valid (replay policy xs.reverse) := by
  have h := paths_valid policy hf q [] (by simp [valid,replay]) (by simpa using hq) xs hx
  simpa using h

noncomputable def hit (hist : List S) (s : S) : Bool :=
    seenHit (hist++[PH256.initial]) s

theorem hit_count (hist : List S) :
    stateInputs.countP (hit hist) ≤ (hist.length+1)*(2^512+2^512) := by
  change stateInputs.countP (seenHit (hist++[PH256.initial])) ≤ _
  simpa using seenHit_count (hist++[PH256.initial])

theorem hit_path (hist xs : List S) :
    pathHit hit hist xs = badPath (hist++[PH256.initial]) xs := by
  induction xs generalizing hist with
  | nil => rfl
  | cons x xs ih => simp [pathHit,badPath,hit,ih]

theorem shifted_budget (C k n : Nat) :
    budget (fun j => (j+1)*(C+C)) k n = budget (fun j => j*(C+C)) (k+1) n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [budget,ih]

/-- The adaptive pools have N-k choices at every fresh query, even
for a mixed forward/inverse policy. Count projection hits only
among sampled endpoints (and the initial state). -/
theorem mixed_bad_bound (policy : List S → Query) (q : Nat) (hq : q ≤ 2^1024) :
    (mixedPaths policy q).countP (badPath [PH256.initial]) * (2^1024-q+1) ≤
      (mixedPaths policy q).length * (q*(q+1)*2^512) := by
  have h := AdaptiveSampler.union_bound (pool policy) stateInputs hit (2^1024) q
    (2^1024-q+1) [] (fun k => (k+1)*(2^512+2^512)) (pool_length policy)
    (pool_sublist policy) (by simpa using hq) (by simp; omega) hit_count
  rw [List.length_nil,shifted_budget,budget_linear (2^512) 1 q (by decide),
      show 2*1+q-1 = q+1 by omega] at h
  have he : pathHit hit [] = badPath [PH256.initial] := funext (fun xs => by simpa using hit_path [] xs)
  rw [he] at h
  exact h

def mixedCollisionEvent (policy : List S → Query) (xs : List S) : Prop :=
  ∃ P : S → S, (∀ s t, P s = P t → s = t) ∧
    ∃ m m', m ≠ m' ∧ digestUnder P m = digestUnder P m' ∧
      stepsCover P (entries policy xs) PH256.initial (blocks m) ∧
      stepsCover P (entries policy xs) PH256.initial (blocks m')

theorem mixedCollisionEvent_detect (policy : List S → Query) (xs : List S)
    (h : mixedCollisionEvent policy xs) : badPath [PH256.initial] xs = true := by
  obtain ⟨P,hP,m,m',hn,hc,hm,hm'⟩ := h
  have hdet := mixed_collision_detect P hP (entries policy xs) m m' hn hc hm hm'
  rwa [entries_responses] at hdet

/-- Collision bound in the lazy two-sided adaptive fresh-response
experiment. This also covers second preimage including challenge
absorption. It does not assert the fixed PH-256 permutation is ideal. -/
theorem ideal_mixed_collision (policy : List S → Query) (q : Nat) (hq : q ≤ 2^1024) :
    (mixedPaths policy q).countP (fun xs => @decide _ (Classical.propDecidable (mixedCollisionEvent policy xs))) *
      (2^1024-q+1) ≤ (mixedPaths policy q).length * (q*(q+1)*2^512) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (PH256Cut.countP_mono _ _ _ ?_)) (mixed_bad_bound policy q hq)
  intro xs _ h
  exact mixedCollisionEvent_detect policy xs (@of_decide_eq_true _ (Classical.propDecidable _) h)

def mixedSecondPreimageEvent (policy : List S → Query) (challenge : List UInt8)
    (xs : List S) : Prop :=
  ∃ P : S → S, (∀ s t, P s = P t → s = t) ∧
    ∃ candidate, challenge ≠ candidate ∧ digestUnder P challenge = digestUnder P candidate ∧
      stepsCover P (entries policy xs) PH256.initial (blocks challenge) ∧
      stepsCover P (entries policy xs) PH256.initial (blocks candidate)

theorem ideal_mixed_second_preimage (policy : List S → Query) (q : Nat) (hq : q ≤ 2^1024)
    (challenge : List UInt8) :
    (mixedPaths policy q).countP (fun xs => @decide _ (Classical.propDecidable
        (mixedSecondPreimageEvent policy challenge xs))) * (2^1024-q+1) ≤
      (mixedPaths policy q).length * (q*(q+1)*2^512) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (PH256Cut.countP_mono _ _ _ ?_)) (ideal_mixed_collision policy q hq)
  intro xs _ h
  obtain ⟨P,hP,m,hn,hc,hm,hm'⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  exact @decide_eq_true _ (Classical.propDecidable _) ⟨P,hP,challenge,m,hn,hc,hm,hm'⟩

def mixedPreimageEvent (policy : List S → Query) (target : List UInt8) (xs : List S) : Prop :=
  ∃ P : S → S, ∃ m, digestUnder P m = target ∧
      stepsCover P (entries policy xs) PH256.initial (blocks m)

theorem mixedPreimageEvent_detect (policy : List S → Query) (target : List UInt8)
    (xs : List S) (h : mixedPreimageEvent policy target xs) :
    (badPath [PH256.initial] xs || pathHit (targetHit target) [] xs) = true := by
  obtain ⟨P,m,hd,hm⟩ := h
  cases hb : badPath [PH256.initial] xs
  · have hcover := covered_forward P (entries policy xs) xs (entries_responses policy xs).symm hb m hm
    have hf := finalUnder_in_outputs P (forwardOutputs (entries policy xs)) m hcover
    have hs := forward_subset_responses _ hf
    rw [entries_responses] at hs
    have ht := (targetPath_iff target [] xs).mpr ⟨absorbedUnder P m,hs,hd⟩
    simp [ht]
  · simp

theorem mixed_target_bound (policy : List S → Query) (q : Nat) (hq : q ≤ 2^1024)
    (target : List UInt8) :
    (mixedPaths policy q).countP (pathHit (targetHit target) []) * (2^1024-q+1) ≤
      (mixedPaths policy q).length * (q*2^512) := by
  have h := AdaptiveSampler.union_bound (pool policy) stateInputs (targetHit target) (2^1024) q
    (2^1024-q+1) [] (fun _ => 2^512) (pool_length policy) (pool_sublist policy)
    (by simpa using hq) (by simp; omega) (fun _ => rate_target_count target)
  rw [budget_constant] at h
  exact h

/-- A conservative fixed-target preimage bound with inverse calls:
the bad-capacity/rate event plus a fresh response with target rate.
The target is fixed independently of the samples. -/
theorem ideal_mixed_preimage (policy : List S → Query) (q : Nat) (hq : q ≤ 2^1024)
    (target : List UInt8) :
    (mixedPaths policy q).countP (fun xs => @decide _ (Classical.propDecidable
        (mixedPreimageEvent policy target xs))) * (2^1024-q+1) ≤
      (mixedPaths policy q).length * (q*(q+1)*2^512 + q*2^512) := by
  have h1 := mixed_bad_bound policy q hq
  have h2 := mixed_target_bound policy q hq target
  have hm := PH256Cut.countP_mono (mixedPaths policy q)
    (fun xs => @decide _ (Classical.propDecidable (mixedPreimageEvent policy target xs)))
    (fun xs => badPath [PH256.initial] xs || pathHit (targetHit target) [] xs)
    (fun xs _ h => mixedPreimageEvent_detect policy target xs
        (@of_decide_eq_true _ (Classical.propDecidable _) h))
  have hcount := countP_or_le (mixedPaths policy q) (badPath [PH256.initial]) (pathHit (targetHit target) [])
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_trans hm hcount)
    _ = _ := Nat.add_mul .. 
    _ ≤ _ := Nat.add_le_add h1 h2
    _ = _ := (Nat.mul_add ..).symm

theorem ideal_mixed_collision_254 (policy : List S → Query) (q : Nat) (hq : q ≤ 2^254) :
    (mixedPaths policy q).countP (fun xs => @decide _ (Classical.propDecidable
        (mixedCollisionEvent policy xs))) * 8 ≤ (mixedPaths policy q).length := by
  have hqn : q ≤ 2^1024 := Nat.le_trans hq (by decide)
  have h := ideal_mixed_collision policy q hqn
  apply probability_ratio_bound _ _ (2^1024-q+1) (q*(q+1)*2^512) 8 (by omega) h
  calc
    _ ≤ 8*((2^254)*(2^254+1)*2^512) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hq (Nat.add_le_add_right hq 1)))
    _ ≤ 2^1024-2^254+1 := by decide
    _ ≤ _ := Nat.add_le_add_right (Nat.sub_le_sub_left hq _) _

theorem ideal_mixed_preimage_254 (policy : List S → Query) (q : Nat) (hq : q ≤ 2^254)
    (target : List UInt8) :
    (mixedPaths policy q).countP (fun xs => @decide _ (Classical.propDecidable
        (mixedPreimageEvent policy target xs))) * 8 ≤ (mixedPaths policy q).length := by
  have hqn : q ≤ 2^1024 := Nat.le_trans hq (by decide)
  have h := ideal_mixed_preimage policy q hqn target
  apply probability_ratio_bound _ _ (2^1024-q+1) (q*(q+1)*2^512+q*2^512) 8 (by omega) h
  calc
    _ ≤ 8*((2^254)*(2^254+1)*2^512 + (2^254)*2^512) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hq (Nat.add_le_add_right hq 1)))
        (Nat.mul_le_mul_right _ hq))
    _ ≤ 2^1024-2^254+1 := by decide
    _ ≤ _ := Nat.add_le_add_right (Nat.sub_le_sub_left hq _) _

end PheroHash.Security.PH256MixedTranscript
