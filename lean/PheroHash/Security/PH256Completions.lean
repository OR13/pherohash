import PheroHash.Security.PH256MixedTranscript

/-! Every valid partially exposed permutation has a canonical
enumeration of completions. The remaining input list fixes the order
of coordinates; every permutation of the unused outputs specifies
exactly one full permutation extending the entries. -/
namespace PheroHash.Security.PH256Completions
set_option exponentiation.threshold 1024
open PheroHash.General.PH256
open PheroHash.Security.PH256React
open PH256Transcript
open PH256MixedTranscript
open UniformSampler

noncomputable def remainingInputs (es : List Entry) : List S :=
  available (es.map Entry.input)

noncomputable def remainingOutputs (es : List Entry) : List S :=
  available (es.map Entry.output)

theorem available_mem (es : List S) (s : S) : s ∈ available es ↔ s ∉ es := by
  classical
  simp [available,stateInputs_complete]

theorem remaining_lengths (es : List Entry) (hv : valid es) :
    (remainingInputs es).length = 2^1024-es.length ∧
    (remainingOutputs es).length = 2^1024-es.length := by
  unfold remainingInputs remainingOutputs
  rw [available_length _ hv.1,available_length _ hv.2,List.length_map,List.length_map]
  exact ⟨rfl,rfl⟩

noncomputable def completions (es : List Entry) : List (List S) := by
  classical
  exact paths (remainingOutputs es) (remainingInputs es).length

theorem completions_count (es : List Entry) (hv : valid es) :
    (completions es).length = falling (2^1024-es.length) (2^1024-es.length) := by
  classical
  unfold completions
  rw [paths_length,(remaining_lengths es hv).1,(remaining_lengths es hv).2]

theorem completions_nodup (es : List Entry) : (completions es).Nodup := by
  classical
  exact paths_nodup _ _ (List.filter_sublist.nodup stateInputs_nodup)

theorem completion_mem (es : List Entry) (rs : List S) :
    rs ∈ completions es ↔ rs.length = (remainingInputs es).length ∧ rs.Nodup ∧ rs ⊆ remainingOutputs es := by
  classical
  exact paths_mem_iff _ _ _ (List.filter_sublist.nodup stateInputs_nodup)

def agrees (P : S → S) (es : List Entry) : Prop :=
  ∀ e ∈ es, P e.input = e.output

noncomputable def encodeCompletion (es : List Entry) (P : S → S) : List S :=
    (remainingInputs es).map P

theorem encode_mem (es : List Entry) (P : S → S) (hi : ∀ a b, P a = P b → a = b)
    (he : agrees P es) : encodeCompletion es P ∈ completions es := by
  apply (completion_mem _ _).mpr
  refine ⟨by simp [encodeCompletion],?_,?_⟩
  · unfold encodeCompletion
    have hn : (remainingInputs es).Nodup := List.filter_sublist.nodup stateInputs_nodup
    exact List.Pairwise.map P (fun a b (h : a ≠ b) eq => h (hi a b eq)) hn
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    apply (available_mem _ _).mpr
    intro h
    obtain ⟨e,he',heq⟩ := List.mem_map.mp h
    have hh : e.input = u := hi _ _ ((he e he').trans heq)
    exact (available_mem _ _).mp hu (List.mem_map.mpr ⟨e,he',hh⟩)

theorem encode_injective (es : List Entry) (P Q : S → S)
    (hP : agrees P es) (hQ : agrees Q es)
    (h : encodeCompletion es P = encodeCompletion es Q) : P = Q := by
  funext s
  by_cases hs : s ∈ es.map Entry.input
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    exact (hP e he).trans (hQ e he).symm
  · exact List.map_inj_left.mp h s ((available_mem _ _).mpr hs)

private theorem zip_maps {α β : Type} (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    ((xs.zip ys).map Prod.fst = xs) ∧ ((xs.zip ys).map Prod.snd = ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at h
      obtain ⟨h1,h2⟩ := ih ys h
      simp [h1,h2]

private theorem mem_zip_map {α β : Type} (f : α → β) (xs : List α) (x : α) (hx : x ∈ xs) :
    (x,f x) ∈ xs.zip (xs.map f) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · exact List.mem_cons_of_mem _ (ih hx)

noncomputable def pairs (es : List Entry) (rs : List S) : List (S × S) :=
    (es.map fun e => (e.input,e.output)) ++ (remainingInputs es).zip rs

theorem pairs_fst (es : List Entry) (rs : List S) (hr : rs ∈ completions es) :
    (pairs es rs).map Prod.fst = (es.map Entry.input) ++ remainingInputs es := by
  have h := (completion_mem es rs).mp hr
  simp [pairs,List.map_map,Function.comp_def,(zip_maps _ _ h.1.symm).1]

theorem pairs_snd (es : List Entry) (rs : List S) (hr : rs ∈ completions es) :
    (pairs es rs).map Prod.snd = (es.map Entry.output) ++ rs := by
  have h := (completion_mem es rs).mp hr
  simp [pairs,List.map_map,Function.comp_def,(zip_maps _ _ h.1.symm).2]

theorem pairs_fst_nodup (es : List Entry) (rs : List S) (hv : valid es) (hr : rs ∈ completions es) :
    ((pairs es rs).map Prod.fst).Nodup := by
  rw [pairs_fst es rs hr,List.nodup_append]
  refine ⟨hv.1,List.filter_sublist.nodup stateInputs_nodup,?_⟩
  intro a ha b hb e
  subst b
  exact (available_mem _ _).mp hb ha

theorem pairs_snd_nodup (es : List Entry) (rs : List S) (hv : valid es) (hr : rs ∈ completions es) :
    ((pairs es rs).map Prod.snd).Nodup := by
  rw [pairs_snd es rs hr,List.nodup_append]
  have h := (completion_mem _ _).mp hr
  refine ⟨hv.2,h.2.1,?_⟩
  intro a ha b hb e
  subst b
  exact (available_mem _ _).mp (h.2.2 hb) ha

theorem pairs_inputs_complete (es : List Entry) (rs : List S) (hr : rs ∈ completions es) (s : S) :
    s ∈ (pairs es rs).map Prod.fst := by
  rw [pairs_fst es rs hr,List.mem_append]
  by_cases h : s ∈ es.map Entry.input
  · exact Or.inl h
  · exact Or.inr ((available_mem _ _).mpr h)

noncomputable def decode (es : List Entry) (rs : List S) (hr : rs ∈ completions es) (x : S) : S :=
  (Classical.choose (List.mem_map.mp (pairs_inputs_complete es rs hr x))).2

theorem decode_pair (es : List Entry) (rs : List S) (hv : valid es) (hr : rs ∈ completions es)
    (p : S×S) (hp : p ∈ pairs es rs) :
    decode es rs hr p.1 = p.2 := by
  unfold decode
  let q := Classical.choose (List.mem_map.mp (pairs_inputs_complete es rs hr p.1))
  have hq := Classical.choose_spec (List.mem_map.mp (pairs_inputs_complete es rs hr p.1))
  have he : q = p := map_nodup_injective_on Prod.fst (pairs es rs) (pairs_fst_nodup es rs hv hr) hq.1 hp hq.2
  exact congrArg Prod.snd he

theorem decode_injective (es : List Entry) (rs : List S) (hv : valid es) (hr : rs ∈ completions es) :
    ∀ x y, decode es rs hr x = decode es rs hr y → x = y := by
  intro x y e
  let p := Classical.choose (List.mem_map.mp (pairs_inputs_complete es rs hr x))
  let q := Classical.choose (List.mem_map.mp (pairs_inputs_complete es rs hr y))
  have hp := Classical.choose_spec (List.mem_map.mp (pairs_inputs_complete es rs hr x))
  have hq := Classical.choose_spec (List.mem_map.mp (pairs_inputs_complete es rs hr y))
  have he : p = q := map_nodup_injective_on Prod.snd (pairs es rs) (pairs_snd_nodup es rs hv hr) hp.1 hq.1 e
  exact hp.2.symm.trans ((congrArg Prod.fst he).trans hq.2)

theorem decode_extends (es : List Entry) (rs : List S) (hv : valid es) (hr : rs ∈ completions es) :
    agrees (decode es rs hr) es := by
  intro e he
  exact decode_pair es rs hv hr (e.input,e.output)
    (List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩))

theorem decode_encodes (es : List Entry) (rs : List S) (hv : valid es) (hr : rs ∈ completions es) :
    encodeCompletion es (decode es rs hr) = rs := by
  have hlen := (completion_mem es rs).mp hr |>.1
  have h : ∀ p ∈ (remainingInputs es).zip rs, decode es rs hr p.1 = p.2 := by
    intro p hp
    exact decode_pair es rs hv hr p (List.mem_append_right _ hp)
  have hm : ((remainingInputs es).zip rs).map (fun p => decode es rs hr p.1) =
      ((remainingInputs es).zip rs).map Prod.snd := List.map_congr_left h
  change ((remainingInputs es).zip rs).map (decode es rs hr ∘ Prod.fst) = _ at hm
  rw [← List.map_map,(zip_maps _ _ hlen.symm).1,(zip_maps _ _ hlen.symm).2] at hm
  exact hm

/-- An injective self-map of this explicitly enumerated finite state
space is surjective, without any extra axiom about the permutation. -/
theorem state_injective_surjective (P : S → S) (hi : ∀ a b, P a = P b → a = b) :
    ∀ y, ∃ x, P x = y := by
  classical
  intro y
  by_cases h : ∃ x, P x = y
  · exact h
  · exfalso
    letI : DecidableEq S := fun a b => Classical.propDecidable (a = b)
    letI : BEq S := instBEqOfDecidableEq
    letI : LawfulBEq S := inferInstance
    have hm : (stateInputs.map P).Nodup :=
      List.Pairwise.map P (fun a b hab he => hab (hi a b he)) stateInputs_nodup
    have hs : stateInputs.map P ⊆ stateInputs.erase y := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact (stateInputs_nodup.mem_erase_iff).mpr
        ⟨fun eq => h ⟨x,eq⟩,stateInputs_complete _⟩
    have he := hm.length_le_of_subset hs
    rw [List.length_map,List.length_erase_of_mem (stateInputs_complete y),stateInputs_length] at he
    omega

/-- The actual 44-round state permutation is bijective. This is a
structural consequence of injectivity and the finite state space,
not a computational claim about the XOF. -/
theorem actual_permutation_bijective :
    (∀ a b : S, PheroHash.General.PH256.permutation a = PheroHash.General.PH256.permutation b → a = b) ∧
    (∀ y : S, ∃ x : S, PheroHash.General.PH256.permutation x = y) :=
  ⟨PheroHash.General.PH256.permutation_injective,
    state_injective_surjective PheroHash.General.PH256.permutation PheroHash.General.PH256.permutation_injective⟩

/-- Every code specifies a unique injective total state map extending
the partial transcript. This justifies counting the codes as full
permutation completions, not just abstract sample sequences. -/
theorem complete_unique (es : List Entry) (hv : valid es) (rs : List S)
    (hr : rs ∈ completions es) :
    ∃ P : S → S, (∀ x y, P x = P y → x = y) ∧ agrees P es ∧
      encodeCompletion es P = rs ∧
      ∀ Q : S → S, agrees Q es → encodeCompletion es Q = rs → Q = P := by
  refine ⟨decode es rs hr,decode_injective es rs hv hr,decode_extends es rs hv hr,
    decode_encodes es rs hv hr,?_⟩
  intro Q hQ henc
  exact encode_injective es Q _ hQ (decode_extends es rs hv hr)
    (henc.trans (decode_encodes es rs hv hr).symm)

/-- Every admissible next branch has the same number of total
permutation completions. This is the combinatorial justification for
uniform lazy choices, for both forward and inverse directions. -/
theorem branch_completions (policy : List S → Query) (hf : freshPolicy policy)
    (hist : List S) (hv : valid (replay policy hist)) (hn : hist.length < 2^1024)
    (x : S) (hx : x ∈ pool policy hist) :
    (completions (replay policy (x::hist))).length =
      falling (2^1024-hist.length-1) (2^1024-hist.length-1) := by
  rw [completions_count _ (valid_cons policy hf hist hv hn x hx),replay_length,List.length_cons]
  congr 1 <;> omega

/-- Each actual permutation completion takes exactly one branch for
a fresh query. The resulting partial transcript remains consistent
with it, and no different response can be consistent. -/
theorem consistent_branch (policy : List S → Query) (hf : freshPolicy policy)
    (hist : List S) (hv : valid (replay policy hist)) (hn : hist.length < 2^1024)
    (P : S → S) (hi : ∀ a b, P a = P b → a = b)
    (he : agrees P (replay policy hist)) :
    ∃ x, x ∈ pool policy hist ∧ agrees P (replay policy (x::hist)) ∧
      ∀ y, agrees P (replay policy (y::hist)) → y = x := by
  classical
  have hq := hf hist hn hv
  cases hdir : (policy hist).inverse
  · let x := P (policy hist).chosen
    have hresp : x ∉ responseSide (policy hist) (replay policy hist) := by
      simp only [responseSide,hdir,ite_false,Bool.false_eq_true]
      intro h
      obtain ⟨e,he',heq⟩ := List.mem_map.mp h
      have heq' : e.input = (policy hist).chosen := hi _ _ ((he e he').trans heq)
      apply hq
      simp only [querySide,hdir,Bool.false_eq_true,ite_false]
      exact List.mem_map.mpr ⟨e,he',heq'⟩
    refine ⟨x,?_,?_,?_⟩
    · simp only [pool,ite_eq_left hv]
      exact (available_mem _ _).mpr hresp
    · intro e hm
      rw [replay] at hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp [Query.entry,hdir,x]
      · exact he e hm
    · intro y hy
      have h := hy ((policy hist).entry y) (by simp [replay])
      simpa [Query.entry,hdir,x] using h.symm
  · obtain ⟨x,hx⟩ := state_injective_surjective P hi (policy hist).chosen
    have hresp : x ∉ responseSide (policy hist) (replay policy hist) := by
      simp only [responseSide,hdir,ite_true]
      intro h
      obtain ⟨e,he',heq⟩ := List.mem_map.mp h
      have heq' : e.output = (policy hist).chosen := (he e he').symm.trans ((congrArg P heq).trans hx)
      apply hq
      simp only [querySide,hdir,ite_true]
      exact List.mem_map.mpr ⟨e,he',heq'⟩
    refine ⟨x,?_,?_,?_⟩
    · simp only [pool,ite_eq_left hv]
      exact (available_mem _ _).mpr hresp
    · intro e hm
      rw [replay] at hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simpa [Query.entry,hdir] using hx
      · exact he e hm
    · intro y hy
      have h := hy ((policy hist).entry y) (by simp [replay])
      have h' : P y = (policy hist).chosen := by simpa [Query.entry,hdir] using h
      exact hi _ _ (h'.trans hx.symm)

end PheroHash.Security.PH256Completions
