import PheroHash.Bijection

/-!
# Two facts about the sponge of PH-32.unconfirmed

These hold for the sponge construction whatever the permutation is; from
the permutation they use only that it is a bijection (`Bijection.lean`).

**Padding is one-to-one** (`pad_injective`): two different messages never
have the same padded form. `unpad` undoes `pad`.

**A collision of full states needs a collision in the capacity part**
(`absorb_collision`). The state has a rate part (rows 0 to 3, where
message blocks are XORed in) and a capacity part (rows 4 to 7, which no
message touches). Take two different lists of 8-byte blocks that leave the
sponge in the same state. Then, at some earlier point of the two runs,
one of two things happened:

* an *inner collision*: the two runs were in different states with the
  same capacity part; or
* a *return to the start*: one run, after at least one block, was in the
  state the sponge starts in.

So to make two messages collide in the full state, an attacker must make
one of these two events happen. For a permutation with no structure the
first takes about `2 ^ 32` tries (a birthday collision on the 64 bits of
capacity) and the second about `2 ^ 128`. That estimate is the usual
sponge argument; it is not a Lean theorem, and nothing here says the
permutation of PH-32.unconfirmed has no structure.
-/

namespace PheroHash.Sponge

open PheroHash

/-! ## The general argument -/

section General

variable {α β γ : Type}

/-- The state after absorbing the blocks `l`, most recent block first. -/
def runR (step : α → β → α) (s0 : α) : List β → α
  | [] => s0
  | b :: rest => step (runR step s0 rest) b

/-- Two different lists of blocks that end in the same state: earlier in
the two runs there was an inner collision or a return to the start.
`Q` and `Q'` are the blocks absorbed up to that point. -/
theorem collision (step : α → β → α) (cap : α → γ) (W : β → Prop) (s0 : α)
    (hstep : ∀ s s' b b', W b → W b' → step s b = step s' b' →
      cap s = cap s' ∧ (s = s' → b = b')) :
    ∀ l l' : List β, (∀ b, b ∈ l → W b) → (∀ b, b ∈ l' → W b) → l ≠ l' →
      runR step s0 l = runR step s0 l' →
      ∃ T T' Q Q', l = T ++ Q ∧ l' = T' ++ Q' ∧ Q ≠ Q' ∧
        ((runR step s0 Q ≠ runR step s0 Q' ∧ cap (runR step s0 Q) = cap (runR step s0 Q')) ∨
         (runR step s0 Q = s0 ∧ Q ≠ [] ∧ Q' = []) ∨
         (runR step s0 Q' = s0 ∧ Q' ≠ [] ∧ Q = [])) := by
  intro l
  induction l with
  | nil =>
    intro l' _ _ hne heq
    refine ⟨[], [], [], l', rfl, rfl, hne, Or.inr (Or.inr ⟨heq.symm, ?_, rfl⟩)⟩
    intro h; exact hne h.symm
  | cons b r ih =>
    intro l' hw hw' hne heq
    cases l' with
    | nil =>
      exact ⟨[], [], b :: r, [], rfl, rfl, hne, Or.inr (Or.inl ⟨heq, by simp, rfl⟩)⟩
    | cons b' r' =>
      have hb := hw b (List.mem_cons_self)
      have hb' := hw' b' (List.mem_cons_self)
      have k := hstep _ _ b b' hb hb' heq
      by_cases hs : runR step s0 r = runR step s0 r'
      · have eb := k.2 hs
        have hr : r ≠ r' := by
          intro h; apply hne; rw [eb, h]
        obtain ⟨T, T', Q, Q', e1, e2, hq, hc⟩ :=
          ih r' (fun x hx => hw x (List.mem_cons_of_mem _ hx))
            (fun x hx => hw' x (List.mem_cons_of_mem _ hx)) hr hs
        exact ⟨b :: T, b' :: T', Q, Q', by rw [e1]; rfl, by rw [e2]; rfl, hq, hc⟩
      · refine ⟨[b], [b'], r, r', rfl, rfl, ?_, Or.inl ⟨hs, k.1⟩⟩
        intro h; apply hs; rw [h]

end General

/-! ## Padding -/

/-- Undo `pad`: drop the final byte; if it was `0x80`, also drop the zeros
before it and the domain byte before them. -/
def unpad (p : List UInt8) : List UInt8 :=
  match p.reverse with
  | [] => []
  | last :: rest =>
    if last = 0x80 then ((rest.dropWhile fun b => b == 0).drop 1).reverse else rest.reverse

/-- `unpad` undoes the padding of the hash. -/
theorem unpad_pad (m : List UInt8) : unpad (pad domainXof m) = m := by
  unfold pad
  by_cases h : rate - m.length % rate = 1
  · simp [h, unpad, domainXof]
  · simp only [h, ite_false, unpad, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.reverse_replicate, List.cons_append]
    simp [domainXof]

/-- **Padding is one-to-one.** -/
theorem pad_injective (m m' : List UInt8) (h : pad domainXof m = pad domainXof m') : m = m' := by
  rw [← unpad_pad m, ← unpad_pad m', h]

theorem pad_length (m : List UInt8) : (pad domainXof m).length % 8 = 0 := by
  unfold pad
  by_cases h : rate - m.length % rate = 1
  · simp only [h, ite_true, List.length_append, List.length_cons, List.length_nil]
    simp only [rate] at h
    omega
  · simp only [h, ite_false, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    simp only [rate] at h ⊢
    omega

/-! ## The sponge of the hash -/

/-- The state the sponge starts in. -/
def start : State := Vector.replicate 8 0#16

/-- The capacity part: rows 4 to 7. -/
def capacity (s : State) : Word × Word × Word × Word := (s.get 4, s.get 5, s.get 6, s.get 7)

/-- Absorbing one block. -/
def absorb1 (s : State) (b : List UInt8) : State := permute (xorBlock s b)

/-- Absorbing a list of blocks, in order. -/
def absorbB (s : State) (bs : List (List UInt8)) : State := bs.foldl absorb1 s

theorem all_u8 (p : UInt8 → Bool)
    (h : (List.range 256).all (fun n => p (UInt8.ofNat n)) = true) (x : UInt8) : p x = true := by
  have k := List.all_eq_true.mp h x.toNat (List.mem_range.mpr x.toNat_lt)
  simpa using k

/-- Two bytes can be read back out of the word they make. -/
theorem word_inj (x y x' y' : UInt8) (h : wordOfBytes [x, y] = wordOfBytes [x', y']) :
    x = x' ∧ y = y' := by
  have k : ∀ x y : UInt8, bytesOfWord (wordOfBytes [x, y]) = [x, y] := by
    intro x y
    have h1 := all_u8 (fun x => (List.range 256).all fun n =>
      bytesOfWord (wordOfBytes [x, UInt8.ofNat n]) == [x, UInt8.ofNat n]) (by native_decide) x
    have h2 := all_u8 (fun y => bytesOfWord (wordOfBytes [x, y]) == [x, y]) h1 y
    simpa using h2
  have e := congrArg bytesOfWord h
  rw [k, k] at e
  simpa using e

theorem xor_cancel (a w w' : Word) (h : a ^^^ w = a ^^^ w') : w = w' := by bv_decide

/-- One block: equal states after it mean equal capacity parts before it,
and if the whole states before it were equal, equal blocks. -/
theorem absorb1_step (s s' : State) (b b' : List UInt8) (hb : b.length = 8) (hb' : b'.length = 8)
    (h : absorb1 s b = absorb1 s' b') :
    capacity s = capacity s' ∧ (s = s' → b = b') := by
  have e := permute_injective _ _ h
  have g : ∀ i : Fin 8, (xorBlock s b).get i = (xorBlock s' b').get i := fun i => by rw [e]
  simp only [xorBlock, get_ofFn] at g
  constructor
  · have g4 : s.get 4 = s'.get 4 := by
      have q := g 4
      rw [ite_eq_right (by decide), ite_eq_right (by decide)] at q
      exact q
    have g5 : s.get 5 = s'.get 5 := by
      have q := g 5
      rw [ite_eq_right (by decide), ite_eq_right (by decide)] at q
      exact q
    have g6 : s.get 6 = s'.get 6 := by
      have q := g 6
      rw [ite_eq_right (by decide), ite_eq_right (by decide)] at q
      exact q
    have g7 : s.get 7 = s'.get 7 := by
      have q := g 7
      rw [ite_eq_right (by decide), ite_eq_right (by decide)] at q
      exact q
    simp [capacity, g4, g5, g6, g7]
  · intro hs
    subst hs
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, t⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hb
    rcases b' with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | ⟨c8, t'⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hb'
    have q0 := g 0
    rw [ite_eq_left (by decide), ite_eq_left (by decide)] at q0
    have e0 : wordOfBytes [b0, b1] = wordOfBytes [c0, c1] := xor_cancel _ _ _ q0
    have w0 := word_inj _ _ _ _ e0
    have q1 := g 1
    rw [ite_eq_left (by decide), ite_eq_left (by decide)] at q1
    have e1 : wordOfBytes [b2, b3] = wordOfBytes [c2, c3] := xor_cancel _ _ _ q1
    have w1 := word_inj _ _ _ _ e1
    have q2 := g 2
    rw [ite_eq_left (by decide), ite_eq_left (by decide)] at q2
    have e2 : wordOfBytes [b4, b5] = wordOfBytes [c4, c5] := xor_cancel _ _ _ q2
    have w2 := word_inj _ _ _ _ e2
    have q3 := g 3
    rw [ite_eq_left (by decide), ite_eq_left (by decide)] at q3
    have e3 : wordOfBytes [b6, b7] = wordOfBytes [c6, c7] := xor_cancel _ _ _ q3
    have w3 := word_inj _ _ _ _ e3
    simp [w0.1, w0.2, w1.1, w1.2, w2.1, w2.2, w3.1, w3.2]

theorem rev_inj {α : Type} (a b : List α) (h : a.reverse = b.reverse) : a = b := by
  have k := congrArg List.reverse h
  simpa using k

theorem runR_eq (s : State) (bs : List (List UInt8)) :
    runR absorb1 s bs.reverse = absorbB s bs := by
  have gen : ∀ l : List (List UInt8), runR absorb1 s l = l.foldr (fun b t => absorb1 t b) s := by
    intro l
    induction l with
    | nil => rfl
    | cons b r ih => simp [runR, ih]
  rw [gen, List.foldr_reverse]
  rfl

/-- **A collision of full states needs a collision in the capacity part.**
Two different lists of 8-byte blocks that leave the sponge in the same
state: after the blocks `Q` of the one and `Q'` of the other (the first
blocks of each list) there was an inner collision (different states, same
capacity part) or one run was back in the starting state. -/
theorem absorb_collision (bs bs' : List (List UInt8))
    (hw : ∀ b, b ∈ bs → b.length = 8) (hw' : ∀ b, b ∈ bs' → b.length = 8) (hne : bs ≠ bs')
    (h : absorbB start bs = absorbB start bs') :
    ∃ Q T Q' T', bs = Q ++ T ∧ bs' = Q' ++ T' ∧ Q ≠ Q' ∧
      ((absorbB start Q ≠ absorbB start Q' ∧
          capacity (absorbB start Q) = capacity (absorbB start Q')) ∨
       (absorbB start Q = start ∧ Q ≠ [] ∧ Q' = []) ∨
       (absorbB start Q' = start ∧ Q' ≠ [] ∧ Q = [])) := by
  have hr : bs.reverse ≠ bs'.reverse := fun e => hne (rev_inj _ _ e)
  rw [← runR_eq, ← runR_eq] at h
  obtain ⟨T, T', Q, Q', e1, e2, hq, hc⟩ :=
    collision absorb1 capacity (fun b => b.length = 8) start
      (fun s s' b b' hb hb' hh => absorb1_step s s' b b' hb hb' hh)
      bs.reverse bs'.reverse (fun b hb => hw b (List.mem_reverse.mp hb))
      (fun b hb => hw' b (List.mem_reverse.mp hb)) hr h
  have f1 : bs = Q.reverse ++ T.reverse := by
    rw [← List.reverse_append, ← e1, List.reverse_reverse]
  have f2 : bs' = Q'.reverse ++ T'.reverse := by
    rw [← List.reverse_append, ← e2, List.reverse_reverse]
  have q1 : runR absorb1 start Q = absorbB start Q.reverse := by
    rw [← runR_eq, List.reverse_reverse]
  have q2 : runR absorb1 start Q' = absorbB start Q'.reverse := by
    rw [← runR_eq, List.reverse_reverse]
  rw [q1, q2] at hc
  refine ⟨Q.reverse, T.reverse, Q'.reverse, T'.reverse, f1, f2,
    fun e => hq (rev_inj _ _ e), ?_⟩
  simpa using hc

/-! ## The hash's own absorbing -/

/-- A padded message cut into 8-byte blocks, as `absorb` reads it. -/
def chunks : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, l => l.take rate :: chunks fuel (l.drop rate)

theorem absorb_chunks : ∀ (fuel : Nat) (s : State) (l : List UInt8),
    absorb fuel s l = absorbB s (chunks fuel l) := by
  intro fuel
  induction fuel with
  | zero => intro s l; rfl
  | succ f ih =>
    intro s l
    cases l with
    | nil => rfl
    | cons x t =>
      simp only [absorb, chunks, absorbB, List.foldl_cons]
      exact ih _ _

theorem chunks_flatten : ∀ (fuel : Nat) (l : List UInt8), l.length ≤ fuel →
    (chunks fuel l).flatten = l := by
  intro fuel
  induction fuel with
  | zero => intro l h; cases l with
    | nil => rfl
    | cons x t => simp at h
  | succ f ih =>
    intro l h
    cases l with
    | nil => rfl
    | cons x t =>
      simp only [chunks, List.flatten_cons]
      rw [ih _ (by simp [rate] at h ⊢; omega)]
      exact List.take_append_drop _ _

theorem chunks_length : ∀ (fuel : Nat) (l : List UInt8), l.length % 8 = 0 →
    ∀ b, b ∈ chunks fuel l → b.length = 8 := by
  intro fuel
  induction fuel with
  | zero => intro l _ b hb; simp [chunks] at hb
  | succ f ih =>
    intro l h b hb
    cases l with
    | nil => simp [chunks] at hb
    | cons x t =>
      simp only [chunks, List.mem_cons] at hb
      have len : (x :: t).length ≥ 8 := by simp at h ⊢; omega
      rcases hb with hb | hb
      · rw [hb]; simp [rate]; simp at len; omega
      · exact ih _ (by simp [rate] at h ⊢; omega) b hb

/-- The state of the sponge after absorbing the message `m`, as the hash
does it. -/
def absorbed (m : List UInt8) : State :=
  absorb (pad domainXof m).length start (pad domainXof m)

/-- The output of the hash is squeezed from that state. -/
theorem xof_absorbed (m : List UInt8) (len : Nat) :
    xof m len = (squeeze ((len + rate - 1) / rate) (absorbed m)).take len := rfl

/-- **Two different messages with the same state after absorbing**: among
their padded blocks there was an inner collision or a return to the
start. -/
theorem message_collision (m m' : List UInt8) (hne : m ≠ m') (h : absorbed m = absorbed m') :
    ∃ Q T Q' T',
      chunks (pad domainXof m).length (pad domainXof m) = Q ++ T ∧
      chunks (pad domainXof m').length (pad domainXof m') = Q' ++ T' ∧ Q ≠ Q' ∧
      ((absorbB start Q ≠ absorbB start Q' ∧
          capacity (absorbB start Q) = capacity (absorbB start Q')) ∨
       (absorbB start Q = start ∧ Q ≠ [] ∧ Q' = []) ∨
       (absorbB start Q' = start ∧ Q' ≠ [] ∧ Q = [])) := by
  unfold absorbed at h
  rw [absorb_chunks, absorb_chunks] at h
  apply absorb_collision _ _ (chunks_length _ _ (pad_length m)) (chunks_length _ _ (pad_length m'))
    _ h
  intro e
  apply hne
  apply pad_injective
  rw [← chunks_flatten _ (pad domainXof m) (Nat.le_refl _),
    ← chunks_flatten _ (pad domainXof m') (Nat.le_refl _), e]

end PheroHash.Sponge
