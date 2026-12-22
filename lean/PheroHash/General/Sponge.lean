import Std.Tactic.BVDecide

/-!
# PheroHash at any size: the sponge

The sponge facts of `PheroHash.Sponge`, for any rate, any domain byte
and any state, permutation and way of adding a block:

* padding is one-to-one (`pad_injective`) for any rate and any nonzero
  domain byte, and fills whole blocks (`pad_length`);
* if the permutation is injective, adding a block leaves the capacity
  part alone and is one-to-one in the block, then two different messages
  that leave the sponge in the same state had, earlier, an inner
  collision (different states with the same capacity part) or a return
  to the starting state (`message_collision`).

`PheroHash.General.PH32` applies this to PH-32.unconfirmed.
-/

namespace PheroHash.General.Sponge

/-! ## Inner collisions, for any state and step -/

section Collision

variable {α β γ : Type}

/-- The state after absorbing the blocks `l`, most recent block first. -/
def runR (step : α → β → α) (s0 : α) : List β → α
  | [] => s0
  | b :: rest => step (runR step s0 rest) b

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

end Collision

/-! ## Padding, for any rate -/

/-- SHAKE-style padding to a multiple of `rate` bytes: the domain byte,
zeros, and a final `0x80` bit. -/
def pad (rate : Nat) (domain : UInt8) (m : List UInt8) : List UInt8 :=
  let q := rate - m.length % rate
  if q = 1 then m ++ [domain ^^^ 0x80]
  else m ++ [domain] ++ List.replicate (q - 2) 0 ++ [0x80]

def unpad (p : List UInt8) : List UInt8 :=
  match p.reverse with
  | [] => []
  | last :: rest =>
    if last = 0x80 then ((rest.dropWhile fun b => b == 0).drop 1).reverse else rest.reverse

theorem xor80_ne (d : UInt8) (hd : d ≠ 0) : d ^^^ 0x80 ≠ 0x80 := by
  intro h; apply hd
  have k : d.toBitVec ^^^ 0x80#8 = 0x80#8 := by
    have := congrArg UInt8.toBitVec h; simpa using this
  apply UInt8.toBitVec_inj.mp
  have : d.toBitVec = 0#8 := by bv_decide
  simpa using this

theorem dropWhile_zeros (k : Nat) (d : UInt8) (hd : d ≠ 0) (l : List UInt8) :
    (List.replicate k 0 ++ d :: l).dropWhile (fun b => b == 0) = d :: l := by
  induction k with
  | zero => simp [hd]
  | succ k ih => simp only [List.replicate_succ, List.cons_append, List.dropWhile]; simpa using ih

/-- `unpad` undoes the padding, for any rate and any nonzero domain byte. -/
theorem unpad_pad (rate : Nat) (domain : UInt8) (hd : domain ≠ 0) (m : List UInt8) :
    unpad (pad rate domain m) = m := by
  unfold pad
  by_cases h : rate - m.length % rate = 1
  · simp only [h, ite_true, unpad, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    simp [xor80_ne domain hd]
  · simp only [h, ite_false, unpad, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.reverse_replicate, List.cons_append, List.append_assoc]
    simp only [ite_true]
    rw [dropWhile_zeros _ _ hd]
    simp

/-- **Padding is one-to-one**, for any rate and any nonzero domain byte. -/
theorem pad_injective (rate : Nat) (domain : UInt8) (hd : domain ≠ 0) (m m' : List UInt8)
    (h : pad rate domain m = pad rate domain m') : m = m' := by
  rw [← unpad_pad rate domain hd m, ← unpad_pad rate domain hd m', h]

/-- Padding fills whole blocks. -/
theorem pad_length (rate : Nat) (hr : 0 < rate) (domain : UInt8) (m : List UInt8) :
    (pad rate domain m).length % rate = 0 := by
  have dm := Nat.div_add_mod m.length rate
  have lt := Nat.mod_lt m.length hr
  unfold pad
  by_cases h : rate - m.length % rate = 1
  · have e : (m ++ [domain ^^^ 0x80]).length = rate * (m.length / rate + 1) := by
      simp only [List.length_append, List.length_cons, List.length_nil]; rw [Nat.mul_succ]; omega
    simp only [h, ite_true]; rw [e, Nat.mul_mod_right]
  · have e : (m ++ [domain] ++ List.replicate (rate - m.length % rate - 2) 0 ++ [0x80]).length
        = rate * (m.length / rate + 1) := by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
      rw [Nat.mul_succ]; omega
    simp only [h, ite_false]; rw [e, Nat.mul_mod_right]

/-! ## Absorbing, for any state -/

section Absorb

variable {σ γ : Type} (P : σ → σ) (xorBlock : σ → List UInt8 → σ) (cap : σ → γ) (rate : Nat)

def absorb1 (s : σ) (b : List UInt8) : σ := P (xorBlock s b)

def absorbB (s : σ) (bs : List (List UInt8)) : σ := bs.foldl (absorb1 P xorBlock) s

/-- The hash's absorbing of a padded message, one block per call. -/
def absorb : Nat → σ → List UInt8 → σ
  | 0, s, _ => s
  | _ + 1, s, [] => s
  | fuel + 1, s, l => absorb fuel (P (xorBlock s (l.take rate))) (l.drop rate)

def chunks : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, l => l.take rate :: chunks fuel (l.drop rate)

/-- The state after absorbing the message `m`, from `s0`. -/
def absorbed (domain : UInt8) (s0 : σ) (m : List UInt8) : σ :=
  absorb P xorBlock rate (pad rate domain m).length s0 (pad rate domain m)

/-- What the sponge needs from its parts. -/
structure Parts : Prop where
  perm : ∀ s t, P s = P t → s = t
  cap : ∀ s b, b.length = rate → cap (xorBlock s b) = cap s
  block : ∀ s b b', b.length = rate → b'.length = rate → xorBlock s b = xorBlock s b' → b = b'

variable {P xorBlock cap rate}

theorem absorb1_step (hp : Parts P xorBlock cap rate) (s s' : σ) (b b' : List UInt8)
    (hb : b.length = rate) (hb' : b'.length = rate) (h : absorb1 P xorBlock s b = absorb1 P xorBlock s' b') :
    cap s = cap s' ∧ (s = s' → b = b') := by
  have e := hp.perm _ _ h
  refine ⟨?_, fun hs => ?_⟩
  · rw [← hp.cap s b hb, ← hp.cap s' b' hb', e]
  · subst hs; exact hp.block s b b' hb hb' e

theorem runR_eq (s : σ) (bs : List (List UInt8)) :
    runR (absorb1 P xorBlock) s bs.reverse = absorbB P xorBlock s bs := by
  have gen : ∀ l : List (List UInt8),
      runR (absorb1 P xorBlock) s l = l.foldr (fun b t => absorb1 P xorBlock t b) s := by
    intro l
    induction l with
    | nil => rfl
    | cons b r ih => simp [runR, ih]
  rw [gen, List.foldr_reverse]
  rfl

theorem rev_inj {α : Type} (a b : List α) (h : a.reverse = b.reverse) : a = b := by
  have k := congrArg List.reverse h
  simpa using k

/-- **A collision of full states needs a collision in the capacity
part**, for any sponge whose parts meet `Parts`. -/
theorem absorb_collision (hp : Parts P xorBlock cap rate) (s0 : σ) (bs bs' : List (List UInt8))
    (hw : ∀ b, b ∈ bs → b.length = rate) (hw' : ∀ b, b ∈ bs' → b.length = rate) (hne : bs ≠ bs')
    (h : absorbB P xorBlock s0 bs = absorbB P xorBlock s0 bs') :
    ∃ Q T Q' T', bs = Q ++ T ∧ bs' = Q' ++ T' ∧ Q ≠ Q' ∧
      ((absorbB P xorBlock s0 Q ≠ absorbB P xorBlock s0 Q' ∧
          cap (absorbB P xorBlock s0 Q) = cap (absorbB P xorBlock s0 Q')) ∨
       (absorbB P xorBlock s0 Q = s0 ∧ Q ≠ [] ∧ Q' = []) ∨
       (absorbB P xorBlock s0 Q' = s0 ∧ Q' ≠ [] ∧ Q = [])) := by
  have hr : bs.reverse ≠ bs'.reverse := fun e => hne (rev_inj _ _ e)
  rw [← runR_eq, ← runR_eq] at h
  obtain ⟨T, T', Q, Q', e1, e2, hq, hc⟩ :=
    collision (absorb1 P xorBlock) cap (fun b => b.length = rate) s0
      (fun s s' b b' hb hb' hh => absorb1_step hp s s' b b' hb hb' hh)
      bs.reverse bs'.reverse (fun b hb => hw b (List.mem_reverse.mp hb))
      (fun b hb => hw' b (List.mem_reverse.mp hb)) hr h
  have f1 : bs = Q.reverse ++ T.reverse := by
    rw [← List.reverse_append, ← e1, List.reverse_reverse]
  have f2 : bs' = Q'.reverse ++ T'.reverse := by
    rw [← List.reverse_append, ← e2, List.reverse_reverse]
  have q1 : runR (absorb1 P xorBlock) s0 Q = absorbB P xorBlock s0 Q.reverse := by
    rw [← runR_eq, List.reverse_reverse]
  have q2 : runR (absorb1 P xorBlock) s0 Q' = absorbB P xorBlock s0 Q'.reverse := by
    rw [← runR_eq, List.reverse_reverse]
  rw [q1, q2] at hc
  refine ⟨Q.reverse, T.reverse, Q'.reverse, T'.reverse, f1, f2,
    fun e => hq (rev_inj _ _ e), ?_⟩
  simpa using hc

theorem absorb_chunks : ∀ (fuel : Nat) (s : σ) (l : List UInt8),
    absorb P xorBlock rate fuel s l = absorbB P xorBlock s (chunks rate fuel l) := by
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

theorem chunks_flatten (hr : 0 < rate) : ∀ (fuel : Nat) (l : List UInt8), l.length ≤ fuel →
    (chunks rate fuel l).flatten = l := by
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
      rw [ih _ (by simp at h ⊢; omega)]
      exact List.take_append_drop _ _

theorem chunks_length : ∀ (fuel : Nat) (l : List UInt8), l.length % rate = 0 →
    ∀ b, b ∈ chunks rate fuel l → b.length = rate := by
  intro fuel
  induction fuel with
  | zero => intro l _ b hb; simp [chunks] at hb
  | succ f ih =>
    intro l h b hb
    cases l with
    | nil => simp [chunks] at hb
    | cons x t =>
      simp only [chunks, List.mem_cons] at hb
      have len : (x :: t).length ≥ rate := by
        apply Classical.byContradiction; intro q
        rw [Nat.mod_eq_of_lt (by omega)] at h; simp at h
      rcases hb with hb | hb
      · rw [hb, List.length_take]; omega
      · apply ih _ _ b hb
        rw [List.length_drop, ← Nat.mod_eq_sub_mod len]; exact h

/-- **Two different messages with the same state after absorbing**: among
their padded blocks there was an inner collision or a return to the
start. For any rate, nonzero domain byte and sponge meeting `Parts`. -/
theorem message_collision (hp : Parts P xorBlock cap rate) (hr : 0 < rate) (domain : UInt8)
    (hd : domain ≠ 0) (s0 : σ) (m m' : List UInt8) (hne : m ≠ m')
    (h : absorbed P xorBlock rate domain s0 m = absorbed P xorBlock rate domain s0 m') :
    ∃ Q T Q' T',
      chunks rate (pad rate domain m).length (pad rate domain m) = Q ++ T ∧
      chunks rate (pad rate domain m').length (pad rate domain m') = Q' ++ T' ∧ Q ≠ Q' ∧
      ((absorbB P xorBlock s0 Q ≠ absorbB P xorBlock s0 Q' ∧
          cap (absorbB P xorBlock s0 Q) = cap (absorbB P xorBlock s0 Q')) ∨
       (absorbB P xorBlock s0 Q = s0 ∧ Q ≠ [] ∧ Q' = []) ∨
       (absorbB P xorBlock s0 Q' = s0 ∧ Q' ≠ [] ∧ Q = [])) := by
  unfold absorbed at h
  rw [absorb_chunks, absorb_chunks] at h
  apply absorb_collision hp s0 _ _ (chunks_length _ _ (pad_length rate hr domain m))
    (chunks_length _ _ (pad_length rate hr domain m')) _ h
  intro e
  apply hne
  apply pad_injective rate domain hd
  rw [← chunks_flatten hr _ (pad rate domain m) (Nat.le_refl _),
    ← chunks_flatten hr _ (pad rate domain m') (Nat.le_refl _), e]

end Absorb

end PheroHash.General.Sponge
