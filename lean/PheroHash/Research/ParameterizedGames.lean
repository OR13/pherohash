import PheroHash.Research.ParameterizedTree

/-! Exact success-count reductions for arbitrary-length byte messages.
Randomness is over independently uniform public matrices and, when
needed, an independent uniform fixed-length challenge message.
The hardness of SIS and numerical parameter security remain assumptions. -/
namespace PheroHash.Research.ParameterizedGames
open ParameterizedSIS ParameterizedTree
open PheroHash.Security.PH256SecurityScope
open PheroHash.Security.PH256React
open PheroHash.Security.LocalCounts

abbrev ByteFinder (n k q : Nat) :=
  Matrix n (k*1024) q → Option (List UInt8 × List UInt8)

/-- Input parameters packaged so every game uses the same full digest
and canonical message framing. -/
structure Params (n k q : Nat) where
  qpos : q > 0
  w : Nat
  kpos : k > 0
  fits : 1+2*(n*w) ≤ k*1024
  qbits : q ≤ 2^w

def Params.hash (p : Params n k q) (A : Matrix n (k*1024) q) (x : List UInt8) : Digest n q :=
  hashBytes A p.qpos p.w p.kpos p.fits p.qbits x

def Params.lift (p : Params n k q) (find : ByteFinder n k q) :
    RelationFinder n (k*1024) q := fun A =>
  (find A).bind (fun (a,b) => liftBytePair A p.qpos p.w p.kpos p.fits p.qbits a b)

noncomputable def byteWin (p : Params n k q) (find : ByteFinder n k q)
    (A : Matrix n (k*1024) q) : Bool := by
  classical
  exact match find A with
    | none => false
    | some (a,b) => decide (a ≠ b ∧ p.hash A a = p.hash A b)

theorem byte_lift_success (p : Params n k q) (find : ByteFinder n k q)
    (A : Matrix n (k*1024) q) (h : byteWin p find A = true) :
    relationWin (p.lift find) A = true := by
  classical
  cases hf : find A with
  | none => simp [byteWin,hf] at h
  | some pair =>
    rcases pair with ⟨a,b⟩
    simp only [byteWin,hf,decide_eq_true_eq] at h
    obtain ⟨z,hz,hv⟩ := liftBytePair_complete A p.qpos p.w p.kpos p.fits p.qbits a b h.1 h.2
    simp [relationWin,Params.lift,hf,hz,hv]

/-- Equal-size sampling distributions; every byte-message collision
success gives a relation success for the very same matrix. -/
theorem bytes_uniform_reduction (p : Params n k q) (find : ByteFinder n k q) :
    (matrices n (k*1024) q).countP (byteWin p find) ≤
      (matrices n (k*1024) q).countP (relationWin (p.lift find)) :=
  PheroHash.Security.PH256Cut.countP_mono _ _ _ (fun A _ => byte_lift_success p find A)

theorem bytes_seeded_reduction (p : Params n k q) (seeds : List (ByteFinder n k q)) :
    (seeds.map (fun f => (matrices n (k*1024) q).countP (byteWin p f))).sum ≤
      (seeds.map (fun f => (matrices n (k*1024) q).countP (relationWin (p.lift f)))).sum :=
  PheroHash.Security.PH256Cut.sum_map_le _ _ _ (fun f _ => bytes_uniform_reduction p f)

/-! Preimage of a hash of a uniformly sampled input, not a uniform or
adversarially supplied digest. A preimage finder either returns the
original hidden input or yields a collision. The original-input case
is bounded information-theoretically by the range cardinality. -/

noncomputable def originalFound {α β : Type} (F : α → β) (invert : β → α) (x : α) : Bool := by
  classical
  exact decide (invert (F x) = x)

noncomputable def inversionWin {α β : Type} (F : α → β) (invert : β → α) (x : α) : Bool := by
  classical
  exact decide (F (invert (F x)) = F x)

noncomputable def inversionCollision {α β : Type} (F : α → β) (invert : β → α) (x : α) : Bool := by
  classical
  exact decide (invert (F x) ≠ x ∧ F (invert (F x)) = F x)

theorem original_bound {α β : Type} (F : α → β) (invert : β → α)
    (population : List α) (range : List β) (hnd : population.Nodup)
    (hcover : ∀ x ∈ population, F x ∈ range) :
    population.countP (originalFound F invert) ≤ range.length := by
  classical
  let xs := population.filter (originalFound F invert)
  have hx : xs.Nodup := List.Pairwise.filter _ hnd
  have hr : ∀ x ∈ xs, invert (F x) = x := by
    intro x hx'
    exact of_decide_eq_true ((List.mem_filter.mp hx').2)
  have hm : (xs.map F).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply hx.imp_of_mem
    intro a b ha hb hne he
    apply hne
    rw [← hr a ha,← hr b hb]
    exact congrArg invert he
  have hs : xs.map F ⊆ range := by
    intro y hy
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hy
    exact hcover x (List.mem_filter.mp hx').1
  have h := hm.length_le_of_subset hs
  rw [List.length_map] at h
  simpa only [xs,List.countP_eq_length_filter] using h

theorem inversion_partition_bound {α β : Type} (F : α → β) (invert : β → α)
    (population : List α) (range : List β) (hnd : population.Nodup)
    (hcover : ∀ x ∈ population, F x ∈ range) :
    population.countP (inversionWin F invert) ≤
      range.length + population.countP (inversionCollision F invert) := by
  classical
  apply Nat.le_trans (PheroHash.Security.PH256Cut.countP_mono _ _
    (fun x => originalFound F invert x || inversionCollision F invert x) ?_)
    (Nat.le_trans (PheroHash.Security.PH256Transcript.countP_or_le _ _ _)
      (Nat.add_le_add_right (original_bound F invert population range hnd hcover) _))
  intro x _ h
  have he : F (invert (F x)) = F x := of_decide_eq_true h
  by_cases e : invert (F x) = x <;> simp [originalFound,inversionCollision,e,he]

/-- A hypothetical successful inverter on a sampled message produces
the collision pair (unless it returned the original input); use
the established byte-message reduction to transform that pair. -/
def preimageLift (p : Params n k q) (inv : Matrix n (k*1024) q → Digest n q → List UInt8)
    (challenge : List UInt8) : RelationFinder n (k*1024) q :=
  p.lift (fun A => some (inv A (p.hash A challenge),challenge))

theorem preimage_lift_success (p : Params n k q)
    (inv : Matrix n (k*1024) q → Digest n q → List UInt8)
    (A : Matrix n (k*1024) q) (x : List UInt8)
    (h : inversionCollision (p.hash A) (inv A) x = true) :
    relationWin (preimageLift p inv x) A = true := by
  classical
  simp only [inversionCollision,decide_eq_true_eq] at h
  have he := h
  apply byte_lift_success p (fun B => some (inv B (p.hash B x),x)) A
  simp [byteWin,he]

/-- Per-key inversion bound for a uniform L-byte original message.
The original-guessing term is q^n / 256^L. The other term counts
successful relation witnesses. This does not cover uniform targets
unless a separate output-distribution theorem is available. -/
theorem random_message_preimage (p : Params n k q)
    (inv : Matrix n (k*1024) q → Digest n q → List UInt8)
    (A : Matrix n (k*1024) q) (L : Nat) :
    (messages L).countP (inversionWin (p.hash A) (inv A)) ≤
      q^n + (messages L).countP (fun x => relationWin (preimageLift p inv x) A) := by
  have h := inversion_partition_bound (p.hash A) (inv A) (messages L) (rows n q)
    (messages_nodup L) (fun x _ => assignments_complete _ (fun v => List.mem_finRange v) n (p.hash A x))
  have hr : (rows n q).length = q^n := by simp [rows,assignments_length]
  rw [hr] at h
  exact Nat.le_trans h (Nat.add_le_add_left (PheroHash.Security.PH256Cut.countP_mono _ _ _
    (fun x _ hx => preimage_lift_success p inv A x hx)) _)

theorem random_message_preimage_average (p : Params n k q)
    (inv : Matrix n (k*1024) q → Digest n q → List UInt8)
    (L : Nat) :
    ((matrices n (k*1024) q).map
      (fun A => (messages L).countP (inversionWin (p.hash A) (inv A)))).sum ≤
      (matrices n (k*1024) q).length * q^n +
      ((matrices n (k*1024) q).map
        (fun A => (messages L).countP (fun x => relationWin (preimageLift p inv x) A))).sum := by
  let ks := matrices n (k*1024) q
  have h := PheroHash.Security.PH256Cut.sum_map_le ks
    (fun A => (messages L).countP (inversionWin (p.hash A) (inv A)))
    (fun A => q^n+(messages L).countP (fun x => relationWin (preimageLift p inv x) A))
    (fun A _ => random_message_preimage p inv A L)
  have he (xs : List (Matrix n (k*1024) q)) :
      (xs.map (fun A => q^n+(messages L).countP (fun x => relationWin (preimageLift p inv x) A))).sum =
        xs.length*q^n+(xs.map (fun A => (messages L).countP (fun x => relationWin (preimageLift p inv x) A))).sum := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,ih]
      omega
  rw [he] at h
  exact h

/-- For a second-preimage finder that receives the entire sampled
challenge message, all distinct equal-digest successes transfer to
the same-key SIS relation game with no original-guessing term. -/
def secondLift (p : Params n k q)
    (find : Matrix n (k*1024) q → List UInt8 → List UInt8)
    (challenge : List UInt8) : RelationFinder n (k*1024) q :=
  p.lift (fun A => some (find A challenge,challenge))

noncomputable def secondWin (p : Params n k q)
    (find : Matrix n (k*1024) q → List UInt8 → List UInt8)
    (A : Matrix n (k*1024) q) (x : List UInt8) : Bool := by
  classical
  exact decide (find A x ≠ x ∧ p.hash A (find A x) = p.hash A x)

theorem random_message_second_preimage (p : Params n k q)
    (find : Matrix n (k*1024) q → List UInt8 → List UInt8)
    (A : Matrix n (k*1024) q) (L : Nat) :
    (messages L).countP (secondWin p find A) ≤
      (messages L).countP (fun x => relationWin (secondLift p find x) A) := by
  apply PheroHash.Security.PH256Cut.countP_mono
  intro x _ h
  classical
  simp only [secondWin,decide_eq_true_eq] at h
  apply byte_lift_success p (fun B => some (find B x,x)) A
  simp [byteWin,h]

end PheroHash.Research.ParameterizedGames

