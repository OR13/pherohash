import PheroHash.Research.ParameterizedRing

/-! Separate balanced-tree domain extension for public-parameter
candidates. The leaf sequence determines the original framed input,
so a tree of canonical half-splits does not introduce collisions.
The existing right-spine fixtures are unchanged. -/
namespace PheroHash.Research.BalancedTree
open HashTree ParameterizedSIS ParameterizedTree ParameterizedGames

/-- Empty list has a tagged empty leaf; singleton has one data leaf.
Long lists are split at floor(length/2). -/
def balanced (xs : List α) : Tree (Option α) :=
  match xs with
  | [] => .leaf none
  | [a] => .leaf (some a)
  | a::b::rest =>
    let ys := a::b::rest
    let h := ys.length/2
    .branch (balanced (ys.take h)) (balanced (ys.drop h))
termination_by xs.length
decreasing_by
  all_goals simp only [List.length_take,List.length_drop,List.length_cons]; omega

def dataLeaves : Tree (Option α) → List α
  | .leaf none => []
  | .leaf (some x) => [x]
  | .branch l r => dataLeaves l ++ dataLeaves r

theorem leaves_balanced (xs : List α) : dataLeaves (balanced xs) = xs := by
  fun_induction balanced
  · rfl
  · rfl
  · rename_i a b rest ys h ihl ihr
    simp only [dataLeaves,ihl,ihr]
    exact List.take_append_drop _ _

theorem balanced_inj (a b : List α) (h : balanced a = balanced b) : a = b := by
  have he := congrArg dataLeaves h
  simpa only [leaves_balanced] using he

def countNodes : Tree α → Nat
  | .leaf _ => 1
  | .branch l r => 1+countNodes l+countNodes r

def height : Tree α → Nat
  | .leaf _ => 0
  | .branch l r => 1+max (height l) (height r)

/-- A nonempty balanced tree with L leaves takes exactly 2L-1
compression calls. Empty input still gets one tagged leaf. -/
theorem balanced_count (xs : List α) :
    countNodes (balanced xs) = 2 * max 1 xs.length - 1 := by
  fun_induction balanced
  · rfl
  · rfl
  · rename_i a b rest ys h ihl ihr
    simp only [countNodes,ihl,ihr,List.length_take,List.length_drop]
    have hlen : ys.length ≥ 2 := by simp [ys]
    have hh : h = ys.length/2 := rfl
    have hys : (a::b::rest).length = ys.length := rfl
    rw [hys]
    omega

/-- If the list length fits 2^d then the canonical tree height is at
most d. This bounds the dependency depth, not a wall-clock time. -/
theorem balanced_height (xs : List α) (d : Nat) (h : xs.length ≤ 2^d) :
    height (balanced xs) ≤ d := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [balanced,height]
    | cons a as =>
      cases as with
      | nil => simp [balanced,height]
      | cons b bs => simp at h
  | succ d ih =>
    cases xs with
    | nil => simp [balanced,height]
    | cons a as =>
      cases as with
      | nil => simp [balanced,height]
      | cons b bs =>
        let xs := a::b::bs
        have hx : xs.length ≤ 2*(2^d) := by
          rw [Nat.mul_comm,← Nat.pow_succ]
          exact h
        have hl : (xs.take (xs.length/2)).length ≤ 2^d := by simp [List.length_take]; omega
        have hr : (xs.drop (xs.length/2)).length ≤ 2^d := by simp [List.length_drop]; omega
        have h1 := ih _ hl
        have h2 := ih _ hr
        rw [balanced]
        change 1+max (height (balanced (xs.take (xs.length/2))))
          (height (balanced (xs.drop (xs.length/2)))) ≤ d+1
        omega

def balancedHash (enc : Encoding (Option α) D Block) (C : Block → D) (m : List α) : D :=
  root enc C (balanced m)

theorem balanced_collision (enc : Encoding (Option α) D Block) (C : Block → D)
    (a b : List α) (hne : a ≠ b) (h : balancedHash enc C a = balancedHash enc C b) :
    ∃ x y, x ≠ y ∧ C x = C y :=
  root_collision enc C (balanced a) (balanced b) (fun e => hne (balanced_inj a b e)) h

def hashBytesBalanced (A : Matrix n (k*1024) q) (p : Params n k q) (m : List UInt8) : Digest n q :=
  balancedHash (encoding (k*1024) n q p.w (by have := p.kpos; omega) p.fits p.qbits)
    (compressResidue A p.qpos) (frame k m)

def cachedBytesBalanced (A : Matrix n (k*1024) q) (p : Params n k q) (m : List UInt8) : Array (Fin q) :=
  cachedRoot A p.qpos (encoding (k*1024) n q p.w (by have := p.kpos; omega) p.fits p.qbits)
    (balanced (frame k m))

theorem cachedBalanced_eq (A : Matrix n (k*1024) q) (p : Params n k q) (m : List UInt8) :
    tableDigest p.qpos (cachedBytesBalanced A p m) = hashBytesBalanced A p m :=
  cachedRoot_eq _ _ _ _

theorem balanced_bytes_collision (A : Matrix n (k*1024) q) (p : Params n k q)
    (a b : List UInt8) (hne : a ≠ b) (h : hashBytesBalanced A p a = hashBytesBalanced A p b) :
    ∃ z, validRelation A z := by
  obtain ⟨x,y,hn,hc⟩ := balanced_collision (encoding (k*1024) n q p.w
    (by have := p.kpos; omega) p.fits p.qbits) (compressResidue A p.qpos)
    (frame k a) (frame k b) (fun e => hne (frame_inj k p.kpos a b e)) h
  exact ⟨_,residue_collision A p.qpos x y hn hc⟩

/-- Structured public parameters can use the same balanced framing
without any assumption that the expanded matrix is uniform. -/
theorem balanced_ring_collision (A : ParameterizedRing.PolyKey r n q) (p : Params n k q)
    (hn : n > 0) (hm : k*1024 = r*n)
    (a b : List UInt8) (hne : a ≠ b)
    (h : hashBytesBalanced (ParameterizedRing.expand A hn p.qpos hm) p a =
         hashBytesBalanced (ParameterizedRing.expand A hn p.qpos hm) p b) :
    ∃ z, ParameterizedRing.ringRelation A hn hm z := by
  obtain ⟨z,hz⟩ := balanced_bytes_collision (ParameterizedRing.expand A hn p.qpos hm) p a b hne h
  exact ⟨z,(ParameterizedRing.expansion_relation A hn p.qpos hm z).mp hz⟩

/-- Same constructive witness transformer for the balanced tree.
It does not calculate any collision pair itself. -/
def liftBalancedPair (A : Matrix n (k*1024) q) (p : Params n k q)
    (a b : List UInt8) : Option (ZVec (k*1024)) :=
  letI : DecidableEq (Bits (k*1024)) := bitsDecEq _
  let enc := encoding (k*1024) n q p.w (by have := p.kpos; omega) p.fits p.qbits
  (extract enc (compressResidue A p.qpos) (balanced (frame k a)) (balanced (frame k b))).map
    (fun (x,y) => difference (preprocessCached x) (preprocessCached y))

theorem liftBalancedPair_complete (A : Matrix n (k*1024) q) (p : Params n k q)
    (a b : List UInt8) (hne : a ≠ b) (h : hashBytesBalanced A p a = hashBytesBalanced A p b) :
    ∃ z, liftBalancedPair A p a b = some z ∧ validRelation A z := by
  letI : DecidableEq (Bits (k*1024)) := bitsDecEq _
  let enc := encoding (k*1024) n q p.w (by have := p.kpos; omega) p.fits p.qbits
  have hn : balanced (frame k a) ≠ balanced (frame k b) :=
    fun e => hne (frame_inj k p.kpos a b (balanced_inj _ _ e))
  obtain ⟨x,y,hxy,hn',hc⟩ := extract_complete enc (compressResidue A p.qpos) _ _ hn h
  refine ⟨difference (preprocessCached x) (preprocessCached y),?_,?_⟩
  · unfold liftBalancedPair
    dsimp only
    rw [show encoding (k*1024) n q p.w (by have := p.kpos; omega) p.fits p.qbits = enc from rfl,hxy]
    rfl
  · rw [preprocessCached_eq,preprocessCached_eq]
    exact residue_collision A p.qpos x y hn' hc

def balancedRingLift (p : Params n k q) (hn : n > 0) (hm : k*1024 = r*n)
    (find : ParameterizedRing.RingByteFinder r n q) (A : ParameterizedRing.PolyKey r n q) :
    Option (ZVec (k*1024)) :=
  (find A).bind (fun (a,b) => liftBalancedPair (ParameterizedRing.expand A hn p.qpos hm) p a b)

noncomputable def balancedRingWin (p : Params n k q) (hn : n > 0) (hm : k*1024 = r*n)
    (find : ParameterizedRing.RingByteFinder r n q) (A : ParameterizedRing.PolyKey r n q) : Bool := by
  classical
  exact match find A with
  | none => false
  | some (a,b) => decide (a ≠ b ∧
        hashBytesBalanced (ParameterizedRing.expand A hn p.qpos hm) p a =
        hashBytesBalanced (ParameterizedRing.expand A hn p.qpos hm) p b)

theorem balanced_ring_lift_success (p : Params n k q) (hn : n > 0) (hm : k*1024 = r*n)
    (find : ParameterizedRing.RingByteFinder r n q) (A : ParameterizedRing.PolyKey r n q)
    (h : balancedRingWin p hn hm find A = true) :
    ParameterizedRing.ringWin hn hm (balancedRingLift p hn hm find) A = true := by
  classical
  cases hf : find A with
  | none => simp [balancedRingWin,hf] at h
  | some pair =>
    rcases pair with ⟨a,b⟩
    simp [balancedRingWin,hf] at h
    have h' := h
    obtain ⟨z,hz,hv⟩ := liftBalancedPair_complete (ParameterizedRing.expand A hn p.qpos hm) p a b h'.1 h'.2
    have hr := (ParameterizedRing.expansion_relation A hn p.qpos hm z).mp hv
    simp [ParameterizedRing.ringWin,balancedRingLift,hf,hz,hr]

theorem balanced_ring_uniform_reduction (p : Params n k q) (hn : n > 0)
    (hm : k*1024 = r*n) (find : ParameterizedRing.RingByteFinder r n q) :
    (ParameterizedRing.keys r n q).countP (balancedRingWin p hn hm find) ≤
      (ParameterizedRing.keys r n q).countP
        (ParameterizedRing.ringWin hn hm (balancedRingLift p hn hm find)) :=
  PheroHash.Security.PH256Cut.countP_mono _ _ _ (fun A _ => balanced_ring_lift_success p hn hm find A)

/-! The random-message preimage and second-preimage reductions for the
balanced Ring-SIS variant use the same full digest and public key.
The inversion game samples an original message uniformly; it does not
assert that digest targets themselves are uniform. -/
open PheroHash.Security.PH256SecurityScope
open PheroHash.Security.LocalCounts

def ringPreimageLift (p : Params n k q) (hn : n > 0) (hm : k*1024 = r*n)
    (invert : ParameterizedRing.PolyKey r n q → Digest n q → List UInt8)
    (challenge : List UInt8) : ParameterizedRing.PolyKey r n q → Option (ZVec (k*1024)) :=
  balancedRingLift p hn hm (fun A => some
    (invert A (hashBytesBalanced (ParameterizedRing.expand A hn p.qpos hm) p challenge),challenge))

theorem balanced_ring_random_preimage (p : Params n k q) (hn : n > 0)
    (hm : k*1024 = r*n) (invert : ParameterizedRing.PolyKey r n q → Digest n q → List UInt8)
    (A : ParameterizedRing.PolyKey r n q) (L : Nat) :
    (messages L).countP (inversionWin
      (hashBytesBalanced (ParameterizedRing.expand A hn p.qpos hm) p) (invert A)) ≤
      q^n + (messages L).countP (fun x => ParameterizedRing.ringWin hn hm
        (ringPreimageLift p hn hm invert x) A) := by
  let F := hashBytesBalanced (ParameterizedRing.expand A hn p.qpos hm) p
  have h := inversion_partition_bound F (invert A) (messages L) (rows n q)
    (messages_nodup L) (fun x _ => assignments_complete _ (fun v => List.mem_finRange v) n (F x))
  have hr : (rows n q).length = q^n := by simp [rows,PheroHash.Security.PH256React.assignments_length]
  rw [hr] at h
  apply Nat.le_trans h (Nat.add_le_add_left (PheroHash.Security.PH256Cut.countP_mono _ _ _ ?_) _)
  intro x _ hx
  classical
  simp only [inversionCollision,decide_eq_true_eq] at hx
  apply balanced_ring_lift_success p hn hm (fun B => some
    (invert B (hashBytesBalanced (ParameterizedRing.expand B hn p.qpos hm) p x),x)) A
  have he := hx
  simp [balancedRingWin,F,he]

def ringSecondLift (p : Params n k q) (hn : n > 0) (hm : k*1024 = r*n)
    (find : ParameterizedRing.PolyKey r n q → List UInt8 → List UInt8)
    (challenge : List UInt8) : ParameterizedRing.PolyKey r n q → Option (ZVec (k*1024)) :=
  balancedRingLift p hn hm (fun A => some (find A challenge,challenge))

noncomputable def balancedSecondWin (p : Params n k q) (hn : n > 0) (hm : k*1024 = r*n)
    (find : ParameterizedRing.PolyKey r n q → List UInt8 → List UInt8)
    (A : ParameterizedRing.PolyKey r n q) (x : List UInt8) : Bool := by
  classical
  exact decide (find A x ≠ x ∧
    hashBytesBalanced (ParameterizedRing.expand A hn p.qpos hm) p (find A x) =
      hashBytesBalanced (ParameterizedRing.expand A hn p.qpos hm) p x)

theorem balanced_ring_random_second (p : Params n k q) (hn : n > 0)
    (hm : k*1024 = r*n) (find : ParameterizedRing.PolyKey r n q → List UInt8 → List UInt8)
    (A : ParameterizedRing.PolyKey r n q) (L : Nat) :
    (messages L).countP (balancedSecondWin p hn hm find A) ≤
      (messages L).countP (fun x => ParameterizedRing.ringWin hn hm
        (ringSecondLift p hn hm find x) A) := by
  apply PheroHash.Security.PH256Cut.countP_mono
  intro x _ h
  classical
  simp [balancedSecondWin] at h
  apply balanced_ring_lift_success p hn hm (fun B => some (find B x,x)) A
  simp [balancedRingWin,h]

end PheroHash.Research.BalancedTree
