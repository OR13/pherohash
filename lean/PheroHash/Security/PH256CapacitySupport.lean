import PheroHash.Security.PH256CapacityBridge

/-! Row-support propagation for the first-block capacity map.
For one round, the entire 64-dimensional row-6 subspace has a
constant capacity, not just the sampled single-bit inputs. No
idealization and no solver assumption are used. -/
namespace PheroHash.Security.PH256CapacitySupport
open PheroHash.General
open PheroHash.General.PH256
open PheroHash.Security.PH256React
open PheroHash.Security.PH256CapacityBridge
open PheroHash.Security.PH256Transcript

abbrev Mask := Fin 16 → Bool

def supported (mask : Mask) (s : S) : Prop :=
  ∀ j p, mask j = false → s j p = false

def row6 (f : Row 8) : S := fun j p => if j = 6 then f p else false

def reactMask : Mask := fun j => (j == 2) || (j == 4) || (j == 6)

/-- With only row 6 nonzero, the three surviving React terms write
rows 2, 4, 6. This is PheroHash.General.an exact Boolean argument at every cell. -/
theorem react_row6 (f : Row 8) : supported reactMask (PheroHash.General.react (row6 f)) := by
  intro j p hj
  rcases j with ⟨j,hj16⟩
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
      j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (first | contradiction | simp [reactMask,PheroHash.General.react,row6,PheroHash.General.kappa,PheroHash.General.cellOf,Fin.ofNat] at hj ⊢)

def huntMask (m : Mask) (h : PheroHash.General.Hunt 8) : Mask :=
  fun j => m j || ((j == Fin.ofNat 16 h.prey) && m (Fin.ofNat 16 h.pred))

theorem hunt_supported (m : Mask) (s : S) (h : PheroHash.General.Hunt 8) (hs : supported m s) :
    supported (huntMask m h) (PheroHash.General.huntStep s h) := by
  intro j p hj
  simp only [huntMask,Bool.or_eq_false_iff,Bool.and_eq_false_imp] at hj
  unfold PheroHash.General.huntStep PheroHash.General.setRow
  by_cases he : j = Fin.ofNat 16 h.prey
  · rw [ite_eq_left he]
    have hp : m (Fin.ofNat 16 h.pred) = false := hj.2 (beq_iff_eq.mpr he)
    simp [PheroHash.General.xr,PheroHash.General.an,PheroHash.General.nt,PheroHash.General.shift,PheroHash.General.row,hs _ _ hp,← he,hs _ _ hj.1]
  · rw [ite_eq_right he]
    exact hs _ _ hj.1

theorem hunt_fold_supported (hs : List (PheroHash.General.Hunt 8)) (m : Mask) (s : S) (h : supported m s) :
    supported (hs.foldl huntMask m) (hs.foldl PheroHash.General.huntStep s) := by
  induction hs generalizing m s with
  | nil => exact h
  | cons a as ih => exact ih _ _ (hunt_supported m s a h)

def leakMask (m : Mask) (k : Nat) : Mask :=
  fun j => m j || ((j == Fin.ofNat 16 (k+15)) && m (Fin.ofNat 16 k))

theorem moved_zero (ms : List (Cell 8)) (f : Row 8) (h : ∀ p, f p = false) (p : Cell 8) :
    PheroHash.General.moved ms f p = false := by
  induction ms with
  | nil => rfl
  | cons a as ih =>
    change (f (cadd p a) ^^ PheroHash.General.moved as f p) = false
    rw [h,ih]
    rfl

theorem leak_supported (r k : Nat) (m : Mask) (s : S) (hs : supported m s) :
    supported (leakMask m k)
      (PheroHash.General.setRow s (k+PH256.design.jump) (PheroHash.General.xr (PheroHash.General.row s (k+PH256.design.jump)) (PheroHash.General.moved (PH256.design.leak r k) (PheroHash.General.row s k)))) := by
  intro j p hj
  simp only [leakMask,Bool.or_eq_false_iff,Bool.and_eq_false_imp] at hj
  change (PheroHash.General.setRow s (k+15) (PheroHash.General.xr (PheroHash.General.row s (k+15)) (PheroHash.General.moved (PH256.design.leak r k) (PheroHash.General.row s k)))) j p = false
  unfold PheroHash.General.setRow
  by_cases he : j = Fin.ofNat 16 (k+15)
  · rw [ite_eq_left he]
    have hk : m (Fin.ofNat 16 k) = false := hj.2 (beq_iff_eq.mpr he)
    have hz := moved_zero (PH256.design.leak r k) (PheroHash.General.row s k) (fun p => hs _ p hk) p
    unfold PheroHash.General.row at hz
    simp [PheroHash.General.xr,hz,PheroHash.General.row,← he,hs _ _ hj.1]
  · rw [ite_eq_right he]
    exact hs _ _ hj.1

theorem leak_fold_supported (ks : List Nat) (r : Nat) (m : Mask) (s : S) (h : supported m s) :
    supported (ks.foldl leakMask m)
      (ks.foldl (fun s k => PheroHash.General.setRow s (k+PH256.design.jump)
        (PheroHash.General.xr (PheroHash.General.row s (k+PH256.design.jump)) (PheroHash.General.moved (PH256.design.leak r k) (PheroHash.General.row s k)))) s) := by
  induction ks generalizing m s with
  | nil => exact h
  | cons k ks ih => exact ih _ _ (leak_supported r k m s h)

theorem spread_supported (r k : Nat) (m : Mask) (s : S) (hs : supported m s) :
    supported m (PheroHash.General.setRow s k (PheroHash.General.spreadRow (PH256.design.spread r k) (PheroHash.General.row s k))) := by
  intro j p hj
  unfold PheroHash.General.setRow
  by_cases he : j = Fin.ofNat 16 k
  · rw [ite_eq_left he]
    have hk : m (Fin.ofNat 16 k) = false := he ▸ hj
    have hz := moved_zero (PH256.design.spread r k) (PheroHash.General.row s k) (fun p => hs _ p hk) p
    unfold PheroHash.General.row at hz
    simp [PheroHash.General.spreadRow,PheroHash.General.xr,hz,PheroHash.General.row,hs _ _ hk]
  · rw [ite_eq_right he]
    exact hs _ _ hj

theorem spread_fold_supported (ks : List Nat) (r : Nat) (m : Mask) (s : S) (hs : supported m s) :
    supported m (ks.foldl (fun s k => PheroHash.General.setRow s k (PheroHash.General.spreadRow (PH256.design.spread r k) (PheroHash.General.row s k))) s) := by
  induction ks generalizing s with
  | nil => exact hs
  | cons k ks ih => exact ih _ (spread_supported r k m s hs)

def preConstantMask : Mask :=
  (List.range 16).foldl leakMask (PH256.design.hunts.foldl huntMask reactMask)

theorem preConstant_capacity_zero : ∀ i : Fin 8, preConstantMask ⟨8+i.val,by omega⟩ = false := by
  decide +kernel

theorem row6_preconstant_capacity (r : Nat) (f : Row 8) :
    ∀ i : Fin 8, ∀ p, PheroHash.General.spreadStep PH256.design r
      (PheroHash.General.leakStep PH256.design r (PheroHash.General.hunt PH256.design (PheroHash.General.react (row6 f)))) ⟨8+i.val,by omega⟩ p = false := by
  have h := spread_fold_supported (List.range 16) r _ _
    (leak_fold_supported (List.range 16) r _ _
      (hunt_fold_supported PH256.design.hunts _ _ (react_row6 f)))
  intro i p
  exact h _ _ (preConstant_capacity_zero i)

/-- Every first block supported only on row 6 (64 freely chosen bits)
has the same one-round output capacity as the zero first block. -/
theorem row6_capacity_constant (r : Nat) (f g : Row 8) :
    PH256.capacity (PheroHash.General.round PH256.design r (row6 f)) =
      PH256.capacity (PheroHash.General.round PH256.design r (row6 g)) := by
  funext i p
  simp only [PH256.capacity, PheroHash.General.round, PheroHash.General.addConstant, PheroHash.General.xr,
    row6_preconstant_capacity]

theorem first_block_row6 (f : Row 8) :
    PH256.xorBlock PH256.initial (PH256Goals.rateBytes (row6 f)) = row6 f := by
  have hcap : PH256.capacity PH256.initial = PH256.capacity (row6 f) := by
    funext i p
    have hn : (⟨8+i.val,by omega⟩ : Fin 16) ≠ 6 := by intro h; have h' := congrArg Fin.val h; simp at h'; omega
    simp [PH256.capacity,PH256.initial,row6,hn]
  have he : rateDifference PH256.initial (row6 f) = PH256Goals.rateBytes (row6 f) := by
    unfold rateDifference
    congr 1
    funext i p
    simp [PH256.initial]
  rw [← he]
  exact align_rate _ _ hcap

/-- Any two distinct 64-bit row-6 values yield a collision against the
single-round version of the actual PH-256 sponge, after the explicit
compensating second block. This is not a full-round collision. -/
theorem reduced_row6_hash_collision (f g : Row 8) (hne : f ≠ g) :
    ∃ m m', m ≠ m' ∧ digestUnder (PheroHash.General.round PH256.design 0) m =
       digestUnder (PheroHash.General.round PH256.design 0) m' := by
  let a := PH256Goals.rateBytes (row6 f)
  let b := PH256Goals.rateBytes (row6 g)
  have hab : a ≠ b := by
    intro h
    apply hne
    funext p
    have hs := PH256Goals.equal_rate_bits (row6 f) (row6 g) h 6 p (by decide)
    simpa [row6] using hs
  have hc : PH256.capacity ((PheroHash.General.round PH256.design 0) (PH256.xorBlock PH256.initial a)) =
      PH256.capacity ((PheroHash.General.round PH256.design 0) (PH256.xorBlock PH256.initial b)) := by
    rw [first_block_row6,first_block_row6]
    exact row6_capacity_constant 0 f g
  have h := capacity_collision_to_hash (PheroHash.General.round PH256.design 0) a b
    (PH256Goals.rateBytes_length _) (PH256Goals.rateBytes_length _) hab hc
  exact ⟨_,_,h.1,h.2.2⟩

/-! Agreement support tracks two actual states through arbitrary
rounds (including constants). This overapproximates differences:
a zero mask bit proves equality, while a one bit proves nothing. -/

def agreesOutside (m : Mask) (s t : S) : Prop :=
  ∀ j p, m j = false → s j p = t j p

def reactDiffMask (m : Mask) : Mask := fun j =>
    m j || (m (Fin.ofNat 16 (j.val+1)) || (m (Fin.ofNat 16 (j.val+2)) ||
        (m (Fin.ofNat 16 (j.val+3)) || m (Fin.ofNat 16 (j.val+4)))))

theorem react_agrees (m : Mask) (s t : S) (h : agreesOutside m s t) :
    agreesOutside (reactDiffMask m) (PheroHash.General.react s) (PheroHash.General.react t) := by
  intro j p hj
  simp only [reactDiffMask,Bool.or_eq_false_iff] at hj
  obtain ⟨h0,h1,h2,h3,h4⟩ := hj
  have h0' : s (Fin.ofNat 16 (j.val+0)) p = t (Fin.ofNat 16 (j.val+0)) p := by
    have he : Fin.ofNat 16 (j.val+0) = j := by apply Fin.eq_of_val_eq; simp
    rw [he]; exact h j p h0
  simp only [PheroHash.General.react,PheroHash.General.kappa,PheroHash.General.cellOf,
    h0',h _ p h1,h _ p h2,h _ p h3,h _ p h4]

def huntDiffMask (m : Mask) (h : PheroHash.General.Hunt 8) : Mask :=
  fun j => m j || ((j == Fin.ofNat 16 h.prey) &&
    (m (Fin.ofNat 16 h.pred) || m (Fin.ofNat 16 h.other)))

theorem hunt_agrees (m : Mask) (s t : S) (g : PheroHash.General.Hunt 8) (h : agreesOutside m s t) :
    agreesOutside (huntDiffMask m g) (PheroHash.General.huntStep s g) (PheroHash.General.huntStep t g) := by
  intro j p hj
  simp only [huntDiffMask,Bool.or_eq_false_iff,Bool.and_eq_false_imp] at hj
  unfold PheroHash.General.huntStep PheroHash.General.setRow
  by_cases he : j = Fin.ofNat 16 g.prey
  · rw [ite_eq_left he,ite_eq_left he]
    obtain ⟨hp,ho⟩ := hj.2 (beq_iff_eq.mpr he)
    simp only [PheroHash.General.xr,PheroHash.General.an,PheroHash.General.nt,
      PheroHash.General.shift,PheroHash.General.row]
    rw [h _ _ (he ▸ hj.1),h _ _ hp,h _ _ ho]
  · rw [ite_eq_right he,ite_eq_right he]
    exact h _ _ hj.1

theorem hunt_fold_agrees (gs : List (PheroHash.General.Hunt 8)) (m : Mask) (s t : S)
    (h : agreesOutside m s t) :
    agreesOutside (gs.foldl huntDiffMask m) (gs.foldl PheroHash.General.huntStep s)
      (gs.foldl PheroHash.General.huntStep t) := by
  induction gs generalizing m s t with
  | nil => exact h
  | cons a as ih => exact ih _ _ _ (hunt_agrees m s t a h)

theorem leak_agrees (r k : Nat) (m : Mask) (s t : S) (h : agreesOutside m s t) :
    agreesOutside (leakMask m k)
      (PheroHash.General.setRow s (k+PH256.design.jump) (PheroHash.General.xr
        (PheroHash.General.row s (k+PH256.design.jump)) (PheroHash.General.moved (PH256.design.leak r k) (PheroHash.General.row s k))))
      (PheroHash.General.setRow t (k+PH256.design.jump) (PheroHash.General.xr
        (PheroHash.General.row t (k+PH256.design.jump)) (PheroHash.General.moved (PH256.design.leak r k) (PheroHash.General.row t k)))) := by
  intro j p hj
  simp only [leakMask,Bool.or_eq_false_iff,Bool.and_eq_false_imp] at hj
  change (PheroHash.General.setRow s (k+15) _) j p = (PheroHash.General.setRow t (k+15) _) j p
  unfold PheroHash.General.setRow
  by_cases he : j = Fin.ofNat 16 (k+15)
  · rw [ite_eq_left he,ite_eq_left he]
    have hk := hj.2 (beq_iff_eq.mpr he)
    have eqrow : PheroHash.General.row s k = PheroHash.General.row t k := funext fun p => h _ p hk
    rw [eqrow]
    simp only [PheroHash.General.xr,PheroHash.General.row]
    rw [h _ p (he ▸ hj.1)]
  · rw [ite_eq_right he,ite_eq_right he]
    exact h _ _ hj.1

theorem leak_fold_agrees (ks : List Nat) (r : Nat) (m : Mask) (s t : S)
    (h : agreesOutside m s t) :
    agreesOutside (ks.foldl leakMask m)
      (ks.foldl (fun s k => PheroHash.General.setRow s (k+PH256.design.jump)
        (PheroHash.General.xr (PheroHash.General.row s (k+PH256.design.jump))
          (PheroHash.General.moved (PH256.design.leak r k) (PheroHash.General.row s k)))) s)
      (ks.foldl (fun s k => PheroHash.General.setRow s (k+PH256.design.jump)
        (PheroHash.General.xr (PheroHash.General.row s (k+PH256.design.jump))
          (PheroHash.General.moved (PH256.design.leak r k) (PheroHash.General.row s k)))) t) := by
  induction ks generalizing m s t with
  | nil => exact h
  | cons k ks ih => exact ih _ _ _ (leak_agrees r k m s t h)

theorem spread_agrees (r k : Nat) (m : Mask) (s t : S) (h : agreesOutside m s t) :
    agreesOutside m
      (PheroHash.General.setRow s k (PheroHash.General.spreadRow (PH256.design.spread r k) (PheroHash.General.row s k)))
      (PheroHash.General.setRow t k (PheroHash.General.spreadRow (PH256.design.spread r k) (PheroHash.General.row t k))) := by
  intro j p hj
  unfold PheroHash.General.setRow
  by_cases he : j = Fin.ofNat 16 k
  · rw [ite_eq_left he,ite_eq_left he]
    have eqrow : PheroHash.General.row s k = PheroHash.General.row t k := funext fun p => h _ p (he ▸ hj)
    rw [eqrow]
  · rw [ite_eq_right he,ite_eq_right he]
    exact h _ _ hj

theorem spread_fold_agrees (ks : List Nat) (r : Nat) (m : Mask) (s t : S)
    (h : agreesOutside m s t) :
    agreesOutside m
      (ks.foldl (fun s k => PheroHash.General.setRow s k
        (PheroHash.General.spreadRow (PH256.design.spread r k) (PheroHash.General.row s k))) s)
      (ks.foldl (fun s k => PheroHash.General.setRow s k
        (PheroHash.General.spreadRow (PH256.design.spread r k) (PheroHash.General.row s k))) t) := by
  induction ks generalizing s t with
  | nil => exact h
  | cons k ks ih => exact ih _ _ (spread_agrees r k m s t h)

def roundDiffMask (m : Mask) : Mask :=
  (List.range 16).foldl leakMask (PH256.design.hunts.foldl huntDiffMask (reactDiffMask m))

theorem round_agrees (r : Nat) (m : Mask) (s t : S) (h : agreesOutside m s t) :
    agreesOutside (roundDiffMask m) (PheroHash.General.round PH256.design r s)
      (PheroHash.General.round PH256.design r t) := by
  have h' := spread_fold_agrees (List.range 16) r _ _ _
    (leak_fold_agrees (List.range 16) r _ _ _
      (hunt_fold_agrees PH256.design.hunts _ _ _ (react_agrees m s t h)))
  intro j p hj
  have he := h' j p hj
  change (PheroHash.General.spreadStep PH256.design r
      (PheroHash.General.leakStep PH256.design r (PheroHash.General.hunt PH256.design (PheroHash.General.react s)))) j p =
    (PheroHash.General.spreadStep PH256.design r
      (PheroHash.General.leakStep PH256.design r (PheroHash.General.hunt PH256.design (PheroHash.General.react t)))) j p at he
  simp only [PheroHash.General.round,PheroHash.General.addConstant,PheroHash.General.xr,he]

theorem row6_first_agrees (r : Nat) (f g : Row 8) :
    agreesOutside preConstantMask (PheroHash.General.round PH256.design r (row6 f))
      (PheroHash.General.round PH256.design r (row6 g)) := by
  have hf := spread_fold_supported (List.range 16) r _ _
    (leak_fold_supported (List.range 16) r _ _
      (hunt_fold_supported PH256.design.hunts _ _ (react_row6 f)))
  have hg := spread_fold_supported (List.range 16) r _ _
    (leak_fold_supported (List.range 16) r _ _
      (hunt_fold_supported PH256.design.hunts _ _ (react_row6 g)))
  intro j p hj
  have h1 := hf j p hj
  have h2 := hg j p hj
  change (PheroHash.General.spreadStep PH256.design r
      (PheroHash.General.leakStep PH256.design r (PheroHash.General.hunt PH256.design (PheroHash.General.react (row6 f))))) j p = false at h1
  change (PheroHash.General.spreadStep PH256.design r
      (PheroHash.General.leakStep PH256.design r (PheroHash.General.hunt PH256.design (PheroHash.General.react (row6 g))))) j p = false at h2
  simp only [PheroHash.General.round,PheroHash.General.addConstant,PheroHash.General.xr,h1,h2]

theorem second_mask_rows : roundDiffMask preConstantMask 8 = false ∧
    roundDiffMask preConstantMask 9 = false := by decide +kernel

/-- Across the entire row-6 plane, the two-round output rows 8 and 9
are still constant: a 128-bit capacity projection independent of the
64 free input bits. Other capacity rows may differ. -/
theorem row6_second_constant (r : Nat) (f g : Row 8) (j : Fin 16) (hj : j = 8 ∨ j = 9)
    (p : Cell 8) :
    PheroHash.General.round PH256.design (r+1) (PheroHash.General.round PH256.design r (row6 f)) j p =
    PheroHash.General.round PH256.design (r+1) (PheroHash.General.round PH256.design r (row6 g)) j p := by
  have h := round_agrees (r+1) preConstantMask _ _ (row6_first_agrees r f g)
  apply h j p
  rcases hj with rfl|rfl
  · exact second_mask_rows.1
  · exact second_mask_rows.2

/-- The conservative row mask saturates after the next round; it
therefore provides no exclusion or security bound at 44 rounds. -/
theorem third_mask_saturated : ∀ j : Fin 16, roundDiffMask (roundDiffMask preConstantMask) j = true := by
  decide +kernel

end PheroHash.Security.PH256CapacitySupport
