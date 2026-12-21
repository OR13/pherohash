import PheroHash.Bound.LinTwo
import PheroHash.Bound.LinThree0
import PheroHash.Bound.LinThree1
import PheroHash.Bound.LinThree2
import PheroHash.Bound.LinThree3
import PheroHash.HuntCost

/-!
# Linear trail bounds for PH-32.unconfirmed, as Lean theorems

The same as `Bound.lean`, for masks: the bounds are theorems about the
linear trail definitions of `LinTrail.lean`, proven by `bv_decide`, with
no formula written by another program in between.

* `lin_two_rounds`: a round the model allows (`LBasic`), with a mask
  going in, and the React step of the next round weigh at least 12 bits.
* `lin_three_rounds`: two such rounds in a row and the React step of the
  third weigh at least 26 bits.
* `lin_permutation_bound`: every linear trail through the 44 rounds that
  the model allows, with a nonzero mask going in, weighs at least 376
  bits.

All hold for every start round. They need only `LBasic`, so they hold for
the trails of `LValid` as well.

**What this does not say.** The weight is the model's: 2 bits for an
active cell and 2 for a hunt gate, a tied pair counted once. That a
linear trail of weight `w` has correlation at most `2 ^ -(w / 2)` is not
proven in Lean, for the steps or across them; what is proven is that a
round the model refuses has a step with correlation zero (`refused`).
Nor is it proven that a correlation is the sum over the linear trails,
and a bound on single trails is not a bound on that sum.
-/

namespace PheroHash.Bound

open PheroHash PheroHash.Trail PheroHash.LinTrail

theorem therm_top6 (c : BitVec 16) (h : (therm c).getLsbD 5 = true) : 6#16 ≤ c := by
  unfold therm at h
  bv_decide

theorem therm_top13 (c : BitVec 16) (h : (therm c).getLsbD 12 = true) : 13#16 ≤ c := by
  unfold therm at h
  bv_decide

theorem lcounter_ge (x0 x1 x2 x3 x4 x5 : Word)
    (h : (tickW (tickW (tickW (tickW (tickW (tickW 0 x0) x1) x2) x3) x4) x5).getLsbD 5 = true) :
    6 ≤ pop x0 + pop x1 + pop x2 + pop x3 + pop x4 + pop x5 := by
  have z : (0 : BitVec 26) = therm (BitVec.ofNat 16 0) := by decide
  have p0 := pop_le x0; have p1 := pop_le x1; have p2 := pop_le x2; have p3 := pop_le x3
  have p4 := pop_le x4; have p5 := pop_le x5
  rw [z, tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega)] at h
  have k := therm_top6 _ h
  rw [BitVec.le_def] at k
  simp at k
  omega

theorem lcounter_ge3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Word)
    (h : (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW 0 x0) x1) x2) x3) x4) x5) x6) x7) x8) x9) x10).getLsbD 12 = true) :
    13 ≤ pop x0 + pop x1 + pop x2 + pop x3 + pop x4 + pop x5 + pop x6 + pop x7 + pop x8 +
      pop x9 + pop x10 := by
  have z : (0 : BitVec 26) = therm (BitVec.ofNat 16 0) := by decide
  have p0 := pop_le x0; have p1 := pop_le x1; have p2 := pop_le x2; have p3 := pop_le x3
  have p4 := pop_le x4; have p5 := pop_le x5; have p6 := pop_le x6; have p7 := pop_le x7
  have p8 := pop_le x8; have p9 := pop_le x9; have p10 := pop_le x10
  rw [z, tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega)] at h
  have k := therm_top13 _ h
  rw [BitVec.le_def] at k
  simp at k
  omega

/-- Leak and spread on masks depend on the round only modulo 4. -/
theorem linT_mod (r : Nat) (a : State) : linT r a = linT (r % 4) a := by
  simp only [linT, leakT, spreadT, movedT, drifted, Nat.mod_mod]

theorem ltied_split (t : LStep) :
    pop (row t.m4 4 &&& ~~~ LinTrail.tied t) + pop (LinTrail.tied t) = pop (row t.m4 4) := by
  have k := HuntCost.pop_split (LinTrail.tied t) (row t.m4 4)
  simp only [LinTrail.tied] at k ⊢
  generalize row t.m4 4 = g at *
  generalize move (row t.m3 5) (0, -1) = y at *
  have e1 : (g &&& y) ||| g = g := by bv_decide
  have e2 : ~~~ (g &&& y) &&& g = g &&& ~~~ (g &&& y) := by bv_decide
  rw [e1, e2] at k
  omega

/-- **Every 2-round linear trail weighs at least 12 bits.** For a round
`t` that the model allows, with a mask going in, and the round `n` after
it at start round `r`: the weight of `t` plus the React weight of `n` is
at least 12. -/
theorem lin_two_rounds (r : Nat) (t n : LStep) (hv : LBasic t) (hn : activeCells t.a ≠ 0)
    (hl : t.m4 = linT r n.a) : 12 ≤ LinTrail.weight t + LinTrail.reactWeight n := by
  obtain ⟨a, m0, m1, m2, m3, m4⟩ := t
  obtain ⟨na, n0, n1, n2, n3, n4⟩ := n
  simp only at hl hn
  subst hl
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  have key : (tickW (tickW (tickW (tickW (tickW (tickW 0 (activeCells a)) (row m1 7))
      (row m2 1)) (row m3 5))
      (row (linT r na) 4 &&& ~~~ LinTrail.tied ⟨a, m0, m1, m2, m3, linT r na⟩))
      (activeCells na)).getLsbD 5 = true := by
    revert hv
    rw [linT_mod]
    intro hv
    rcases hr with h | h | h | h <;> rw [h] at hv ⊢
    · exact lcounter_0 a m0 m1 m2 m3 na _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hv hn
    · exact lcounter_1 a m0 m1 m2 m3 na _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hv hn
    · exact lcounter_2 a m0 m1 m2 m3 na _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hv hn
    · exact lcounter_3 a m0 m1 m2 m3 na _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hv hn
  have k := lcounter_ge _ _ _ _ _ _ key
  have m := ltied_split ⟨a, m0, m1, m2, m3, linT r na⟩
  simp only [LinTrail.weight, LinTrail.reactWeight, LinTrail.huntWeight] at m ⊢
  omega

/-- **Every 3-round linear trail weighs at least 26 bits.** For two
rounds `t`, `u` in a row that the model allows, with a mask going in,
and the round `n` after them: the weights of `t` and `u` plus the React
weight of `n` are at least 26. -/
theorem lin_three_rounds (r : Nat) (t u n : LStep) (hv : LBasic t) (hu : LBasic u)
    (hn : activeCells t.a ≠ 0) (hl : t.m4 = linT r u.a) (hl' : u.m4 = linT (r + 1) n.a) :
    26 ≤ LinTrail.weight t + LinTrail.weight u + LinTrail.reactWeight n := by
  obtain ⟨a, m0, m1, m2, m3, m4⟩ := t
  obtain ⟨a', m0', m1', m2', m3', m4'⟩ := u
  obtain ⟨na, n0, n1, n2, n3, n4⟩ := n
  simp only at hl hl' hn
  subst hl
  subst hl'
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  have key : (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW 0
      (activeCells a)) (row m1 7)) (row m2 1)) (row m3 5))
      (row (linT r a') 4 &&& ~~~ LinTrail.tied ⟨a, m0, m1, m2, m3, linT r a'⟩))
      (activeCells a')) (row m1' 7)) (row m2' 1)) (row m3' 5))
      (row (linT (r + 1) na) 4 &&& ~~~ LinTrail.tied ⟨a', m0', m1', m2', m3', linT (r + 1) na⟩))
      (activeCells na)).getLsbD 12 = true := by
    have e1 : (r + 1) % 4 = (r % 4 + 1) % 4 := by omega
    revert hv hu
    rw [linT_mod (r + 1), e1, linT_mod r]
    intro hv hu
    rcases hr with h | h | h | h <;> rw [h] at hv hu ⊢
    · exact lcounter3_0 a m0 m1 m2 m3 a' m0' m1' m2' m3' na _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl hv hu hn
    · exact lcounter3_1 a m0 m1 m2 m3 a' m0' m1' m2' m3' na _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl hv hu hn
    · exact lcounter3_2 a m0 m1 m2 m3 a' m0' m1' m2' m3' na _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl hv hu hn
    · exact lcounter3_3 a m0 m1 m2 m3 a' m0' m1' m2' m3' na _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl hv hu hn
  have k := lcounter_ge3 _ _ _ _ _ _ _ _ _ _ _ key
  have m := ltied_split ⟨a, m0, m1, m2, m3, linT r a'⟩
  have m' := ltied_split ⟨a', m0', m1', m2', m3', linT (r + 1) na⟩
  simp only [LinTrail.weight, LinTrail.reactWeight, LinTrail.huntWeight] at m m' ⊢
  omega

/-! ## Whole trails -/

/-- A mask going into a round the model allows is nonzero going into the
next round. -/
theorem lin_next_active (r : Nat) (t n : LStep) (hv : LBasic t) (hn : activeCells t.a ≠ 0)
    (hl : t.m4 = linT r n.a) : activeCells n.a ≠ 0 := by
  obtain ⟨a, m0, m1, m2, m3, m4⟩ := t
  obtain ⟨na, n0, n1, n2, n3, n4⟩ := n
  simp only at hl hn ⊢
  subst hl
  intro hz
  apply hn
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  revert hv
  rw [linT_mod]
  intro hv
  rcases hr with h | h | h | h <;> rw [h] at hv
  · exact lactive_0 a m0 m1 m2 m3 na hv hz
  · exact lactive_1 a m0 m1 m2 m3 na hv hz
  · exact lactive_2 a m0 m1 m2 m3 na hv hz
  · exact lactive_3 a m0 m1 m2 m3 na hv hz

/-- A trail of `3 k + 2` rounds that the model allows, with a mask going
in, weighs at least `26 k + 12` bits. -/
theorem lin_rounds (k : Nat) : ∀ (r : Nat) (t : LStep) (l : List LStep),
    Chain r (t :: l) → l.length = 3 * k + 1 → activeCells t.a ≠ 0 →
    26 * k + 12 ≤ LinTrail.total (t :: l) := by
  induction k with
  | zero =>
    intro r t l hc hlen ha
    match l, hlen with
    | [u], _ =>
      obtain ⟨hv, hl, _⟩ := hc
      have h := lin_two_rounds r t u hv.toLBasic ha hl
      simp only [LinTrail.total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        LinTrail.weight] at h ⊢
      omega
  | succ k ih =>
    intro r t l hc hlen ha
    match l, hlen with
    | u :: v :: w :: rest, hlen =>
      obtain ⟨hv, hl, hu, hl', hw, hl'', hrest⟩ := hc
      have a1 := lin_next_active r t u hv.toLBasic ha hl
      have a2 := lin_next_active (r + 1) u v hu.toLBasic a1 hl'
      have a3 := lin_next_active (r + 1 + 1) v w hw.toLBasic a2 hl''
      have h1 := lin_three_rounds r t u v hv.toLBasic hu.toLBasic ha hl hl'
      have h2 := ih (r + 1 + 1 + 1) w rest hrest (by simp at hlen ⊢; omega) a3
      simp only [LinTrail.total, List.map_cons, List.sum_cons, LinTrail.weight] at h1 h2 ⊢
      omega

/-- **The 44 rounds.** Every linear trail through the 44 rounds of the
permutation that the model allows, with a nonzero mask going in, weighs
at least 376 bits: 14 groups of 3 rounds at 26 bits, and 12 bits for the
last 2 rounds. -/
theorem lin_permutation_bound (t : LStep) (l : List LStep) (hc : Chain 0 (t :: l))
    (hlen : (t :: l).length = rounds) (ha : activeCells t.a ≠ 0) :
    376 ≤ LinTrail.total (t :: l) :=
  lin_rounds 14 0 t l hc (by simp [rounds] at hlen ⊢; omega) ha

end PheroHash.Bound
