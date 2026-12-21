import PheroHash.LinBound
import PheroHash.Bound.LinFour0
import PheroHash.Bound.LinFour1
import PheroHash.Bound.LinFour2
import PheroHash.Bound.LinFour3c

/-!
# The 4-round linear trail bound for PH-32.unconfirmed

The same direct method as `PheroHash/LinBound.lean`, one round longer.

* `lin_four_rounds`: three rounds in a row that the model allows
  (`LBasic`), with a mask going in, and the React step of the fourth
  weigh at least 38 bits, for every start round.
* `lin_permutation_bound4`: every linear trail through the 44 rounds that
  the model allows, with a nonzero mask going in, weighs at least 418
  bits: 11 groups of 4 rounds.

The statements given to `bv_decide` are `lcounter4_0` to `lcounter4_3`
(`Bound/LinFour0.lean`, `LinFour1.lean`, `LinFour2.lean`,
`LinFour3c.lean`). Each stores a proof of several GB: build them one at a
time (`lake build PheroHash.Bound.LinFour0`, and so on), then
`lake build Bounds`.

What this does not say is the same as in `PheroHash/LinBound.lean`: the
weight is the model's, and a bound on single trails is not a bound on a
correlation, which adds up many trails.
-/

namespace PheroHash.Bound

open PheroHash PheroHash.Trail PheroHash.LinTrail

theorem therm_top19 (c : BitVec 16) (h : (therm c).getLsbD 18 = true) : 19#16 ≤ c := by
  unfold therm at h
  bv_decide

/-- If the top bit of the counter is set after ticking for sixteen rows,
the rows have at least 19 set bits between them. -/
theorem lcounter_ge4 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Word)
    (h : (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW
      (tickW (tickW (tickW (tickW 0 x0) x1) x2) x3) x4) x5) x6) x7) x8) x9) x10) x11) x12) x13)
      x14) x15).getLsbD 18 = true) :
    19 ≤ pop x0 + pop x1 + pop x2 + pop x3 + pop x4 + pop x5 + pop x6 + pop x7 + pop x8 +
      pop x9 + pop x10 + pop x11 + pop x12 + pop x13 + pop x14 + pop x15 := by
  have z : (0 : BitVec 26) = therm (BitVec.ofNat 16 0) := by decide
  have p0 := pop_le x0; have p1 := pop_le x1; have p2 := pop_le x2; have p3 := pop_le x3
  have p4 := pop_le x4; have p5 := pop_le x5; have p6 := pop_le x6; have p7 := pop_le x7
  have p8 := pop_le x8; have p9 := pop_le x9; have p10 := pop_le x10; have p11 := pop_le x11
  have p12 := pop_le x12; have p13 := pop_le x13; have p14 := pop_le x14
  have p15 := pop_le x15
  rw [z, tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega),
    tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega),
    tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega),
    tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega),
    tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega),
    tickW_therm _ _ (by omega)] at h
  have k := therm_top19 _ h
  rw [BitVec.le_def] at k
  simp at k
  omega

/-- **Every 4-round linear trail weighs at least 38 bits.** For three
rounds `t`, `u`, `v` in a row that the model allows, with a mask going
in, and the round `n` after them: the weights of `t`, `u` and `v` plus
the React weight of `n` are at least 38. -/
theorem lin_four_rounds (r : Nat) (t u v n : LStep) (ht : LBasic t) (hu : LBasic u)
    (hv : LBasic v) (hn : activeCells t.a ≠ 0) (hl : t.m4 = linT r u.a)
    (hl' : u.m4 = linT (r + 1) v.a) (hl'' : v.m4 = linT (r + 2) n.a) :
    38 ≤ LinTrail.weight t + LinTrail.weight u + LinTrail.weight v + LinTrail.reactWeight n := by
  obtain ⟨a, m0, m1, m2, m3, m4⟩ := t
  obtain ⟨a', m0', m1', m2', m3', m4'⟩ := u
  obtain ⟨a'', m0'', m1'', m2'', m3'', m4''⟩ := v
  obtain ⟨na, n0, n1, n2, n3, n4⟩ := n
  simp only at hl hl' hl'' hn
  subst hl
  subst hl'
  subst hl''
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  have key : (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW
      (tickW (tickW (tickW (tickW (tickW 0
      (activeCells a)) (row m1 7)) (row m2 1)) (row m3 5))
      (row (linT r a') 4 &&& ~~~ LinTrail.tied ⟨a, m0, m1, m2, m3, linT r a'⟩))
      (activeCells a')) (row m1' 7)) (row m2' 1)) (row m3' 5))
      (row (linT (r + 1) a'') 4 &&& ~~~ LinTrail.tied ⟨a', m0', m1', m2', m3', linT (r + 1) a''⟩))
      (activeCells a'')) (row m1'' 7)) (row m2'' 1)) (row m3'' 5))
      (row (linT (r + 2) na) 4
        &&& ~~~ LinTrail.tied ⟨a'', m0'', m1'', m2'', m3'', linT (r + 2) na⟩))
      (activeCells na)).getLsbD 18 = true := by
    have e1 : (r + 1) % 4 = (r % 4 + 1) % 4 := by omega
    have e2 : (r + 2) % 4 = (r % 4 + 2) % 4 := by omega
    revert ht hu hv
    rw [linT_mod (r + 2), e2, linT_mod (r + 1), e1, linT_mod r]
    intro ht hu hv
    rcases hr with h | h | h | h <;> rw [h] at ht hu hv ⊢
    · exact lcounter4_0 a m0 m1 m2 m3 a' m0' m1' m2' m3' a'' m0'' m1'' m2'' m3'' na
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl ht hu hv hn
    · exact lcounter4_1 a m0 m1 m2 m3 a' m0' m1' m2' m3' a'' m0'' m1'' m2'' m3'' na
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl ht hu hv hn
    · exact lcounter4_2 a m0 m1 m2 m3 a' m0' m1' m2' m3' a'' m0'' m1'' m2'' m3'' na
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl ht hu hv hn
    · exact lcounter4_3 a m0 m1 m2 m3 a' m0' m1' m2' m3' a'' m0'' m1'' m2'' m3'' na
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl ht hu hv hn
  have k := lcounter_ge4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ key
  have m := ltied_split ⟨a, m0, m1, m2, m3, linT r a'⟩
  have m' := ltied_split ⟨a', m0', m1', m2', m3', linT (r + 1) a''⟩
  have m'' := ltied_split ⟨a'', m0'', m1'', m2'', m3'', linT (r + 2) na⟩
  simp only [LinTrail.weight, LinTrail.reactWeight, LinTrail.huntWeight] at m m' m'' ⊢
  omega

/-- A trail of `4 k + 4` rounds that the model allows, with a mask going
in, weighs at least `38 (k + 1)` bits. -/
theorem lin_rounds4 (k : Nat) : ∀ (r : Nat) (t : LStep) (l : List LStep),
    Chain r (t :: l) → l.length = 4 * k + 3 → activeCells t.a ≠ 0 →
    38 * (k + 1) ≤ LinTrail.total (t :: l) := by
  induction k with
  | zero =>
    intro r t l hc hlen ha
    match l, hlen with
    | [u, v, w], _ =>
      obtain ⟨ht, hl1, hu, hl2, hv, hl3, _⟩ := hc
      have h := lin_four_rounds r t u v w ht.toLBasic hu.toLBasic hv.toLBasic ha hl1 hl2 hl3
      simp only [LinTrail.total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        LinTrail.weight] at h ⊢
      omega
  | succ k ih =>
    intro r t l hc hlen ha
    match l, hlen with
    | u :: v :: w :: x :: rest, hlen =>
      obtain ⟨ht, hl1, hu, hl2, hv, hl3, hw, hl4, hrest⟩ := hc
      have a1 := lin_next_active r t u ht.toLBasic ha hl1
      have a2 := lin_next_active (r + 1) u v hu.toLBasic a1 hl2
      have a3 := lin_next_active (r + 1 + 1) v w hv.toLBasic a2 hl3
      have a4 := lin_next_active (r + 1 + 1 + 1) w x hw.toLBasic a3 hl4
      have h1 := lin_four_rounds r t u v w ht.toLBasic hu.toLBasic hv.toLBasic ha hl1 hl2 hl3
      have h2 := ih (r + 1 + 1 + 1 + 1) x rest hrest (by simp at hlen ⊢; omega) a4
      simp only [LinTrail.total, List.map_cons, List.sum_cons, LinTrail.weight] at h1 h2 ⊢
      omega

/-- **The 44 rounds, by groups of four.** Every linear trail through the
44 rounds of the permutation that the model allows, with a nonzero mask
going in, weighs at least 418 bits: 11 groups of 4 rounds at 38 bits. -/
theorem lin_permutation_bound4 (t : LStep) (l : List LStep) (hc : Chain 0 (t :: l))
    (hlen : (t :: l).length = rounds) (ha : activeCells t.a ≠ 0) :
    418 ≤ LinTrail.total (t :: l) :=
  lin_rounds4 10 0 t l hc (by simp [rounds] at hlen ⊢; omega) ha

end PheroHash.Bound
