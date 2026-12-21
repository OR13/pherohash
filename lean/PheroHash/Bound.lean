import PheroHash.Bound.Two
import PheroHash.Bound.Three0
import PheroHash.Bound.Three1
import PheroHash.Bound.Three2
import PheroHash.Bound.Three3

/-!
# Differential trail bounds for PH-32.unconfirmed, as Lean theorems

The trail bounds as theorems about the trail definitions of `Trail.lean`,
with no formula written by another program in between. Each statement is
given to `bv_decide`: Lean turns it into a formula with its verified
translator, the bundled CaDiCaL solves it, and Lean's verified checker
checks the proof.

* `two_rounds`: a round the model allows (`Valid`), with a difference
  going in, and the React step of the next round weigh at least 15 bits.
* `three_rounds`: two such rounds in a row and the React step of the
  third weigh at least 26 bits.
* `permutation_bound`: for every state `s` and every nonzero difference
  `d`, the trail that the pair `s`, `s ⊕ d` follows through the 44 rounds
  weighs at least 379 bits in the model.

Both hold for every start round. The weight is counted by a unary counter
(`tick`) inside the statements that `bv_decide` proves (`counter_0` to
`counter_3` and `counter3_0` to `counter3_3`, one for each start round
modulo 4, in the files under `Bound/`); `tickW_therm`, `counter_ge` and
`counter_ge3` (`Bound/Counter.lean`) turn the counter into the number
`weight` of `Trail.lean`.

**What this does not say.** The weight is the model's. That a trail of
weight `w` is followed by at most a `2 ^ -w` fraction of states is proven
step by step (`ReactCost.lean`, `HuntCost.lean`) but not across steps and
rounds: that the steps' costs multiply is the usual independence
assumption. And a bound on single trails is not a bound on a differential,
which adds up many trails.
-/

namespace PheroHash.Bound

open PheroHash PheroHash.Trail PheroHash.HuntCost

/-! ## The bound as a statement about weights -/

/-- Leak and spread depend on the round only modulo 4. -/
theorem lin_mod (r : Nat) (c : State) : lin r c = lin (r % 4) c := by
  simp only [lin, leakStep, spreadStep, moved, drifted, Nat.mod_mod]

theorem tied_sub (t : Step) : tied t &&& ~~~ gates3 t = 0 := by
  simp only [tied, gates3]
  generalize move (row t.c 5) (1, 1) = x
  generalize move (row t.b 6) (0, -2) = y
  generalize move (move (row t.c 7) (-1, 0) &&& ~~~ move (row t.b 6) (0, -1)) (0, -1) = z
  bv_decide

theorem pop_minus (g t : Word) (h : t &&& ~~~ g = 0) : pop (g &&& ~~~ t) + pop t = pop g := by
  have k := pop_split t g
  have e1 : t ||| g = g := by bv_decide
  have e2 : ~~~ t &&& g = g &&& ~~~ t := by bv_decide
  rw [e1, e2] at k
  omega

/-- **Every 2-round differential trail weighs at least 15 bits.** For a
round `t` that the model allows, with a difference going in, and the
round `n` after it at start round `r`: the weight of `t` plus the React
weight of `n` is at least 15. -/
theorem two_rounds (r : Nat) (t n : Step) (hv : Valid t) (hn : activeCells t.a ≠ 0)
    (hl : n.a = lin r t.c) : 15 ≤ weight t + reactWeight n := by
  obtain ⟨a, b, c⟩ := t
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  have key : (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW 0 (activeCells a))
      (activeCells a)) (gates0 ⟨a, b, c⟩)) (gates1 ⟨a, b, c⟩)) (gates2 ⟨a, b, c⟩))
      (gates3 ⟨a, b, c⟩ &&& ~~~ tied ⟨a, b, c⟩)) (activeCells (lin r c)))
      (activeCells (lin r c))).getLsbD 14 = true := by
    rw [lin_mod]
    rcases hr with h | h | h | h <;> rw [h]
    · exact counter_0 a b c _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hv hn
    · exact counter_1 a b c _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hv hn
    · exact counter_2 a b c _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hv hn
    · exact counter_3 a b c _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hv hn
  have k := counter_ge _ _ _ _ _ _ _ _ key
  have m := pop_minus _ _ (tied_sub ⟨a, b, c⟩)
  simp only [weight, reactWeight, huntWeight, hl]
  omega

/-- **Every 3-round differential trail weighs at least 26 bits.** For two
rounds `t`, `u` in a row that the model allows, with a difference going
in, and the round `n` after them: the weights of `t` and `u` plus the
React weight of `n` are at least 26. -/
theorem three_rounds (r : Nat) (t u n : Step) (hv : Valid t) (hu : Valid u)
    (hn : activeCells t.a ≠ 0) (hl : u.a = lin r t.c) (hl' : n.a = lin (r + 1) u.c) :
    26 ≤ weight t + weight u + reactWeight n := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := u
  simp only at hl hl'
  subst hl
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  have key : (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW
      (tickW (tickW (tickW 0 (activeCells a)) (activeCells a)) (gates0 ⟨a, b, c⟩))
      (gates1 ⟨a, b, c⟩)) (gates2 ⟨a, b, c⟩)) (gates3 ⟨a, b, c⟩ &&& ~~~ tied ⟨a, b, c⟩))
      (activeCells (lin r c))) (activeCells (lin r c))) (gates0 ⟨lin r c, b', c'⟩))
      (gates1 ⟨lin r c, b', c'⟩)) (gates2 ⟨lin r c, b', c'⟩))
      (gates3 ⟨lin r c, b', c'⟩ &&& ~~~ tied ⟨lin r c, b', c'⟩))
      (activeCells (lin (r + 1) c'))) (activeCells (lin (r + 1) c'))).getLsbD 25 = true := by
    have e1 : (r + 1) % 4 = (r % 4 + 1) % 4 := by omega
    rw [lin_mod (r + 1), e1]
    revert hu
    rw [lin_mod r]
    intro hu
    rcases hr with h | h | h | h <;> rw [h] at hu ⊢
    · exact counter3_0 a b c b' c' _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl hv hu hn
    · exact counter3_1 a b c b' c' _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl hv hu hn
    · exact counter3_2 a b c b' c' _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl hv hu hn
    · exact counter3_3 a b c b' c' _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl hv hu hn
  have k := counter_ge3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ key
  have m := pop_minus _ _ (tied_sub ⟨a, b, c⟩)
  have m' := pop_minus _ _ (tied_sub ⟨lin r c, b', c'⟩)
  simp only [weight, reactWeight, huntWeight, hl']
  omega

/-! ## Real pairs of inputs -/

theorem active_zero (v : State) (h : activeCells v = 0) : ∀ i, i < 8 → row v i = 0 := by
  have k : row v 0 = 0 ∧ row v 1 = 0 ∧ row v 2 = 0 ∧ row v 3 = 0 ∧ row v 4 = 0 ∧
      row v 5 = 0 ∧ row v 6 = 0 ∧ row v 7 = 0 := by
    revert h
    simp only [activeCells]
    generalize row v 0 = v0; generalize row v 1 = v1; generalize row v 2 = v2; generalize row v 3 = v3; generalize row v 4 = v4; generalize row v 5 = v5; generalize row v 6 = v6; generalize row v 7 = v7
    bv_decide
  intro i hi
  have h' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := k
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- A pair that differs going into a round differs going into the next:
the round is a bijection. -/
theorem next_active (r : Nat) (s d : State) (hd : activeCells d ≠ 0) :
    activeCells (lin r (realStep s d).c) ≠ 0 := by
  intro h
  apply hd
  have z := active_zero _ h
  have e : round r (xorState s d) = round r s := by
    rw [(real_step r s d).2]
    apply ext_rows
    intro i hi
    rw [row_xorState, z i hi]
    generalize row (round r s) i = w
    bv_decide
  have e2 := round_injective r _ _ e
  have rows : ∀ i, i < 8 → row d i = 0 := by
    intro i hi
    have q : row (xorState s d) i = row s i := by rw [e2]
    rw [row_xorState] at q
    revert q
    generalize row s i = x; generalize row d i = y
    intro q
    bv_decide
  simp [activeCells, rows]

/-- Two rounds of a real pair weigh at least 15 bits. -/
theorem real_two (r : Nat) (s d : State) (hd : activeCells d ≠ 0) :
    15 ≤ weight (realStep s d)
      + reactWeight (realStep (round r s) (lin r (realStep s d).c)) :=
  two_rounds r _ _ (real_step r s d).1 hd rfl

/-- Three rounds of a real pair weigh at least 26 bits. -/
theorem real_three (r : Nat) (s d : State) (hd : activeCells d ≠ 0) :
    26 ≤ weight (realStep s d) + weight (realStep (round r s) (lin r (realStep s d).c))
      + reactWeight (realStep (round (r + 1) (round r s))
          (lin (r + 1) (realStep (round r s) (lin r (realStep s d).c)).c)) :=
  three_rounds r _ _ _ (real_step r s d).1 (real_step (r + 1) _ _).1 hd rfl rfl

/-- `3 k + 2` rounds of a real pair weigh at least `26 k + 15` bits. -/
theorem real_rounds (k : Nat) : ∀ r s d, activeCells d ≠ 0 →
    26 * k + 15 ≤ total (realTrail r (3 * k + 2) s d) := by
  induction k with
  | zero =>
    intro r s d hd
    have h1 := real_two r s d hd
    simp only [realTrail, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      weight] at *
    omega
  | succ k ih =>
    intro r s d hd
    have a1 := next_active r s d hd
    have a2 := next_active (r + 1) (round r s) _ a1
    have a3 := next_active (r + 1 + 1) (round (r + 1) (round r s)) _ a2
    have h2 := ih (r + 1 + 1 + 1) (round (r + 1 + 1) (round (r + 1) (round r s))) _ a3
    have h1 := real_three r s d hd
    have e : 3 * (k + 1) + 2 = 3 * k + 2 + 1 + 1 + 1 := by omega
    rw [e]
    generalize hT : total (realTrail (r + 1 + 1 + 1) (3 * k + 2)
        (round (r + 1 + 1) (round (r + 1) (round r s)))
        (lin (r + 1 + 1) (realStep (round (r + 1) (round r s))
          (lin (r + 1) (realStep (round r s) (lin r (realStep s d).c)).c)).c)) = T at h2
    have step : total (realTrail r (3 * k + 2 + 1 + 1 + 1) s d)
        = weight (realStep s d) + (weight (realStep (round r s) (lin r (realStep s d).c))
          + (weight (realStep (round (r + 1) (round r s))
              (lin (r + 1) (realStep (round r s) (lin r (realStep s d).c)).c)) + T)) := by
      rw [← hT]; rfl
    rw [step]
    simp only [weight] at *
    omega

/-- **The 44 rounds.** For every state `s` and every nonzero difference
`d`, the trail that the pair `s`, `s ⊕ d` follows through the 44 rounds
of the permutation weighs at least 379 bits in the model: 14 groups of
3 rounds at 26 bits, and 15 bits for the last 2 rounds. -/
theorem permutation_bound (s d : State) (hd : activeCells d ≠ 0) :
    379 ≤ total (realTrail 0 rounds s d) :=
  real_rounds 14 0 s d hd

end PheroHash.Bound
