import PheroHash.Bound
import PheroHash.Bound.Four0
import PheroHash.Bound.Four1b
import PheroHash.Bound.Four2
import PheroHash.Bound.Four3

/-!
# The 4-round differential trail bound for PH-32.unconfirmed

The same direct method as `PheroHash/Bound.lean`, one round longer.

* `four_rounds`: three rounds in a row that the model allows (`Valid`),
  with a difference going in, and the React step of the fourth weigh at
  least 40 bits, for every start round.
* `permutation_bound4`: for every state `s` and every nonzero difference
  `d`, the trail that the pair `s`, `s ⊕ d` follows through the 44 rounds
  weighs at least 440 bits in the model.

The statements given to `bv_decide` are `counter4_0` to `counter4_3`
(`Bound/Four0.lean`, `Four1b.lean`, `Four2.lean`, `Four3.lean`). Each takes about half an hour
and 43 GB of memory to build and stores a proof of about 6 GB: build them
one at a time (`lake build PheroHash.Bound.Four0`, and so on), then
`lake build Bounds`.

What this does not say is the same as in `PheroHash/Bound.lean`: the
weight is the model's, the steps' costs multiplying is assumed, and a
bound on single trails is not a bound on a differential.
-/

namespace PheroHash.Bound

open PheroHash PheroHash.Trail PheroHash.HuntCost

/-! ## The 40-bit counter counts -/

/-- The 40-bit counter after `c` ticks. -/
def therm40 (c : BitVec 16) : BitVec 40 := (1#40 <<< c) - 1

theorem tick_therm40 (c : BitVec 16) (b : Bool) (h : c < 1000#16) :
    tick40 (therm40 c) b = therm40 (c + (BitVec.ofBool b).zeroExtend 16) := by
  unfold tick40 therm40
  bv_decide

theorem therm_top40 (c : BitVec 16) (h : (therm40 c).getLsbD 39 = true) : 40#16 ≤ c := by
  unfold therm40 at h
  bv_decide

theorem foldl_therm40 (w : Word) (l : List Nat) :
    ∀ n, n + l.length < 1000 →
      l.foldl (fun s i => tick40 s (w.getLsbD i)) (therm40 (BitVec.ofNat 16 n))
        = therm40 (BitVec.ofNat 16 (n + (l.filter fun i => w.getLsbD i).length)) := by
  induction l with
  | nil => intro n _; rfl
  | cons i l ih =>
    intro n hn
    simp only [List.length_cons] at hn
    have lt : BitVec.ofNat 16 n < 1000#16 := by
      rw [BitVec.lt_def]; simp; omega
    simp only [List.foldl_cons, List.filter_cons]
    rw [tick_therm40 _ _ lt]
    cases hb : w.getLsbD i
    · have e : BitVec.ofNat 16 n + (BitVec.ofBool false).zeroExtend 16 = BitVec.ofNat 16 n := by
        simp
      rw [e]
      simpa using ih n (by omega)
    · have e : BitVec.ofNat 16 n + (BitVec.ofBool true).zeroExtend 16 = BitVec.ofNat 16 (n + 1) := by
        rw [BitVec.ofNat_add]; rfl
      rw [e]
      rw [ih (n + 1) (by omega)]
      simp only [ite_true, List.length_cons]
      congr 2
      omega

theorem tickW40_therm (n : Nat) (w : Word) (hn : n + 16 < 1000) :
    tickW40 (therm40 (BitVec.ofNat 16 n)) w = therm40 (BitVec.ofNat 16 (n + pop w)) := by
  unfold tickW40 pop
  exact foldl_therm40 w _ n (by simpa using hn)

/-- If the top bit of the counter is set after ticking for twenty rows,
the rows have at least 40 set bits between them. -/
theorem counter_ge4 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 : Word)
    (h : (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40
      (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40
      (tickW40 0 x0) x1) x2) x3) x4) x5) x6) x7) x8) x9) x10) x11) x12) x13) x14) x15) x16) x17)
      x18) x19).getLsbD 39 = true) :
    40 ≤ pop x0 + pop x1 + pop x2 + pop x3 + pop x4 + pop x5 + pop x6 + pop x7 + pop x8 +
      pop x9 + pop x10 + pop x11 + pop x12 + pop x13 + pop x14 + pop x15 + pop x16 + pop x17 +
      pop x18 + pop x19 := by
  have z : (0 : BitVec 40) = therm40 (BitVec.ofNat 16 0) := by decide
  have p0 := pop_le x0; have p1 := pop_le x1; have p2 := pop_le x2; have p3 := pop_le x3
  have p4 := pop_le x4; have p5 := pop_le x5; have p6 := pop_le x6; have p7 := pop_le x7
  have p8 := pop_le x8; have p9 := pop_le x9; have p10 := pop_le x10; have p11 := pop_le x11
  have p12 := pop_le x12; have p13 := pop_le x13; have p14 := pop_le x14
  have p15 := pop_le x15; have p16 := pop_le x16; have p17 := pop_le x17
  have p18 := pop_le x18; have p19 := pop_le x19
  rw [z, tickW40_therm _ _ (by omega), tickW40_therm _ _ (by omega),
    tickW40_therm _ _ (by omega), tickW40_therm _ _ (by omega), tickW40_therm _ _ (by omega),
    tickW40_therm _ _ (by omega), tickW40_therm _ _ (by omega), tickW40_therm _ _ (by omega),
    tickW40_therm _ _ (by omega), tickW40_therm _ _ (by omega), tickW40_therm _ _ (by omega),
    tickW40_therm _ _ (by omega), tickW40_therm _ _ (by omega), tickW40_therm _ _ (by omega),
    tickW40_therm _ _ (by omega), tickW40_therm _ _ (by omega), tickW40_therm _ _ (by omega),
    tickW40_therm _ _ (by omega), tickW40_therm _ _ (by omega), tickW40_therm _ _ (by omega)]
    at h
  have k := therm_top40 _ h
  rw [BitVec.le_def] at k
  simp at k
  omega

/-! ## The bound as a statement about weights -/

/-- **Every 4-round differential trail weighs at least 40 bits.** For
three rounds `t`, `u`, `v` in a row that the model allows, with a
difference going in, and the round `n` after them: the weights of `t`,
`u` and `v` plus the React weight of `n` are at least 40. -/
theorem four_rounds (r : Nat) (t u v n : Step) (ht : Valid t) (hu : Valid u) (hv : Valid v)
    (hn : activeCells t.a ≠ 0) (hl : u.a = lin r t.c) (hl' : v.a = lin (r + 1) u.c)
    (hl'' : n.a = lin (r + 2) v.c) :
    40 ≤ weight t + weight u + weight v + reactWeight n := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := u
  obtain ⟨a'', b'', c''⟩ := v
  simp only at hl hl' hl''
  subst hl
  subst hl'
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  have key : (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40
      (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40
      (tickW40 0 (activeCells a)) (activeCells a)) (gates0 ⟨a, b, c⟩)) (gates1 ⟨a, b, c⟩))
      (gates2 ⟨a, b, c⟩)) (gates3 ⟨a, b, c⟩ &&& ~~~ tied ⟨a, b, c⟩))
      (activeCells (lin r c))) (activeCells (lin r c))) (gates0 ⟨lin r c, b', c'⟩))
      (gates1 ⟨lin r c, b', c'⟩)) (gates2 ⟨lin r c, b', c'⟩))
      (gates3 ⟨lin r c, b', c'⟩ &&& ~~~ tied ⟨lin r c, b', c'⟩))
      (activeCells (lin (r + 1) c'))) (activeCells (lin (r + 1) c')))
      (gates0 ⟨lin (r + 1) c', b'', c''⟩)) (gates1 ⟨lin (r + 1) c', b'', c''⟩))
      (gates2 ⟨lin (r + 1) c', b'', c''⟩))
      (gates3 ⟨lin (r + 1) c', b'', c''⟩ &&& ~~~ tied ⟨lin (r + 1) c', b'', c''⟩))
      (activeCells (lin (r + 2) c''))) (activeCells (lin (r + 2) c''))).getLsbD 39 = true := by
    have e1 : (r + 1) % 4 = (r % 4 + 1) % 4 := by omega
    have e2 : (r + 2) % 4 = (r % 4 + 2) % 4 := by omega
    rw [lin_mod (r + 2), e2]
    revert hv
    rw [lin_mod (r + 1), e1]
    intro hv
    revert hu
    rw [lin_mod r]
    intro hu
    rcases hr with h | h | h | h <;> rw [h] at hu hv ⊢
    · exact counter4_0 a b c b' c' b'' c'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ht hu hv hn
    · exact counter4_1 a b c b' c' b'' c'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ht hu hv hn
    · exact counter4_2 a b c b' c' b'' c'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ht hu hv hn
    · exact counter4_3 a b c b' c' b'' c'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ht hu hv hn
  have k := counter_ge4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ key
  have m := pop_minus _ _ (tied_sub ⟨a, b, c⟩)
  have m' := pop_minus _ _ (tied_sub ⟨lin r c, b', c'⟩)
  have m'' := pop_minus _ _ (tied_sub ⟨lin (r + 1) c', b'', c''⟩)
  simp only [weight, reactWeight, huntWeight, hl'']
  omega

/-! ## Real pairs of inputs -/

/-- Four rounds of a real pair weigh at least 40 bits. -/
theorem real_four (r : Nat) (s d : State) (hd : activeCells d ≠ 0) :
    40 ≤ weight (realStep s d) + weight (realStep (round r s) (lin r (realStep s d).c))
      + weight (realStep (round (r + 1) (round r s))
          (lin (r + 1) (realStep (round r s) (lin r (realStep s d).c)).c))
      + reactWeight (realStep (round (r + 1 + 1) (round (r + 1) (round r s)))
          (lin (r + 1 + 1) (realStep (round (r + 1) (round r s))
            (lin (r + 1) (realStep (round r s) (lin r (realStep s d).c)).c)).c)) :=
  four_rounds r _ _ _ _ (real_step r s d).1 (real_step (r + 1) _ _).1
    (real_step (r + 1 + 1) _ _).1 hd rfl rfl rfl

/-- `4 k + 4` rounds of a real pair weigh at least `40 (k + 1)` bits. -/
theorem real_rounds4 (k : Nat) : ∀ r s d, activeCells d ≠ 0 →
    40 * (k + 1) ≤ total (realTrail r (4 * k + 4) s d) := by
  induction k with
  | zero =>
    intro r s d hd
    have h1 := real_four r s d hd
    simp only [realTrail, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      weight] at *
    omega
  | succ k ih =>
    intro r s d hd
    have a1 := next_active r s d hd
    have a2 := next_active (r + 1) (round r s) _ a1
    have a3 := next_active (r + 1 + 1) (round (r + 1) (round r s)) _ a2
    have a4 := next_active (r + 1 + 1 + 1) (round (r + 1 + 1) (round (r + 1) (round r s))) _ a3
    have h2 := ih (r + 1 + 1 + 1 + 1)
      (round (r + 1 + 1 + 1) (round (r + 1 + 1) (round (r + 1) (round r s)))) _ a4
    have h1 := real_four r s d hd
    have e : 4 * (k + 1) + 4 = 4 * k + 4 + 1 + 1 + 1 + 1 := by omega
    rw [e]
    simp only [realTrail, total, List.map_cons, List.sum_cons] at h2 ⊢
    simp only [weight] at *
    omega

/-- **The 44 rounds, by groups of four.** For every state `s` and every
nonzero difference `d`, the trail that the pair `s`, `s ⊕ d` follows
through the 44 rounds of the permutation weighs at least 440 bits in the
model: 11 groups of 4 rounds at 40 bits. -/
theorem permutation_bound4 (s d : State) (hd : activeCells d ≠ 0) :
    440 ≤ total (realTrail 0 rounds s d) :=
  real_rounds4 10 0 s d hd

end PheroHash.Bound
