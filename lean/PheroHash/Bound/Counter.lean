import PheroHash.HuntCost

/-!
# The unary counter of the trail bounds (PH-32.unconfirmed)

See `PheroHash/Bound.lean`. `tick` counts inside the statements that
`bv_decide` proves; `counter_ge` and `counter_ge3` turn the counter into
a number of set bits.
-/

namespace PheroHash.Bound

open PheroHash PheroHash.Trail PheroHash.HuntCost

/-! ## A unary counter -/

/-- Shift a one in when `b` is set: the low `n` bits are set after `n`
ticks, up to the width. -/
def tick (s : BitVec 26) (b : Bool) : BitVec 26 :=
  (s <<< (BitVec.ofBool b).zeroExtend 26) ||| (BitVec.ofBool b).zeroExtend 26

/-- One tick for each set bit of `w`. -/
def tickW (s : BitVec 26) (w : Word) : BitVec 26 :=
  (List.range 16).foldl (fun s i => tick s (w.getLsbD i)) s

/-- The counter after `c` ticks. -/
def therm (c : BitVec 16) : BitVec 26 := (1#26 <<< c) - 1

theorem tick_therm (c : BitVec 16) (b : Bool) (h : c < 1000#16) :
    tick (therm c) b = therm (c + (BitVec.ofBool b).zeroExtend 16) := by
  unfold tick therm
  bv_decide

theorem therm_top (c : BitVec 16) (h : (therm c).getLsbD 14 = true) : 15#16 ≤ c := by
  unfold therm at h
  bv_decide

theorem therm_top3 (c : BitVec 16) (h : (therm c).getLsbD 25 = true) : 26#16 ≤ c := by
  unfold therm at h
  bv_decide

theorem foldl_therm (w : Word) (l : List Nat) :
    ∀ n, n + l.length < 1000 →
      l.foldl (fun s i => tick s (w.getLsbD i)) (therm (BitVec.ofNat 16 n))
        = therm (BitVec.ofNat 16 (n + (l.filter fun i => w.getLsbD i).length)) := by
  induction l with
  | nil => intro n _; rfl
  | cons i l ih =>
    intro n hn
    simp only [List.length_cons] at hn
    have lt : BitVec.ofNat 16 n < 1000#16 := by
      rw [BitVec.lt_def]; simp; omega
    simp only [List.foldl_cons, List.filter_cons]
    rw [tick_therm _ _ lt]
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

theorem tickW_therm (n : Nat) (w : Word) (hn : n + 16 < 1000) :
    tickW (therm (BitVec.ofNat 16 n)) w = therm (BitVec.ofNat 16 (n + pop w)) := by
  unfold tickW pop
  exact foldl_therm w _ n (by simpa using hn)

theorem pop_le (w : Word) : pop w ≤ 16 := by
  unfold pop
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- **The counter counts**: if its top bit is set after ticking for eight
rows, the eight rows have at least 15 set bits between them. -/
theorem counter_ge (x0 x1 x2 x3 x4 x5 x6 x7 : Word)
    (h : (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW 0 x0) x1) x2) x3) x4) x5) x6)
      x7).getLsbD 14 = true) :
    15 ≤ pop x0 + pop x1 + pop x2 + pop x3 + pop x4 + pop x5 + pop x6 + pop x7 := by
  have z : (0 : BitVec 26) = therm (BitVec.ofNat 16 0) := by decide
  have p0 := pop_le x0; have p1 := pop_le x1; have p2 := pop_le x2; have p3 := pop_le x3
  have p4 := pop_le x4; have p5 := pop_le x5; have p6 := pop_le x6; have p7 := pop_le x7
  rw [z, tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega),
    tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega),
    tickW_therm _ _ (by omega), tickW_therm _ _ (by omega)] at h
  have k := therm_top _ h
  rw [BitVec.le_def] at k
  simp at k
  omega

/-- The same for fourteen rows and 26 set bits. -/
theorem counter_ge3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Word)
    (h : (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW
      (tickW (tickW 0 x0) x1) x2) x3) x4) x5) x6) x7) x8) x9) x10) x11) x12) x13).getLsbD 25
      = true) :
    26 ≤ pop x0 + pop x1 + pop x2 + pop x3 + pop x4 + pop x5 + pop x6 + pop x7 + pop x8 +
      pop x9 + pop x10 + pop x11 + pop x12 + pop x13 := by
  have z : (0 : BitVec 26) = therm (BitVec.ofNat 16 0) := by decide
  have p0 := pop_le x0; have p1 := pop_le x1; have p2 := pop_le x2; have p3 := pop_le x3
  have p4 := pop_le x4; have p5 := pop_le x5; have p6 := pop_le x6; have p7 := pop_le x7
  have p8 := pop_le x8; have p9 := pop_le x9; have p10 := pop_le x10; have p11 := pop_le x11
  have p12 := pop_le x12; have p13 := pop_le x13
  rw [z, tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega),
    tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega),
    tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega),
    tickW_therm _ _ (by omega), tickW_therm _ _ (by omega), tickW_therm _ _ (by omega),
    tickW_therm _ _ (by omega), tickW_therm _ _ (by omega)] at h
  have k := therm_top3 _ h
  rw [BitVec.le_def] at k
  simp at k
  omega

theorem row8 (s : State) : row s 8 = row s 0 ∧ row s 9 = row s 1 ∧ row s 10 = row s 2 ∧
    row s 11 = row s 3 ∧ row s 12 = row s 4 ∧ row s 13 = row s 5 ∧ row s 14 = row s 6 ∧
    row s 15 = row s 7 := by simp [row]

end PheroHash.Bound
