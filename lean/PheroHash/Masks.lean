import PheroHash.Linear

/-!
# Leak, spread and add-constant pass linear masks through exactly (PH-32.unconfirmed)

A linear mask `β` selects state bits; `dotS s β` is the XOR of the selected
bits of `s`. The trail model treats leak and spread as exact for linear
trails: the output mask `β` corresponds to one input mask, with correlation
1 or -1. Here that input mask is written down (`leakT`, `spreadT`: the
transposed steps) and the statement is proven for every state:

    dotS (leakStep r s) β = dotS s (leakT r β)

Adding a constant keeps the mask and only flips the sign by a fixed bit.

With `Linear.lean` (differences) this covers both kinds of trail through
the three linear steps. The composition into one theorem about trails is
not written yet.
-/

namespace PheroHash

/-- XOR of the 16 bits of a word. -/
def par (w : Word) : Bool :=
  let x := w ^^^ (w >>> 8)
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 1)
  x.getLsbD 0

/-- XOR of the bits of `x` selected by the mask `y`. -/
def dot (x y : Word) : Bool := par (x &&& y)

/-- XOR of the bits of the state `s` selected by the mask `β`. -/
def dotS (s β : State) : Bool :=
  dot (row s 0) (row β 0) ^^ dot (row s 1) (row β 1) ^^ dot (row s 2) (row β 2) ^^
  dot (row s 3) (row β 3) ^^ dot (row s 4) (row β 4) ^^ dot (row s 5) (row β 5) ^^
  dot (row s 6) (row β 6) ^^ dot (row s 7) (row β 7)

theorem dot_xor_left (a b y : Word) : dot (a ^^^ b) y = (dot a y ^^ dot b y) := by
  unfold dot par; bv_decide

theorem dot_xor_right (x a b : Word) : dot x (a ^^^ b) = (dot x a ^^ dot x b) := by
  unfold dot par; bv_decide

theorem dot_zero_left (y : Word) : dot 0 y = false := by
  unfold dot par; bv_decide

theorem dot_zero_right (x : Word) : dot x 0 = false := by
  unfold dot par; bv_decide

/-- The opposite move. -/
def neg (m : Move) : Move := (-m.1, -m.2)

/-- Moving the state one way is moving the mask the other way. -/
theorem dot_move (x y : Word) (m : Move) : dot (move x m) y = dot x (move y (neg m)) := by
  unfold move neg dot par
  have ha : (m.1 % 4).toNat < 4 := by omega
  have hb : (m.2 % 4).toNat < 4 := by omega
  have ea : ((-m.1) % 4).toNat = (4 - (m.1 % 4).toNat) % 4 := by omega
  have eb : ((-m.2) % 4).toNat = (4 - (m.2 % 4).toNat) % 4 := by omega
  simp only [ea, eb]
  generalize (m.1 % 4).toNat = a at *
  generalize (m.2 % 4).toNat = b at *
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
    (simp; try bv_decide)

/-- The transpose of `moved`: the same moves, each reversed. -/
def movedT (w : Word) (ms : List Move) (d : Move) (r : Nat) : Word :=
  ms.foldl (fun acc m => acc ^^^ move w (neg (drifted m d r))) 0

theorem dot_moved (x y : Word) (ms : List Move) (d : Move) (r : Nat) :
    dot (moved x ms d r) y = dot x (movedT y ms d r) := by
  unfold moved movedT
  have gen : ∀ (a b : Word),
      (dot (ms.foldl (fun acc m => acc ^^^ move x (drifted m d r)) a) y
          ^^ dot x (ms.foldl (fun acc m => acc ^^^ move y (neg (drifted m d r))) b))
        = (dot a y ^^ dot x b) := by
    induction ms with
    | nil => intro a b; rfl
    | cons m ms ih =>
      intro a b
      simp only [List.foldl_cons]
      rw [ih, dot_xor_left, dot_xor_right, dot_move]
      generalize dot a y = p
      generalize dot x b = q
      generalize dot x (move y (neg (drifted m d r))) = t
      cases p <;> cases q <;> cases t <;> rfl
  have h := gen 0 0
  rw [dot_zero_left, dot_zero_right] at h
  revert h
  generalize dot _ y = p
  generalize dot x _ = q
  cases p <;> cases q <;> simp

/-- Replacing one row of the state changes `dotS` by that row's part. -/
theorem dotS_setRow_left (s β : State) (i : Nat) (a : Word) :
    dotS (setRow s i a) β = (dotS s β ^^ dot (row s i) (row β i) ^^ dot a (row β i)) := by
  have hi : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨
      i % 8 = 6 ∨ i % 8 = 7 := by omega
  have rs : ∀ t : State, row t i = row t (i % 8) := fun t => by simp [row]
  have rw' : ∀ j, row (setRow s i a) j = if i % 8 = j % 8 then a else row s j := by
    intro j
    by_cases h : i % 8 = j % 8
    · simp [h, row, setRow, Vector.getD, Nat.mod_lt]
    · simp [h, row_setRow_ne _ _ _ _ h]
  unfold dotS
  rw [rs s, rs β]
  simp only [rw']
  rcases hi with h | h | h | h | h | h | h | h <;> simp only [h] <;> simp <;>
    (generalize dot (row s 0) (row β 0) = p0; generalize dot (row s 1) (row β 1) = p1
     generalize dot (row s 2) (row β 2) = p2; generalize dot (row s 3) (row β 3) = p3
     generalize dot (row s 4) (row β 4) = p4; generalize dot (row s 5) (row β 5) = p5
     generalize dot (row s 6) (row β 6) = p6; generalize dot (row s 7) (row β 7) = p7
     generalize dot a _ = q
     cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;>
       cases p6 <;> cases p7 <;> cases q <;> rfl)

theorem dot_comm (x y : Word) : dot x y = dot y x := by
  unfold dot par; bv_decide

theorem dotS_comm (s β : State) : dotS s β = dotS β s := by
  unfold dotS
  simp only [dot_comm (row s _) (row β _)]

theorem dotS_setRow_right (s β : State) (i : Nat) (a : Word) :
    dotS s (setRow β i a) = (dotS s β ^^ dot (row s i) (row β i) ^^ dot (row s i) a) := by
  rw [dotS_comm, dotS_setRow_left, dotS_comm β s, dot_comm (row β i), dot_comm a]

/-- One step `row dst ^= M (row src)` on the state is the step
`row src ^= MT (row dst)` on the mask, when `MT` is the transpose of `M`. -/
theorem step_dot (dst src : Nat) (M MT : Word → Word)
    (hM : ∀ x y, dot (M x) y = dot x (MT y)) (s β : State) :
    dotS (setRow s dst (row s dst ^^^ M (row s src))) β
      = dotS s (setRow β src (row β src ^^^ MT (row β dst))) := by
  rw [dotS_setRow_left, dotS_setRow_right, dot_xor_left, dot_xor_right, hM]
  generalize dotS s β = p
  generalize dot (row s dst) (row β dst) = q
  generalize dot (row s src) (row β src) = t
  generalize dot (row s src) (MT (row β dst)) = u
  cases p <;> cases q <;> cases t <;> cases u <;> rfl

/-- A fold of such steps on the state is the fold of the transposed steps,
last first, on the mask. -/
theorem foldl_dot (dst src : Nat → Nat) (M MT : Nat → Word → Word)
    (hM : ∀ k x y, dot (M k x) y = dot x (MT k y)) (l : List Nat) :
    ∀ s β : State,
      dotS (l.foldl (fun s k => setRow s (dst k) (row s (dst k) ^^^ M k (row s (src k)))) s) β
        = dotS s (l.reverse.foldl
            (fun β k => setRow β (src k) (row β (src k) ^^^ MT k (row β (dst k)))) β) := by
  induction l with
  | nil => intro s β; rfl
  | cons k l ih =>
    intro s β
    simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
    rw [ih, step_dot (dst k) (src k) (M k) (MT k) (hM k)]

/-- Leak on masks: the transposed steps, last first. -/
def leakT (r : Nat) (β : State) : State :=
  (List.range 8).reverse.foldl (fun β k =>
    setRow β k (row β k ^^^ movedT (row β (k + jump)) (leak.getD k []) (leakDrift.getD k (0, 0)) r)) β

/-- Spread on masks: the transposed steps, last first. -/
def spreadT (r : Nat) (β : State) : State :=
  (List.range 8).reverse.foldl (fun β i =>
    setRow β i (row β i ^^^ movedT (row β i) (spread.getD i []) (spreadDrift.getD i (0, 0)) r)) β

/-- Leak: the output mask `β` is the input mask `leakT r β`, for every state. -/
theorem leakStep_dot (r : Nat) (s β : State) :
    dotS (leakStep r s) β = dotS s (leakT r β) :=
  foldl_dot (fun k => k + jump) (fun k => k)
    (fun k w => moved w (leak.getD k []) (leakDrift.getD k (0, 0)) r)
    (fun k w => movedT w (leak.getD k []) (leakDrift.getD k (0, 0)) r)
    (fun _ x y => dot_moved x y _ _ r) _ s β

/-- Spread: the output mask `β` is the input mask `spreadT r β`, for every state. -/
theorem spreadStep_dot (r : Nat) (s β : State) :
    dotS (spreadStep r s) β = dotS s (spreadT r β) :=
  foldl_dot (fun k => k) (fun k => k)
    (fun k w => moved w (spread.getD k []) (spreadDrift.getD k (0, 0)) r)
    (fun k w => movedT w (spread.getD k []) (spreadDrift.getD k (0, 0)) r)
    (fun _ x y => dot_moved x y _ _ r) _ s β

/-- The round constant of round `r` as a state. -/
def constState (r : Nat) : State := Vector.ofFn (rc r)

theorem dotS_xorState (s d β : State) : dotS (xorState s d) β = (dotS s β ^^ dotS d β) := by
  unfold dotS
  simp only [row_xorState, dot_xor_left]
  generalize dot (row s 0) (row β 0) = p0; generalize dot (row s 1) (row β 1) = p1
  generalize dot (row s 2) (row β 2) = p2; generalize dot (row s 3) (row β 3) = p3
  generalize dot (row s 4) (row β 4) = p4; generalize dot (row s 5) (row β 5) = p5
  generalize dot (row s 6) (row β 6) = p6; generalize dot (row s 7) (row β 7) = p7
  generalize dot (row d 0) (row β 0) = q0; generalize dot (row d 1) (row β 1) = q1
  generalize dot (row d 2) (row β 2) = q2; generalize dot (row d 3) (row β 3) = q3
  generalize dot (row d 4) (row β 4) = q4; generalize dot (row d 5) (row β 5) = q5
  generalize dot (row d 6) (row β 6) = q6; generalize dot (row d 7) (row β 7) = q7
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;>
    cases p6 <;> cases p7 <;> simp

/-- Add constant: the mask is unchanged; the sign flips by a bit that does
not depend on the state. -/
theorem addConstant_dot (r : Nat) (s β : State) :
    dotS (addConstant r s) β = (dotS s β ^^ dotS (constState r) β) := by
  have e : addConstant r s = xorState s (constState r) := by
    apply ext_get
    intro i
    simp [addConstant, xorState, constState, get_ofFn]
  rw [e, dotS_xorState]

/-- The three steps after hunt, together: the output mask `β` is the input
mask `leakT r (spreadT r β)`, up to a sign that does not depend on the state. -/
theorem afterHunt_dot (r : Nat) (s β : State) :
    dotS (addConstant r (spreadStep r (leakStep r s))) β
      = (dotS s (leakT r (spreadT r β)) ^^ dotS (constState r) β) := by
  rw [addConstant_dot, spreadStep_dot, leakStep_dot]

end PheroHash
