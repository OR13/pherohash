import PheroHash.Trail
import PheroHash.LinTrail

/-!
# An upper bound on the algebraic degree of PH-32.unconfirmed's rounds

**What is proven.** Seen as polynomials in the 128 input bits, every
output bit of one round has degree at most 12 (`one_round`), and every
output bit of two rounds in a row has degree at most 108
(`two_rounds_degree`), for every start round. So the XOR of the outputs
of two rounds over any 109 directions is zero (`two_rounds_zero_sum`):
a zero sum that certainly exists.

**What this is, and is not.** It is an *upper* bound: it proves how far
this attack certainly reaches, not where it stops. From three rounds on
the bound given by the same rules is above 127, the degree no
permutation of 128 bits exceeds, so the rules say nothing more. A
*lower* bound on the degree of the 44 rounds, which is what would rule
zero sums out, is not proven here and no direct way to prove one for a
128-bit permutation is known to this project.

Degree is defined by derivatives, which is the property a zero sum
uses: `DegLe d F` says that every derivative of `F` in `d + 1` directions
is zero. No polynomials are needed.
-/

namespace PheroHash.Degree

open PheroHash PheroHash.Trail

/-! ## Degree, by derivatives -/

/-- The derivative of `F` in direction `a`. -/
def der (a : State) (F : State → Word) (x : State) : Word := F x ^^^ F (xorState x a)

/-- `F` has degree at most `d`: degree 0 is constant, and degree at most
`d + 1` is every derivative having degree at most `d`. -/
def DegLe : Nat → (State → Word) → Prop
  | 0, F => ∀ x y, F x = F y
  | d + 1, F => ∀ a, DegLe d (der a F)

theorem der_const (F : State → Word) (h : DegLe 0 F) (a : State) : der a F = fun _ => 0 := by
  funext x
  simp only [der]
  rw [h (xorState x a) x]
  generalize F x = w
  bv_decide

theorem const (c : Word) : ∀ d, DegLe d (fun _ => c) := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
    intro a
    have e : der a (fun _ => c) = fun _ => 0 ^^^ 0 := by
      funext x; simp only [der]; bv_decide
    have z : der a (fun _ : State => c) = fun _ => (0 : Word) := by
      funext x; simp only [der]; bv_decide
    rw [z]
    have k : ∀ d, DegLe d (fun _ : State => (0 : Word)) := by
      intro d
      induction d with
      | zero => intro _ _; rfl
      | succ d ih2 =>
        intro b
        have z2 : der b (fun _ : State => (0 : Word)) = fun _ => (0 : Word) := by
          funext x; simp only [der]; bv_decide
        rw [z2]; exact ih2
    exact k d

theorem succ : ∀ (d : Nat) (F : State → Word), DegLe d F → DegLe (d + 1) F := by
  intro d
  induction d with
  | zero =>
    intro F h a
    rw [der_const F h a]
    intro _ _; rfl
  | succ d ih =>
    intro F h a
    exact ih _ (h a)

theorem mono (d n : Nat) (F : State → Word) (h : DegLe d F) (hn : d ≤ n) : DegLe n F := by
  induction n with
  | zero =>
    have e : d = 0 := by omega
    subst e; exact h
  | succ n ih =>
    by_cases q : d = n + 1
    · subst q; exact h
    · exact succ _ _ (ih (by omega))

theorem xor : ∀ (d : Nat) (F G : State → Word), DegLe d F → DegLe d G →
    DegLe d (fun x => F x ^^^ G x) := by
  intro d
  induction d with
  | zero =>
    intro F G hF hG x y
    simp only
    rw [hF x y, hG x y]
  | succ d ih =>
    intro F G hF hG a
    have e : der a (fun x => F x ^^^ G x) = fun x => der a F x ^^^ der a G x := by
      funext x
      simp only [der]
      generalize F x = p; generalize F (xorState x a) = q
      generalize G x = u; generalize G (xorState x a) = v
      bv_decide
    rw [e]
    exact ih _ _ (hF a) (hG a)

/-- A map that respects XOR keeps the degree. -/
theorem lin (M : Word → Word) (hM : ∀ u v, M (u ^^^ v) = M u ^^^ M v) :
    ∀ (d : Nat) (F : State → Word), DegLe d F → DegLe d (fun x => M (F x)) := by
  intro d
  induction d with
  | zero =>
    intro F hF x y
    simp only
    rw [hF x y]
  | succ d ih =>
    intro F hF a
    have e : der a (fun x => M (F x)) = fun x => M (der a F x) := by
      funext x
      simp only [der]
      rw [hM]
    rw [e]
    exact ih _ (hF a)

theorem not : ∀ (d : Nat) (F : State → Word), DegLe d F → DegLe d (fun x => ~~~ F x) := by
  intro d
  cases d with
  | zero =>
    intro F hF x y
    simp only
    rw [hF x y]
  | succ d =>
    intro F hF a
    have e : der a (fun x => ~~~ F x) = der a F := by
      funext x
      simp only [der]
      generalize F x = p; generalize F (xorState x a) = q
      bv_decide
    rw [e]
    exact hF a

theorem zero_fun (F : State → Word) (h : ∀ x, F x = 0) (n : Nat) : DegLe n F := by
  have e : F = fun _ => 0 := funext h
  rw [e]
  exact const 0 n

/-- **The degree of a product is at most the sum of the degrees.** -/
theorem and : ∀ (n d e : Nat) (F G : State → Word), DegLe d F → DegLe e G → d + e ≤ n →
    DegLe n (fun x => F x &&& G x) := by
  intro n
  induction n with
  | zero =>
    intro d e F G hF hG hn
    have e1 : d = 0 := by omega
    have e2 : e = 0 := by omega
    subst e1; subst e2
    intro x y
    simp only
    rw [hF x y, hG x y]
  | succ n ih =>
    intro d e F G hF hG hn a
    have id : der a (fun x => F x &&& G x) = fun x =>
        (fun x => (fun x => der a F x &&& G x) x ^^^ (fun x => F x &&& der a G x) x) x ^^^
          (fun x => der a F x &&& der a G x) x := by
      funext x
      simp only [der]
      generalize F x = p; generalize F (xorState x a) = q
      generalize G x = u; generalize G (xorState x a) = v
      bv_decide
    rw [id]
    have t1 : DegLe n (fun x => der a F x &&& G x) := by
      cases d with
      | zero =>
        apply zero_fun
        intro x
        rw [der_const F hF a]
        bv_decide
      | succ d' => exact ih d' e _ _ (hF a) hG (by omega)
    have t2 : DegLe n (fun x => F x &&& der a G x) := by
      cases e with
      | zero =>
        apply zero_fun
        intro x
        rw [der_const G hG a]
        bv_decide
      | succ e' => exact ih d e' _ _ hF (hG a) (by omega)
    have t3 : DegLe n (fun x => der a F x &&& der a G x) := by
      cases d with
      | zero =>
        apply zero_fun
        intro x
        rw [der_const F hF a]
        bv_decide
      | succ d' =>
        cases e with
        | zero =>
          apply zero_fun
          intro x
          rw [der_const G hG a]
          bv_decide
        | succ e' => exact ih d' e' _ _ (hF a) (hG a) (by omega)
    exact xor n _ _ (xor n _ _ t1 t2) t3

/-! ## Zero sums -/

/-- The points `x ⊕ (a sum of some of the directions)`. -/
def span : List State → State → List State
  | [], x => [x]
  | a :: as, x => span as x ++ span as (xorState x a)

/-- The XOR of `F` over a list of points. -/
def xsum (F : State → Word) : List State → Word
  | [] => 0
  | p :: l => F p ^^^ xsum F l

theorem xsum_append (F : State → Word) (l m : List State) :
    xsum F (l ++ m) = xsum F l ^^^ xsum F m := by
  induction l with
  | nil => simp [xsum]
  | cons p l ih =>
    simp only [List.cons_append, xsum, ih]
    generalize F p = u; generalize xsum F l = v; generalize xsum F m = w
    bv_decide

theorem xor_swap (x a b : State) : xorState (xorState x b) a = xorState (xorState x a) b := by
  apply ext_rows
  intro i _
  simp only [row_xorState]
  generalize row x i = u; generalize row a i = v; generalize row b i = w
  bv_decide

theorem span_shift (as : List State) : ∀ (x a : State),
    span as (xorState x a) = (span as x).map (fun p => xorState p a) := by
  induction as with
  | nil => intro x a; rfl
  | cons b as ih =>
    intro x a
    simp only [span, List.map_append]
    rw [ih x a, ← xor_swap x a b, ih (xorState x b) a]

theorem xsum_map (F : State → Word) (a : State) (l : List State) :
    xsum F (l.map fun p => xorState p a) = xsum (fun p => F (xorState p a)) l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, xsum, ih]

theorem xsum_der (F : State → Word) (a : State) (l : List State) :
    xsum F l ^^^ xsum (fun p => F (xorState p a)) l = xsum (der a F) l := by
  induction l with
  | nil => simp [xsum]
  | cons p l ih =>
    simp only [xsum, der, ← ih]
    generalize F p = u; generalize F (xorState p a) = v
    generalize xsum F l = w; generalize xsum (fun p => F (xorState p a)) l = z
    bv_decide

/-- **A function of degree at most `d` sums to zero over any `d + 1`
directions**, from any starting point. -/
theorem zero_sum : ∀ (d : Nat) (F : State → Word) (as : List State) (x : State),
    DegLe d F → as.length = d + 1 → xsum F (span as x) = 0 := by
  intro d
  induction d with
  | zero =>
    intro F as x h hl
    match as, hl with
    | [a], _ =>
      simp only [span, List.cons_append, List.nil_append, xsum]
      rw [h (xorState x a) x]
      generalize F x = u
      bv_decide
  | succ d ih =>
    intro F as x h hl
    match as, hl with
    | a :: as, hl =>
      simp only [span]
      rw [xsum_append, span_shift, xsum_map, xsum_der]
      exact ih _ as x (h a) (by simpa using hl)

/-! ## The degrees of the rows through a round -/

/-- Row `i` of `F` has degree at most the `i`-th entry of `ds`. -/
def Rows (ds : List Nat) (F : State → State) : Prop :=
  ∀ i, i < 8 → DegLe (ds.getD i 0) (fun x => row (F x) i)

/-- The list `ds` with entry `k` replaced by `v`. -/
def upd (ds : List Nat) (k v : Nat) : List Nat :=
  (List.range 8).map fun i => if i = k then v else ds.getD i 0

theorem getD_tab (f : Nat → Nat) (i : Nat) (hi : i < 8) :
    ((List.range 8).map f).getD i 0 = f i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The inputs themselves: every row has degree at most 1. -/
theorem rows_id : Rows [1, 1, 1, 1, 1, 1, 1, 1] (fun x => x) := by
  intro i hi
  have e : [1, 1, 1, 1, 1, 1, 1, 1].getD i 0 = 1 := by
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [e]
  intro a x y
  simp only [der, row_xorState]
  generalize row x i = u; generalize row y i = v; generalize row a i = w
  bv_decide

/-- Degrees after React. -/
def reactDeg (ds : List Nat) : List Nat :=
  (List.range 8).map fun i =>
    max (ds.getD i 0) (max (ds.getD ((i + 1) % 8) 0 + ds.getD ((i + 2) % 8) 0)
      (ds.getD ((i + 1) % 8) 0 + ds.getD ((i + 3) % 8) 0 + ds.getD ((i + 4) % 8) 0))

theorem row_mod (s : State) (i : Nat) : row s i = row s (i % 8) := by
  simp [row]

theorem rows_react (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (reactDeg ds) (fun x => react (F x)) := by
  intro i hi
  simp only [reactDeg, getD_tab _ i hi]
  have e : (fun x => row (react (F x)) i) = fun x =>
      (fun x => row (F x) i ^^^ (~~~ row (F x) ((i + 1) % 8) &&& row (F x) ((i + 2) % 8))) x ^^^
        ((fun x => ~~~ row (F x) ((i + 1) % 8) &&& ~~~ row (F x) ((i + 3) % 8)) x &&&
          row (F x) ((i + 4) % 8)) := by
    funext x
    rw [row_react _ i hi, row_mod _ (i + 1), row_mod _ (i + 2), row_mod _ (i + 3),
      row_mod _ (i + 4)]
  rw [e]
  have m1 : (i + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
  have m2 : (i + 2) % 8 < 8 := Nat.mod_lt _ (by decide)
  have m3 : (i + 3) % 8 < 8 := Nat.mod_lt _ (by decide)
  have m4 : (i + 4) % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize hA : ds.getD i 0 = A
  generalize hB : ds.getD ((i + 1) % 8) 0 = B
  generalize hC : ds.getD ((i + 2) % 8) 0 = C
  generalize hD : ds.getD ((i + 3) % 8) 0 = D
  generalize hE : ds.getD ((i + 4) % 8) 0 = E
  have h0 := h i hi
  have h1 := h _ m1
  have h2 := h _ m2
  have h3 := h _ m3
  have h4 := h _ m4
  rw [hA] at h0; rw [hB] at h1; rw [hC] at h2; rw [hD] at h3; rw [hE] at h4
  apply xor
  · apply xor
    · exact mono _ _ _ h0 (by omega)
    · exact and _ B C _ _ (not _ _ h1) h2 (by omega)
  · apply and _ (B + D) E _ _ _ h4 (by omega)
    exact and _ B D _ _ (not _ _ h1) (not _ _ h3) (Nat.le_refl _)

/-- Degrees after one hunt. -/
def huntDeg (ds : List Nat) (h : Hunt) : List Nat :=
  upd ds (h.prey % 8)
    (max (ds.getD (h.prey % 8) 0) (ds.getD (h.pred % 8) 0 + ds.getD (h.other % 8) 0))

theorem rows_set (ds : List Nat) (F : State → State) (G : State → Word) (k v : Nat)
    (h : Rows ds F) (hG : DegLe v G) :
    Rows (upd ds (k % 8) v) (fun x => setRow (F x) k (G x)) := by
  intro i hi
  simp only [upd, getD_tab _ i hi]
  by_cases q : i = k % 8
  · rw [ite_eq_left q]
    have e : (fun x => row (setRow (F x) k (G x)) i) = G := by
      funext x
      rw [row_setRow, ite_eq_left (by rw [q]; simp)]
    rw [e]; exact hG
  · rw [ite_eq_right q]
    have e : (fun x => row (setRow (F x) k (G x)) i) = fun x => row (F x) i := by
      funext x
      rw [row_setRow, ite_eq_right (by rw [Nat.mod_eq_of_lt hi]; exact fun c => q c.symm)]
    rw [e]; exact h i hi

/-- A list of steps, each with its rule for the degrees. -/
theorem rows_fold {β : Type} (step : β → State → State) (dstep : List Nat → β → List Nat)
    (h1 : ∀ b ds F, Rows ds F → Rows (dstep ds b) (fun x => step b (F x))) :
    ∀ (l : List β) (ds : List Nat) (F : State → State), Rows ds F →
      Rows (l.foldl dstep ds) (fun x => l.foldl (fun s b => step b s) (F x)) := by
  intro l
  induction l with
  | nil => intro ds F h; exact h
  | cons b l ih =>
    intro ds F h
    simp only [List.foldl_cons]
    exact ih _ _ (h1 b ds F h)

theorem getD_lt (ds : List Nat) (F : State → State) (h : Rows ds F) (j : Nat) :
    DegLe (ds.getD (j % 8) 0) (fun x => row (F x) j) := by
  have e : (fun x => row (F x) j) = fun x => row (F x) (j % 8) := by
    funext x; exact row_mod _ _
  rw [e]
  exact h _ (Nat.mod_lt _ (by decide))

theorem rows_hunt1 (b : Hunt) (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (huntDeg ds b) (fun x => LinTrail.huntStep b (F x)) := by
  simp only [huntDeg, LinTrail.huntStep]
  apply rows_set _ _ _ _ _ h
  apply xor
  · exact mono _ _ _ (getD_lt ds F h b.prey) (Nat.le_max_left _ _)
  · apply and _ (ds.getD (b.pred % 8) 0) (ds.getD (b.other % 8) 0) _ _ _ _ (Nat.le_max_right _ _)
    · exact lin (fun w => move w b.pm) (fun u v => move_xor u v _) _ _ (getD_lt ds F h b.pred)
    · exact not _ _ (lin (fun w => move w b.om) (fun u v => move_xor u v _) _ _
        (getD_lt ds F h b.other))

/-- Degrees after Hunt. -/
def huntsDeg (ds : List Nat) : List Nat := hunts.foldl huntDeg ds

theorem rows_hunt (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (huntsDeg ds) (fun x => hunt (F x)) := by
  have k := rows_fold (fun b s => LinTrail.huntStep b s) huntDeg rows_hunt1 hunts ds F h
  simpa [huntsDeg, LinTrail.hunt_steps] using k

/-- Degrees after one step of Leak: row `k` leaks into row `k + jump`. -/
def leakDeg (ds : List Nat) (k : Nat) : List Nat :=
  upd ds ((k + jump) % 8) (max (ds.getD ((k + jump) % 8) 0) (ds.getD (k % 8) 0))

theorem rows_leak1 (r : Nat) (k : Nat) (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (leakDeg ds k) (fun x => setRow (F x) (k + jump)
      (row (F x) (k + jump) ^^^ moved (row (F x) k) (leak.getD k []) (leakDrift.getD k (0, 0)) r)) := by
  simp only [leakDeg]
  apply rows_set _ _ _ _ _ h
  apply xor
  · exact mono _ _ _ (getD_lt ds F h (k + jump)) (Nat.le_max_left _ _)
  · exact mono _ _ _ (lin (fun w => moved w _ _ r) (fun u v => moved_xor u v _ _ _) _ _
      (getD_lt ds F h k)) (Nat.le_max_right _ _)

def leaksDeg (ds : List Nat) : List Nat := (List.range 8).foldl leakDeg ds

theorem rows_leak (r : Nat) (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (leaksDeg ds) (fun x => leakStep r (F x)) :=
  rows_fold (fun k s => setRow s (k + jump)
      (row s (k + jump) ^^^ moved (row s k) (leak.getD k []) (leakDrift.getD k (0, 0)) r))
    leakDeg (rows_leak1 r) (List.range 8) ds F h

/-- Spread XORs a row with moved copies of itself: the degree stays. -/
def spreadDeg (ds : List Nat) (i : Nat) : List Nat := upd ds (i % 8) (ds.getD (i % 8) 0)

theorem rows_spread1 (r : Nat) (i : Nat) (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (spreadDeg ds i) (fun x => setRow (F x) i
      (row (F x) i ^^^ moved (row (F x) i) (spread.getD i []) (spreadDrift.getD i (0, 0)) r)) := by
  simp only [spreadDeg]
  apply rows_set _ _ _ _ _ h
  apply xor
  · exact getD_lt ds F h i
  · exact lin (fun w => moved w _ _ r) (fun u v => moved_xor u v _ _ _) _ _ (getD_lt ds F h i)

def spreadsDeg (ds : List Nat) : List Nat := (List.range 8).foldl spreadDeg ds

theorem rows_spread (r : Nat) (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (spreadsDeg ds) (fun x => spreadStep r (F x)) :=
  rows_fold (fun i s => setRow s i
      (row s i ^^^ moved (row s i) (spread.getD i []) (spreadDrift.getD i (0, 0)) r))
    spreadDeg (rows_spread1 r) (List.range 8) ds F h

def zeroState : State := Vector.replicate 8 0#16

theorem row_addConstant (r : Nat) (s : State) (i : Nat) :
    row (addConstant r s) i = row (addConstant r zeroState) i ^^^ row s i := by
  have e : s = xorState zeroState s := by
    apply ext_rows
    intro j hj
    rw [row_xorState]
    have z : row zeroState j = 0 := by
      have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [z]
    generalize row s j = w
    bv_decide
  conv => lhs; rw [e]
  rw [addConstant_xor, row_xorState]

theorem rows_const (r : Nat) (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows ds (fun x => addConstant r (F x)) := by
  intro i hi
  have e : (fun x => row (addConstant r (F x)) i) = fun x =>
      (fun _ => row (addConstant r zeroState) i) x ^^^ row (F x) i := by
    funext x; exact row_addConstant r _ i
  rw [e]
  exact xor _ _ _ (const _ _) (h i hi)

/-- Degrees after one round. -/
def roundDeg (ds : List Nat) : List Nat := spreadsDeg (leaksDeg (huntsDeg (reactDeg ds)))

/-- **One round multiplies the degrees by rule**: if the rows of `F` have
degrees at most `ds`, the rows of a round after `F` have degrees at most
`roundDeg ds`, for every round `r`. -/
theorem rows_round (r : Nat) (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (roundDeg ds) (fun x => round r (F x)) :=
  rows_const r _ _ (rows_spread r _ _ (rows_leak r _ _ (rows_hunt _ _ (rows_react _ _ h))))

theorem deg1 : roundDeg [1, 1, 1, 1, 1, 1, 1, 1] = [3, 6, 12, 9, 12, 9, 3, 6] := by decide

theorem deg2 : roundDeg [3, 6, 12, 9, 12, 9, 3, 6] = [27, 42, 108, 84, 108, 84, 27, 60] := by
  decide

/-- **One round has degree at most 12.** Every row of the state after one
round, as a function of the state before it. -/
theorem one_round (r : Nat) (i : Nat) (hi : i < 8) :
    DegLe 12 (fun x => row (round r x) i) := by
  have k := rows_round r _ _ rows_id i hi
  rw [deg1] at k
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mono _ _ _ k (by decide)

/-- **Two rounds in a row have degree at most 108**, for every start
round. -/
theorem two_rounds_degree (r : Nat) (i : Nat) (hi : i < 8) :
    DegLe 108 (fun x => row (round (r + 1) (round r x)) i) := by
  have k := rows_round (r + 1) _ _ (rows_round r _ _ rows_id) i hi
  rw [deg1, deg2] at k
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mono _ _ _ k (by decide)

/-- **Zero sums over two rounds.** For any 109 directions and any starting
state, the XOR of the outputs of two rounds over the 2^109 states
`x ⊕ (a sum of some of the directions)` is zero in every row. -/
theorem two_rounds_zero_sum (r : Nat) (as : List State) (x : State) (h : as.length = 109)
    (i : Nat) (hi : i < 8) :
    xsum (fun x => row (round (r + 1) (round r x)) i) (span as x) = 0 :=
  zero_sum 108 _ as x (two_rounds_degree r i hi) h

/-- The same for one round and 13 directions. -/
theorem one_round_zero_sum (r : Nat) (as : List State) (x : State) (h : as.length = 13)
    (i : Nat) (hi : i < 8) :
    xsum (fun x => row (round r x) i) (span as x) = 0 :=
  zero_sum 12 _ as x (one_round r i hi) h

end PheroHash.Degree
