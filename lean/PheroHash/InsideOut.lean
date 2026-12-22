import PheroHash.Degree
import PheroHash.Inverse

/-!
# Inside-out zero sums over 4 rounds of PH-32.unconfirmed

**What is proven.** Fix any state `m₀` and any 42 directions that change
only rows 3, 5 and 7. Over the 2^42 middle states `m` they span from `m₀`,
take the input `x = R_r⁻¹ (R_{r+1}⁻¹ m)` (two rounds backwards) and the
output `y = R_{r+3} (R_{r+2} m)` (two rounds forwards), so that `y` is
`x` after the four rounds `r .. r+3`. Then the XOR of all the inputs is
zero and the XOR of all the outputs is zero, in every row, for every
start round `r` (`inside_out`). That is a zero-sum partition of 4 rounds
of the permutation, built from the middle.

**How.** The degree rules of `Degree.lean`, applied with only rows 3, 5
and 7 varying, bound two rounds forwards by 41 (`fwd2`); the same rules
for the inverse round (κ⁻¹ has degree 5) bound two rounds backwards by
35 (`bwd2`). Both are below 42, so both sides sum to zero
(`Degree.zero_sum`).

**What this is.** An attacker's tool, and an upper bound on security
only: it proves 4 of the 44 rounds have this structure. It says nothing
about 5 or more rounds; with these rules a third round in either
direction already gives a bound above 127, from any choice of rows.
-/

namespace PheroHash.InsideOut

open PheroHash PheroHash.Degree

/-! ## κ⁻¹ as a list of monomials -/

/-- The monomials of κ⁻¹: row `i` of `reactInv u` is the XOR over these
terms of the AND of the rows `i + k`. -/
def invTerms : List (List Nat) :=
  [[0], [2, 3], [1, 2, 3], [4], [1, 4], [3, 4], [1, 3, 4], [2, 5], [1, 2, 5], [2, 3, 5],
   [1, 2, 3, 5], [4, 5], [1, 4, 5], [3, 4, 5], [1, 3, 4, 5], [6], [1, 6], [3, 6], [1, 3, 6],
   [5, 6], [1, 5, 6], [3, 5, 6], [1, 3, 5, 6], [2, 7], [1, 2, 7], [2, 3, 7], [1, 2, 3, 7],
   [4, 7], [1, 4, 7], [3, 4, 7], [1, 3, 4, 7], [2, 5, 7], [1, 2, 5, 7], [2, 3, 5, 7],
   [1, 2, 3, 5, 7], [4, 5, 7], [1, 4, 5, 7], [3, 4, 5, 7], [1, 3, 4, 5, 7]]

def monom (u : State) (i : Nat) : List Nat → Word
  | [] => ~~~ 0
  | k :: t => row u (i + k) &&& monom u i t

def poly (u : State) (i : Nat) : List (List Nat) → Word
  | [] => 0
  | t :: ts => monom u i t ^^^ poly u i ts

theorem get_eq_row (u : State) (j : Fin 8) : u.get j = row u j.val := by
  simp [row, Vector.getD, Nat.mod_eq_of_lt j.isLt, Vector.get]

theorem row_ofFn (f : Fin 8 → Word) (i : Nat) (hi : i < 8) : row (Vector.ofFn f) i = f ⟨i, hi⟩ := by
  simp [row, Vector.getD, Nat.mod_eq_of_lt hi, hi]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem row_reactInv (u : State) (i : Nat) (hi : i < 8) :
    row (reactInv u) i = poly u i invTerms := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [reactInv, row_ofFn _ _ (by decide)]
    simp only [get_eq_row, poly, monom, invTerms]
    simp only [Fin.isValue, Fin.reduceAdd, Fin.val_add, Nat.reduceAdd, Nat.reduceMod, show ((0 : Fin 8) : Nat) = 0 from rfl, show ((1 : Fin 8) : Nat) = 1 from rfl, show ((2 : Fin 8) : Nat) = 2 from rfl, show ((3 : Fin 8) : Nat) = 3 from rfl, show ((4 : Fin 8) : Nat) = 4 from rfl, show ((5 : Fin 8) : Nat) = 5 from rfl, show ((6 : Fin 8) : Nat) = 6 from rfl, show ((7 : Fin 8) : Nat) = 7 from rfl]
    try simp only [show row u 8 = row u 0 by simp [row], show row u 9 = row u 1 by simp [row], show row u 10 = row u 2 by simp [row], show row u 11 = row u 3 by simp [row], show row u 12 = row u 4 by simp [row], show row u 13 = row u 5 by simp [row], show row u 14 = row u 6 by simp [row]]
    generalize row u 0 = a0; generalize row u 1 = a1; generalize row u 2 = a2
    generalize row u 3 = a3; generalize row u 4 = a4; generalize row u 5 = a5
    generalize row u 6 = a6; generalize row u 7 = a7
    bv_decide

/-! ## Degree rules for κ⁻¹ -/

def monoDeg (ds : List Nat) (i : Nat) : List Nat → Nat
  | [] => 0
  | k :: t => ds.getD ((i + k) % 8) 0 + monoDeg ds i t

def polyDeg (ds : List Nat) (i : Nat) : List (List Nat) → Nat
  | [] => 0
  | t :: ts => max (monoDeg ds i t) (polyDeg ds i ts)

theorem deg_mono (ds : List Nat) (F : State → State) (h : Rows ds F) (i : Nat) :
    ∀ t, DegLe (monoDeg ds i t) (fun x => monom (F x) i t) := by
  intro t
  induction t with
  | nil => exact Degree.const _ _
  | cons k t ih =>
    exact Degree.and _ _ _ _ _ (getD_lt ds F h (i + k)) ih (Nat.le_refl _)

theorem deg_poly (ds : List Nat) (F : State → State) (h : Rows ds F) (i : Nat) :
    ∀ ts, DegLe (polyDeg ds i ts) (fun x => poly (F x) i ts) := by
  intro ts
  induction ts with
  | nil => exact Degree.const _ _
  | cons t ts ih =>
    apply Degree.xor
    · exact Degree.mono _ _ _ (deg_mono ds F h i t) (Nat.le_max_left _ _)
    · exact Degree.mono _ _ _ ih (Nat.le_max_right _ _)

def reactInvDeg (ds : List Nat) : List Nat := (List.range 8).map fun i => polyDeg ds i invTerms

theorem rows_reactInv (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (reactInvDeg ds) (fun x => reactInv (F x)) := by
  intro i hi
  simp only [reactInvDeg, getD_tab _ i hi]
  have e : (fun x => row (reactInv (F x)) i) = fun x => poly (F x) i invTerms := by
    funext x; exact row_reactInv _ i hi
  rw [e]
  exact deg_poly ds F h i invTerms

/-! ## Degree rules for the other inverse steps -/

def huntsInvDeg (ds : List Nat) : List Nat := hunts.reverse.foldl huntDeg ds

theorem rows_huntInv (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (huntsInvDeg ds) (fun x => huntInv (F x)) :=
  rows_fold (fun b s => LinTrail.huntStep b s) huntDeg rows_hunt1 hunts.reverse ds F h

def leaksInvDeg (ds : List Nat) : List Nat := (List.range 8).reverse.foldl leakDeg ds

theorem rows_leakInv (r : Nat) (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (leaksInvDeg ds) (fun x => leakInv r (F x)) :=
  rows_fold (fun k s => leakOne r s k) leakDeg (rows_leak1 r) (List.range 8).reverse ds F h

theorem spreadRow_xor (i r : Nat) (u v : Word) :
    spreadRow i r (u ^^^ v) = spreadRow i r u ^^^ spreadRow i r v := by
  simp only [spreadRow, moved_xor]
  generalize moved u (spread.getD i []) (spreadDrift.getD i (0, 0)) r = p
  generalize moved v (spread.getD i []) (spreadDrift.getD i (0, 0)) r = q
  bv_decide

theorem rows_spreadInv1 (r : Nat) (i : Nat) (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (spreadDeg ds i) (fun x => spreadOneInv r (F x) i) := by
  simp only [spreadDeg, spreadOneInv]
  apply rows_set _ _ _ _ _ h
  exact lin (fun w => spreadRow i r (spreadRow i r (spreadRow i r w)))
    (fun u v => by simp only [spreadRow_xor]) _ _ (getD_lt ds F h i)

def spreadsInvDeg (ds : List Nat) : List Nat := (List.range 8).reverse.foldl spreadDeg ds

theorem rows_spreadInv (r : Nat) (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (spreadsInvDeg ds) (fun x => spreadInv r (F x)) :=
  rows_fold (fun i s => spreadOneInv r s i) spreadDeg (rows_spreadInv1 r) (List.range 8).reverse
    ds F h

/-- Degrees after one inverse round. -/
def roundInvDeg (ds : List Nat) : List Nat :=
  reactInvDeg (huntsInvDeg (leaksInvDeg (spreadsInvDeg ds)))

theorem rows_roundInv (r : Nat) (ds : List Nat) (F : State → State) (h : Rows ds F) :
    Rows (roundInvDeg ds) (fun x => roundInv r (F x)) :=
  rows_reactInv _ _ (rows_huntInv _ _ (rows_leakInv r _ _ (rows_spreadInv r _ _
    (rows_const r _ _ h))))

/-! ## Only rows 3, 5 and 7 vary -/

def free (i : Nat) : Bool := i = 3 || i = 5 || i = 7

/-- Rows 3, 5, 7 from `x`, the others from `m₀`. -/
def restrict (m0 x : State) : State :=
  Vector.ofFn fun i => if free i.val then x.get i else m0.get i

theorem row_restrict (m0 x : State) (i : Nat) (hi : i < 8) :
    row (restrict m0 x) i = if free i then row x i else row m0 i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [row, restrict, free, Vector.getD] <;> rfl

def ds0 : List Nat := [0, 0, 0, 1, 0, 1, 0, 1]

theorem rows_restrict (m0 : State) : Rows ds0 (restrict m0) := by
  intro i hi
  have e : (fun x => row (restrict m0 x) i) = fun x => if free i then row x i else row m0 i := by
    funext x; exact row_restrict m0 x i hi
  rw [e]
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [free, ds0] <;>
    first
    | exact Degree.const _ _
    | (intro a x y
       simp only [der, row_xorState]
       generalize row x _ = u; generalize row y _ = v; generalize row a _ = w
       bv_decide)

theorem fwd2 : roundDeg (roundDeg ds0) = [10, 15, 41, 31, 41, 31, 10, 21] := by decide

theorem bwd2 : roundInvDeg (roundInvDeg ds0) = [35, 29, 35, 34, 33, 34, 33, 29] := by decide

/-! ## The middle set -/

/-- A direction that changes only rows 3, 5 and 7. -/
def Free (a : State) : Prop := ∀ i, i < 8 → free i = false → row a i = 0

theorem restrict_xor (m0 x a : State) (hx : restrict m0 x = x) (ha : Free a) :
    restrict m0 (xorState x a) = xorState x a := by
  apply ext_rows
  intro i hi
  rw [row_restrict _ _ i hi]
  cases q : free i
  · simp only [Bool.false_eq_true, ite_false, row_xorState, ha i hi q]
    rw [← hx, row_restrict _ _ i hi, q]
    simp
  · simp

theorem span_restrict (m0 : State) (as : List State) (ha : ∀ a ∈ as, Free a) :
    ∀ x, restrict m0 x = x → ∀ p ∈ span as x, restrict m0 p = p := by
  induction as with
  | nil => intro x hx p hp; simp [span] at hp; rw [hp]; exact hx
  | cons a as ih =>
    intro x hx p hp
    simp only [span, List.mem_append] at hp
    have ha' : ∀ b ∈ as, Free b := fun b hb => ha b (by simp [hb])
    rcases hp with hp | hp
    · exact ih ha' x hx p hp
    · exact ih ha' _ (restrict_xor m0 x a hx (ha a (by simp))) p hp

theorem restrict_self (m0 : State) : restrict m0 m0 = m0 := by
  apply ext_rows
  intro i hi
  rw [row_restrict _ _ i hi]
  split <;> rfl

theorem xsum_congr (F G : State → Word) : ∀ (l : List State), (∀ p ∈ l, F p = G p) →
    xsum F l = xsum G l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p l ih =>
    intro h
    simp only [xsum]
    rw [h p (by simp), ih (fun q hq => h q (by simp [hq]))]

/-! ## The theorem -/

/-- The output is the input after the four rounds `r .. r+3`. -/
theorem four_rounds (r : Nat) (m : State) :
    round (r + 3) (round (r + 2) (round (r + 1) (round r (roundInv r (roundInv (r + 1) m))))) =
      round (r + 3) (round (r + 2) m) := by
  rw [round_roundInv, round_roundInv]

/-- **Inside-out zero sums over 4 rounds.** For any start round `r`, any
middle state `m₀` and any 42 directions that change only rows 3, 5 and 7,
the inputs `R_r⁻¹ (R_{r+1}⁻¹ m)` and the outputs `R_{r+3} (R_{r+2} m)` of
the 2^42 middle states `m` both XOR to zero, in every row. -/
theorem inside_out (r : Nat) (m0 : State) (as : List State) (hl : as.length = 42)
    (ha : ∀ a ∈ as, Free a) (i : Nat) (hi : i < 8) :
    xsum (fun m => row (roundInv r (roundInv (r + 1) m)) i) (span as m0) = 0 ∧
    xsum (fun m => row (round (r + 3) (round (r + 2) m)) i) (span as m0) = 0 := by
  have hp := span_restrict m0 as ha m0 (restrict_self m0)
  constructor
  · rw [xsum_congr _ (fun m => row (roundInv r (roundInv (r + 1) (restrict m0 m))) i) _
      (fun p q => by rw [hp p q])]
    have k := rows_roundInv r _ _ (rows_roundInv (r + 1) _ _ (rows_restrict m0)) i hi
    rw [bwd2] at k
    apply zero_sum 41 _ as m0 _ hl
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Degree.mono _ _ _ k (by decide)
  · rw [xsum_congr _ (fun m => row (round (r + 3) (round (r + 2) (restrict m0 m))) i) _
      (fun p q => by rw [hp p q])]
    have k := rows_round (r + 3) _ _ (rows_round (r + 2) _ _ (rows_restrict m0)) i hi
    rw [fwd2] at k
    apply zero_sum 41 _ as m0 _ hl
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Degree.mono _ _ _ k (by decide)

end PheroHash.InsideOut
