import PheroHash.Trail
import PheroHash.ReactCells
import PheroHash.Integral.Witness

/-!
# The division property of PH-32.unconfirmed: no integral distinguisher found after 7 rounds

An integral distinguisher (a zero sum) takes a cube of inputs, every
value of some input bits with the others fixed, and finds an output bit
whose XOR over the cube is always zero. `Degree.lean` proves such zero
sums exist for two rounds. The *division property* is the standard
method for finding them: a cube is a set `k` of active input bits, and
a *division trail* follows how the products of active bits can spread
through the rounds. If no trail from `k` reaches the single output bit
`j`, the method proves bit `j` sums to zero over the cube; if a trail
exists, the method can show nothing about bit `j`.

**What is proven.** For every start round, every cube of 127 active
input bits (all but bit `i`) and every output bit `j`, a valid 7-round
division trail from the cube to bit `j` exists (`integral_seven`). So
this method finds no integral distinguisher on 7 or more rounds of the
44. A cube of fewer active bits lies inside one of these, and the method
can show even less for it.

**What it is not.** A statement about the method, not a proof that no
zero sum exists: other methods (exact monomial counting, other choices of
cube) are not covered. The method's own soundness (no trail implies a zero
sum) is the published theory, not proven here; only the existence of the
trails is.

**The model** (conventional bit-based division property). A set of bits
is a `State`, bit `p` of row `i` being bit `16 i + p`. For a function
`f` on a few bits, `k → k'` when some monomial `x^u` with `u ⊇ k` appears
in the polynomial of the product of `f`'s output bits in `k'`: κ on each
cell, and on each hunt the three bits (pred, other, prey) of each prey
position, `prey ^= pred AND NOT other`, the bits outside the hunt staying
the same (`k ⊆ k'`). The linear part of a round (leak, spread, both
linear by `Linear.lean`) takes `k` to `k'` when `|k'| = |u|` for some
`u ⊇ k` and the submatrix of the layer with rows `k'` and columns `u` is
invertible: exactly when `x^u` appears in the product of the output bits
in `k'`. Round constants do not change division trails.

Everything is checked by `native_decide`, which trusts the compiler.
The trails come from `tools/integral.py` (`Integral/Witness.lean`): five
rounds from the cube down to a single bit, written out; the last two
rounds, from that bit to every output bit, are found by `tail` below.
-/

namespace PheroHash.Integral

open PheroHash PheroHash.Trail

/-! ## Sets of bits -/

/-- Bit `b` (`16 i + p`) of a set. -/
def bitOf (s : State) (b : Nat) : Bool := (row s (b / 16)).getLsbD (b % 16)

/-- The set with the single bit `b`. -/
def unit (b : Nat) : State :=
  Vector.ofFn fun i => if i.val = b / 16 then BitVec.ofNat 16 (2 ^ (b % 16)) else 0

/-- All bits but bit `i`: the cube of 127 active input bits. -/
def allBut (i : Nat) : State :=
  Vector.ofFn fun r => if r.val = i / 16 then ~~~ BitVec.ofNat 16 (2 ^ (i % 16)) else ~~~ 0

def size (s : State) : Nat := (List.range 128).countP fun b => bitOf s b

def subset (k u : State) : Bool := (List.range 128).all fun b => !bitOf k b || bitOf u b

/-! ## Division trails through a small function -/

/-- Coefficient of `x^u` in the polynomial of a function `g` on `n` bits
(the XOR of `g` over the inputs inside `u`). -/
def coef (n : Nat) (g : Nat → Bool) (u : Nat) : Bool :=
  (List.range (2 ^ n)).foldl (fun acc x => if x &&& u == x && g x then !acc else acc) false

/-- The coefficients of the products of `f`'s output bits: entry `k'`, `u`
is the coefficient of `x^u` in the product of the output bits in `k'`. -/
def anfTable (n : Nat) (f : Nat → Nat) : Array (Array Bool) :=
  Array.ofFn fun (k' : Fin (2 ^ n)) => Array.ofFn fun (u : Fin (2 ^ n)) =>
    coef n (fun x => f x &&& k'.val == k'.val) u

/-- `k → k'` through `f` on `n` bits: some `x^u` with `u ⊇ k` appears in the
product of the output bits in `k'`. -/
def stepTable (n : Nat) (f : Nat → Nat) : Array (Array Bool) :=
  let A := anfTable n f
  Array.ofFn fun (k : Fin (2 ^ n)) => Array.ofFn fun (k' : Fin (2 ^ n)) =>
    (List.range (2 ^ n)).any fun u => k.val &&& u == k.val && A[k'.val]![u]!

/-- κ on one cell, as a function on 8-bit numbers. -/
def kappa8 (x : Nat) : Nat := (kappa (BitVec.ofNat 8 x)).toNat

/-- One hunt on its three bits: bit 0 the predator, bit 1 the other,
bit 2 the prey; `prey ^= pred AND NOT other`. -/
def hunt3 (v : Nat) : Nat := if v % 2 = 1 ∧ v / 2 % 2 = 0 then v ^^^ 4 else v

def kTable : Array (Array Bool) := stepTable 8 kappa8
def hTable : Array (Array Bool) := stepTable 3 hunt3

/-! ## The steps of a round -/

/-- React: `k → k'` on every cell through κ. -/
def reactOK (k k' : State) : Bool :=
  (List.range 16).all fun c => kTable[(cellOf k c).toNat]![(cellOf k' c).toNat]!

/-- The position `p` that the move `m` takes to position `x`. -/
def pre (m : Move) (x : Nat) : Nat :=
  ((List.range 16).find? fun p => (move (BitVec.ofNat 16 (2 ^ p)) m).getLsbD x).getD 0

/-- The three bits (pred, other, prey) of hunt `h` at prey position `x`. -/
def triple (h : Hunt) (x : Nat) : List Nat :=
  [16 * h.pred + pre h.pm x, 16 * h.other + pre h.om x, 16 * h.prey + x]

/-- The triples of every hunt, computed once: entry `n`, `x` is hunt `n`'s
triple at prey position `x`. -/
def triples : Array (Array (List Nat)) :=
  (hunts.map fun h => Array.ofFn fun (x : Fin 16) => triple h x).toArray

def bits3 (s : State) (t : List Nat) : Nat :=
  (t.zipIdx.map fun (b, i) => if bitOf s b then 2 ^ i else 0).sum

/-- Hunt `h`: `k → k'` on each of its 16 triples; every other bit stays
(`k ⊆ k'` there). -/
def huntOK (h : Hunt) (n : Nat) (k k' : State) : Bool :=
  (List.range 16).all (fun x => hTable[bits3 k triples[n]![x]!]![bits3 k' triples[n]![x]!]!) &&
  (List.range 8).all fun i => i == h.pred || i == h.other || i == h.prey ||
    (List.range 16).all fun p => !bitOf k (16 * i + p) || bitOf k' (16 * i + p)

/-- The columns of the linear part of round `r` (`r` mod 4): column `c`
is `lin r (unit c)`. -/
def linCols : Array (Array State) :=
  Array.ofFn fun (r : Fin 4) => Array.ofFn fun (c : Fin 128) => lin r (unit c)

/-- Reduce `v` by a basis of vectors with distinct top bits, held in
decreasing order of top bit. -/
def reduce (basis : List (Nat × Nat)) (v : Nat) : Nat :=
  basis.foldl (fun v (t, w) => if v.testBit t then v ^^^ w else v) v

def insertSorted (t w : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(t, w)]
  | (t', w') :: l => if t > t' then (t, w) :: (t', w') :: l else (t', w') :: insertSorted t w l

/-- The vectors are linearly independent over GF(2). -/
def independent (vs : List Nat) : Bool :=
  (vs.foldl (fun (acc : Option (List (Nat × Nat))) v => acc.bind fun basis =>
    let v' := reduce basis v
    if v' == 0 then none else some (insertSorted (v'.log2) v' basis)) (some [])).isSome

/-- The linear part of round `r`: `k → k'` through `u ⊇ k` with
`|u| = |k'|` and the submatrix (rows `k'`, columns `u`) invertible. -/
def linOK (r : Nat) (k k' u : State) : Bool :=
  subset k u && size u == size k' &&
  let cols := linCols[r % 4]!
  let us := (List.range 128).filter fun c => bitOf u c
  independent (((List.range 128).filter fun j => bitOf k' j).map fun j =>
    (us.zipIdx.map fun (c, n) => if bitOf cols[c]! j then 2 ^ n else 0).sum)

/-! ## Trails -/

/-- One round of a division trail: after React, after each hunt, the `u`
of the linear step, and after the linear step. -/
structure DRound where
  a : State
  h0 : State
  h1 : State
  h2 : State
  h3 : State
  u : State
  c : State
  deriving DecidableEq

/-- React, then the hunts in order. -/
def preOK (k : State) (d : DRound) : Bool :=
  reactOK k d.a && hunts.length == 4 &&
  (hunts.zipIdx.zip [(d.a, d.h0), (d.h0, d.h1), (d.h1, d.h2), (d.h2, d.h3)]).all
    fun ((h, n), x, y) => huntOK h n x y

def roundOK (r : Nat) (k : State) (d : DRound) : Bool := preOK k d && linOK r d.h3 d.c d.u

/-- A division trail from `k` starting at round `r`. -/
def trailOK : Nat → State → List DRound → Bool
  | _, _, [] => true
  | r, k, d :: ds => roundOK r k d && trailOK (r + 1) d.c ds

def endOf (k : State) : List DRound → State
  | [] => k
  | d :: ds => endOf d.c ds

theorem trailOK_append (l1 l2 : List DRound) : ∀ r k,
    trailOK r k (l1 ++ l2) = (trailOK r k l1 && trailOK (r + l1.length) (endOf k l1) l2) := by
  induction l1 with
  | nil => intro r k; simp [trailOK, endOf]
  | cons d ds ih =>
    intro r k
    simp only [List.cons_append, trailOK, ih, endOf, List.length_cons, Bool.and_assoc]
    rw [show r + 1 + ds.length = r + (ds.length + 1) by omega]

theorem endOf_append (l1 l2 : List DRound) : ∀ k, endOf k (l1 ++ l2) = endOf (endOf k l1) l2 := by
  induction l1 with
  | nil => intro k; rfl
  | cons d ds ih => intro k; exact ih d.c

/-- Only `r` mod 4 matters. -/
theorem trailOK_mod (ds : List DRound) : ∀ r k, trailOK r k ds = trailOK (r % 4) k ds := by
  induction ds with
  | nil => intro r k; rfl
  | cons d ds ih =>
    intro r k
    simp only [trailOK, roundOK, linOK, Nat.mod_mod]
    rw [ih (r + 1), ih (r % 4 + 1), Nat.add_mod r 1 4]

/-! ## The witnesses -/

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

def ofHex (s : String) : State :=
  let n := (s.toList.filter (· != 'x')).foldl (fun n c => 16 * n + hexVal c) 0
  Vector.ofFn fun i => BitVec.ofNat 16 (n >>> (16 * i.val))

/-- The written-out part of the trail from cube `i` at start round `r`:
five full rounds, then React and the hunts of the sixth. -/
def fwd (r i : Nat) : List State :=
  ((Witness.paths.getD (128 * r + i) "").splitOn " ").map ofHex

def fullRound (v : List State) (n : Nat) : DRound :=
  let g := fun j => v.getD (6 * n + j) 0
  ⟨g 0, g 1, g 2, g 3, g 4, g 4, g 5⟩

/-- The single-bit paths through one hunt from bit `b`. -/
def huntNext (n : Nat) (b : Nat) : List Nat :=
  match triples[n]!.toList.find? (fun t => t.contains b) with
  | none => [b]
  | some t =>
    let pos := t.idxOf b
    (List.range 3).filterMap fun q => if hTable[2 ^ pos]![2 ^ q]! then t[q]? else none

/-- The single-bit paths through React and the four hunts from bit `b`:
the bits after React and after each hunt. -/
def prePaths (b : Nat) : List (List Nat) :=
  let a := (List.range 8).filterMap fun q =>
    if kTable[2 ^ (b / 16)]![2 ^ q]! then some (16 * q + b % 16) else none
  (List.range hunts.length).foldl
    (fun ps n => ps.flatMap fun p => (huntNext n (p.getLast?.getD 0)).map fun b => p ++ [b])
    (a.map fun a => [a])

/-- `prePaths` of every bit, computed once. -/
def preTable : Array (List (List Nat)) := Array.ofFn fun (b : Fin 128) => prePaths b

/-- The last two rounds: from the single bit `t` after the hunts of round
`r`, a linear step to a bit `x`, then a round to bit `j`. -/
def tail (r t j : Nat) : Option (Nat × List Nat) :=
  (List.range 128).findSome? fun x =>
    if bitOf (linCols[r % 4]!)[t]! x then
      preTable[x]!.findSome? fun p =>
        if bitOf (linCols[(r + 1) % 4]!)[p.getD 4 0]! j then some (x, p) else none
    else none

/-- The 7-round trail from cube `i` at round `r` to bit `j`. -/
def mk (r i j : Nat) : List DRound :=
  let v := fwd r i
  let five := (List.range 5).map (fullRound v)
  let g := fun n => v.getD (30 + n) 0
  let last := g 4
  let t := (List.range 128).find? (fun b => bitOf last b) |>.getD 0
  match tail (r + 5) t j with
  | none => []
  | some (x, p) =>
    let s := fun n => unit (p.getD n 0)
    five ++ [⟨g 0, g 1, g 2, g 3, last, last, unit x⟩,
             ⟨s 0, s 1, s 2, s 3, s 4, s 4, unit j⟩]

/-- The last two rounds of `mk r i j` are a trail, and the whole is the
written-out part followed by them. -/
def jOK (r i j : Nat) (five : List DRound) : Bool :=
  let ds := mk r i j
  ds.length == 7 && trailOK (r + 5) (endOf (allBut i) five) (ds.drop 5) &&
  decide (ds.take 5 = five) && decide (endOf (allBut i) ds = unit j)

/-- The check, split so that each written-out part is checked once. -/
def checkAll : Bool :=
  (List.range 4).all fun r => (List.range 128).all fun i =>
    let five := (List.range 5).map (fullRound (fwd r i))
    trailOK r (allBut i) five && (List.range 128).all fun j => jOK r i j five

theorem checkAll_ok : checkAll = true := by native_decide

/-- **No integral distinguisher found after 7 rounds.** For every start
round `r`, every cube of 127 active input bits (all but bit `i`) and every
output bit `j`, there is a valid 7-round division trail from the cube to
bit `j`: the division property cannot show that bit `j` sums to zero. -/
theorem integral_seven (r i j : Nat) (hi : i < 128) (hj : j < 128) :
    ∃ ds : List DRound, ds.length = 7 ∧ trailOK r (allBut i) ds = true ∧
      endOf (allBut i) ds = unit j := by
  have h := checkAll_ok
  simp only [checkAll, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  obtain ⟨hfive, hall⟩ := h (r % 4) (Nat.mod_lt _ (by omega)) i hi
  have hj' := hall j hj
  simp only [jOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj'
  obtain ⟨⟨⟨hlen, htail⟩, htake⟩, hend⟩ := hj'
  refine ⟨mk (r % 4) i j, hlen, ?_, hend⟩
  rw [trailOK_mod, ← List.take_append_drop 5 (mk (r % 4) i j), trailOK_append, htake]
  simp only [List.length_map, List.length_range] at htail ⊢
  rw [hfive, htail]
  rfl

end PheroHash.Integral
