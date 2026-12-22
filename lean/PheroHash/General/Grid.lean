import Std.Tactic.BVDecide

/-!
# PheroHash at any size: the permutation

The PheroHash round on an `n` by `n` torus of cells with `c` chemicals in
each cell, for any `n` and `c`, with the design (hunts, leak and spread
moves, round constants) as parameters. Nothing here is specific to an
instance: `PheroHash.General.PH32` shows that PH-32.unconfirmed's
reference model (`PheroHash.Spec`) is this permutation with `n = 4`,
`c = 8` and its design.

A row is one chemical across all cells, a function from cells to bits;
the state is `c` rows. Rows are named by any natural number, taken
modulo `c`, as in the reference model.
-/

namespace PheroHash.General

/-- A cell of the `n` by `n` torus. -/
abbrev Cell (n : Nat) := Fin n × Fin n

/-- One chemical across all cells. -/
abbrev Row (n : Nat) := Cell n → Bool

/-- The state: `c` rows. -/
abbrev GState (n c : Nat) := Fin c → Row n

variable {n c : Nat}

/-- Cells add coordinate by coordinate, modulo `n`. -/
def cadd (p g : Cell n) : Cell n := (p.1 + g.1, p.2 + g.2)

/-! ## Operations on rows -/

def xr (f g : Row n) : Row n := fun p => f p ^^ g p
def zr : Row n := fun _ => false
def nt (f : Row n) : Row n := fun p => !f p
def an (f g : Row n) : Row n := fun p => f p && g p

/-- `shift g f`: cell `p` gets what cell `p + g` of `f` holds (the
contents move by `-g`). -/
def shift (g : Cell n) (f : Row n) : Row n := fun p => f (cadd p g)

/-- The XOR of `F x` over a list. -/
def xsum {α : Type} (l : List α) (F : α → Row n) : Row n :=
  l.foldr (fun g acc => xr (F g) acc) zr

/-- The XOR of the shifted copies of `f`, one for each move. -/
def moved (ms : List (Cell n)) (f : Row n) : Row n := xsum ms (fun g => shift g f)

/-! ## Rows of the state, named modulo `c` -/

def row [NeZero c] (S : GState n c) (i : Nat) : Row n := S (Fin.ofNat c i)

def setRow [NeZero c] (S : GState n c) (i : Nat) (f : Row n) : GState n c :=
  fun j => if j = Fin.ofNat c i then f else S j

/-! ## The design -/

/-- A hunt: `S[prey] ^= shift(S[pred], pm) AND NOT shift(S[other], om)`. -/
structure Hunt (n : Nat) where
  prey : Nat
  pred : Nat
  pm : Cell n
  other : Nat
  om : Cell n

/-- A design: the hunts, the jump of the leak, the moves of the leak and
spread of each round and row, and the round constants. -/
structure Design (n c : Nat) where
  hunts : List (Hunt n)
  jump : Nat
  leak : Nat → Nat → List (Cell n)
  spread : Nat → Nat → List (Cell n)
  rc : Nat → Nat → Row n

variable [NeZero c]

/-! ## React: the rule κ on every cell -/

/-- κ on the `c` chemicals of one cell. -/
def kappa (u : Fin c → Bool) (i : Fin c) : Bool :=
  let r := fun k => u (Fin.ofNat c (i.val + k))
  r 0 ^^ (!r 1 && r 2) ^^ (!r 1 && !r 3 && r 4)

/-- The chemicals of cell `p`. -/
def cellOf (S : GState n c) (p : Cell n) : Fin c → Bool := fun i => S i p

def react (S : GState n c) : GState n c := fun i p => kappa (cellOf S p) i

/-! ## Hunt, leak, spread, constants -/

def huntStep (S : GState n c) (h : Hunt n) : GState n c :=
  setRow S h.prey (xr (row S h.prey) (an (shift h.pm (row S h.pred)) (nt (shift h.om (row S h.other)))))

def hunt (D : Design n c) (S : GState n c) : GState n c := D.hunts.foldl huntStep S

/-- Leak, round `r`: for `k = 0, ..., c - 1` in order, row `k` leaks into
row `k + jump`. -/
def leakStep (D : Design n c) (r : Nat) (S : GState n c) : GState n c :=
  (List.range c).foldl (fun S k =>
    setRow S (k + D.jump) (xr (row S (k + D.jump)) (moved (D.leak r k) (row S k)))) S

/-- One row of spread: `f ^ (shifted copies of f)`. -/
def spreadRow (ms : List (Cell n)) (f : Row n) : Row n := xr f (moved ms f)

def spreadStep (D : Design n c) (r : Nat) (S : GState n c) : GState n c :=
  (List.range c).foldl (fun S i => setRow S i (spreadRow (D.spread r i) (row S i))) S

def addConstant (D : Design n c) (r : Nat) (S : GState n c) : GState n c :=
  fun i => xr (S i) (D.rc r i.val)

def round (D : Design n c) (r : Nat) (S : GState n c) : GState n c :=
  addConstant D r (spreadStep D r (leakStep D r (hunt D (react S))))

def permute (D : Design n c) (rounds : Nat) (S : GState n c) : GState n c :=
  (List.range rounds).foldl (fun S r => round D r S) S

end PheroHash.General
