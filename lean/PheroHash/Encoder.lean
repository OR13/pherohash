import PheroHash.Spec
import PheroHash.Certs

/-!
# The trail model of PH-32 as a CNF formula

This file defines, in Lean, the formulas behind the SAT certificates of
`designs/ph-32-certs.tsv`. `cnfText p` is byte for byte the DIMACS text that
the Rust tool writes (`eco cnf`, function `model_full` in `rust/src/eco.rs`);
`lean/check_encoder.sh` checks that against the recorded hashes. `formula p`
is the same list of clauses as a `Std.Sat.CNF Nat`, and `check_sound` says
that an accepted LRAT proof makes `formula p` unsatisfiable.

Everything is built from the tables of `PheroHash/Spec.lean` (`hunts`,
`leak`, `leakDrift`, `spread`, `spreadDrift`, `jump`).

## What a satisfying assignment is

A formula is about a *trail* over `n` rounds, starting at round `start`.
A trail is a list of 128-bit patterns, one bit per chemical per cell: for a
differential trail the bits that differ between two runs of the hash, for a
linear trail the bits a mask selects. A variable set to true means "this bit
is in the pattern". Bit `16 * row + cell` of a pattern is chemical `row` of
cell `cell` (cell `x + 4 y`), as in the specification.

For each round `t` the trail has the pattern `a t` going into κ. For each
round but the last it also has the pattern on the other side of κ, and the
pheromone steps (hunt, leak, spread) of round `start + t` join that pattern
to `a (t + 1)`. Round constants change neither differences nor masks and do
not appear.

The clauses, in the order they are written:

1. **Cell activity.** For each round and each cell one variable `act` is
   made equal to the OR of the cell's 8 bits of `a t`: the cell is *active*
   when its pattern is not zero. Each active cell costs 2 bits.
2. **The first cell.** `act 0` of round 0 is true. Every step treats all
   cells alike (it commutes with moving all cells), so any trail can be
   moved to make this so.
3. **The pheromone steps** (`symForward`, `symBackward`), for each round
   but the last. Leak and spread are XORs of moved rows, so their effect on
   a pattern is exact: each new bit is made equal to the XOR of the bits it
   depends on. Differences go forward through hunt, leak, spread; masks go
   backward through the transposed steps: spread, leak (last step first),
   hunt (last hunt first).
   A hunt `prey ^= MOVE(pred) AND NOT MOVE(other)` is the only step that is
   not an XOR, and it is *relaxed*:
   * differential: the AND's output difference is a free bit `z` that may be
     set only if one of its two inputs has a difference; the gate costs
     1 bit when an input has a difference;
   * linear: when the mask bit `u` on the prey is set, each of the two
     inputs may or may not get a mask bit (`w`, free, allowed only if `u`);
     the gate costs 2 bits when `u` is set.

   **Tied gates.** Gates of one hunt read different state bits, so their
   costs add. Gates of two hunts can read the same bit (in this design
   the third and fourth hunts both read row 6), and then they are not
   independent (`Dependence.lean` proves a case). The formula charges such
   a pair what the whole Hunt step really costs:
   * differential: the pair is *tied* when the shared bit has no
     difference and each gate's other input has one. Both output
     differences are then fixed by the shared bit: they are forced to
     differ (the bit is predator in one gate and other in the other), and
     the second gate is not charged, so the pair costs 1 bit;
   * linear: the pair is tied when both gates are under an active mask.
     The two ways of putting the mask on the shared bit are two trails
     with the same end masks; they add to correlation 1/2 when the masks
     on the gates' other inputs differ and cancel otherwise. So those two
     masks are forced to differ and the second gate is not charged: the
     pair costs 2 bits.
   A bit counts as shared only while its row has not been written between
   the two reads. For differences this rule is proven in `HuntCost.lean`;
   for masks it was derived by hand and checked against sampling, and is
   not a Lean theorem.
4. **κ, relaxed.** A cell is active on one side of κ exactly when it is
   active on the other ("active in iff active out"). Nothing else about κ is
   used; the cost of 2 bits per active cell is the claim that no nonzero
   pattern passes κ more cheaply (the exhaustive facts are in
   `Tables.lean`).
5. **The weight counter.** `units` lists one literal per unit of cost: each
   `act` twice, each differential gate literal once, each linear gate
   literal twice. A sequential counter (Sinz 2005) forbids more than `k` of
   them being true, where `k = w - 1`.
6. **Known shorter windows** (only if `known` is given; no certificate uses
   it). Extra counter clauses saying that the rounds before round `t` weigh
   at most `k - known[n - t]` and the rounds after it at most
   `k - known[t + 1]`.

So `formula p` says "there is a trail in the relaxed model that weighs at
most `w - 1` bits", and unsatisfiable means "every trail in the relaxed
model weighs at least `w` bits". That every real trail of the hash is a
trail of the relaxed model, with a real weight no smaller than the model's,
is **not** proven here.

The Rust encoder can also split the model into cubes by active-cell counts;
the certificates do not use that and it is not ported.
-/

namespace PheroHash.Encoder

/-- Which kind of trail a formula is about. -/
inductive Kind where
  | differential
  | linear
  deriving DecidableEq, Repr

/-- A literal, as in DIMACS: variable `v ≥ 1` is `v`, its negation `-v`. -/
abbrev Lit := Int

abbrev Clause := Array Lit

/-- A formula being built: the number of variables used and the clauses. -/
structure Cnf where
  vars : Nat := 0
  clauses : Array Clause := #[]

abbrev Build := StateM Cnf

/-! ## Building blocks -/

/-- A new variable. -/
def fresh : Build Lit :=
  modifyGet fun f => (Int.ofNat (f.vars + 1), { f with vars := f.vars + 1 })

def freshN (n : Nat) : Build (Array Lit) :=
  modifyGet fun f =>
    ((Array.range n).map (fun i => Int.ofNat (f.vars+i+1)),
      { f with vars := f.vars+n })

def add (c : Clause) : Build Unit :=
  modify fun f => { f with clauses := f.clauses.push c }

/-- A new variable `y` equal to the OR of `xs`: each `x` implies `y`, and
`y` implies one of them. -/
def orLit (xs : Array Lit) : Build Lit :=
  modifyGet fun f =>
    let y := Int.ofNat (f.vars+1)
    (y, { vars := f.vars+1,
          clauses := (f.clauses ++ xs.map (fun x => #[-x,y])).push (#[-y] ++ xs) })

/-- Allocate a series of OR gadgets in the given order. -/
def orMany : List (Array Lit) → Build (List Lit)
  | [] => pure []
  | xs::rest => do
    let y ← orLit xs
    let ys ← orMany rest
    return y::ys

def orManyArray (xs : List (Array Lit)) : Build (Array Lit) := do
  let ys ← orMany xs
  return ys.toArray

/-- One two-input XOR gadget, retaining the historical clause order. -/
def xorPair (a b : Lit) : Build Lit :=
  modifyGet fun f =>
    let t := Int.ofNat (f.vars+1)
    (t, { vars := f.vars+1,
          clauses := f.clauses ++ #[#[-t,a,b], #[-t,-a,-b], #[t,-a,b], #[t,a,-b]] })

/-- A literal equal to the XOR of the remaining inputs and the
accumulator, allocating one gadget at a time. -/
def xorChain (acc : Lit) : List Lit → Build Lit
  | [] => pure acc
  | x::xs => do
    let t ← xorPair acc x
    xorChain t xs

/-- A literal equal to the XOR of one or more inputs. -/
def xorLit (xs : Array Lit) : Build Lit :=
  xorChain xs[0]! (xs.extract 1 xs.size).toList

/-- Allocate independent XOR chains in their original order. -/
def xorMany : List (Lit × List Lit) → Build (List Lit)
  | [] => pure []
  | (a,xs)::rest => do
    let z ← xorChain a xs
    let zs ← xorMany rest
    return z::zs

/-- A new variable that may be true only if one of `xs` is (and may always
be false): the relaxation used for a hunt's AND. -/
def maybe (xs : Array Lit) : Build Lit := do
  let z ← fresh
  add (#[-z] ++ xs)
  return z

/-- Charge a repeated reader only when no tie is present. Clause order
matches the original inlined differential Hunt encoder. -/
def tiedCharge (mine theirs theirOther z theirZ charge : Lit) (opposite : Bool) : Build Lit := do
  let notTied ← orLit #[mine,-theirs,-theirOther]
  let x ← xorPair z theirZ
  add #[notTied, if opposite then x else -x]
  let off ← orLit #[-charge,-notTied]
  orLit #[-off]

/-- Counter variables are allocated row-major, exactly as freshN did. -/
def counterVar (base k i j : Nat) : Lit := Int.ofNat (base+i*k+j+1)

def counterTable (base n k : Nat) : Array (Array Lit) :=
  (Array.range n).map fun i => (Array.range k).map fun j => counterVar base k i j

def counterFirst (xs : Array Lit) (base k : Nat) : List Clause :=
  [#[-xs[0]!,counterVar base k 0 0]] ++
    (List.range (k-1)).map (fun j => #[-counterVar base k 0 (j+1)])

def counterStep (xs : Array Lit) (base k i : Nat) : List Clause :=
  [#[-xs[i]!,counterVar base k i 0],
   #[-counterVar base k (i-1) 0,counterVar base k i 0]] ++
    ((List.range (k-1)).flatMap fun j =>
      [#[-xs[i]!, -counterVar base k (i-1) j,counterVar base k i (j+1)],
       #[-counterVar base k (i-1) (j+1),counterVar base k i (j+1)]]) ++
    [#[-xs[i]!, -counterVar base k (i-1) (k-1)]]

def counterClauses (xs : Array Lit) (base k : Nat) : List Clause :=
  counterFirst xs base k ++ (List.range (xs.size-1)).flatMap
    (fun i => counterStep xs base k (i+1))

/-- At most `k` inputs are true. The sequential counter and its clause
ordering are unchanged, but its allocation is explicit for proofs. -/
def atMost (xs : Array Lit) (k : Nat) : Build (Array (Array Lit)) :=
  modifyGet fun f =>
    if k ≥ xs.size then (#[],f)
    else if k = 0 then
      (#[], { f with clauses := f.clauses ++ xs.map (fun x => #[-x]) })
    else
      (counterTable f.vars xs.size k,
        {vars := f.vars+xs.size*k,
         clauses := f.clauses ++ (counterClauses xs f.vars k).toArray})

/-- At most `c` of the first `p` literals counted by the counter `s` (made
by `atMost` with bound `k`) are true. A negative `c` makes the formula
unsatisfiable. -/
def cap (s : Array (Array Lit)) (p : Nat) (c : Int) (k : Nat) : Build Unit := do
  if c < 0 then
    let v ← fresh
    add #[v]
    add #[-v]
  else if p > 0 && !s.isEmpty && c.toNat < k then
    add #[-s[p - 1]![c.toNat]!]

/-! ## Cells and moves -/

/-- The cell that cell `c` (`x + 4 y`) goes to under the move `m`. -/
def addCell (c : Nat) (m : Move) : Nat :=
  (c % 4 + (m.1 % 4).toNat) % 4 + 4 * ((c / 4 + (m.2 % 4).toNat) % 4)

def neg (m : Move) : Move := (-m.1, -m.2)

/-- `addCell` is the specification's `move`: moving a row that holds only
cell `c` gives the row that holds only cell `addCell c m`. (`move` and
`addCell` both depend on `m` only modulo 4.) -/
theorem addCell_eq_move :
    ∀ c : Fin 16, ∀ a b : Fin 4,
      move (1#16 <<< c.val) ((a.val : Int), (b.val : Int))
        = 1#16 <<< addCell c.val ((a.val : Int), (b.val : Int)) := by
  decide

/-- The moves of leak step `k` in round `r`, drift applied. -/
def leakMoves (k r : Nat) : Array Move :=
  ((leak.getD k []).map fun m => drifted m (leakDrift.getD k (0, 0)) r).toArray

/-- The moves of the spread of row `i` in round `r`, drift applied. -/
def spreadMoves (i r : Nat) : Array Move :=
  ((spread.getD i []).map fun m => drifted m (spreadDrift.getD i (0, 0)) r).toArray

/-- A pattern: one literal per state bit, index `16 * row + cell`. -/
abbrev Sym := Array Lit

/-- The 16 literals of row `i`. -/
def rowOf (s : Sym) (i : Nat) : Array Lit := s.extract (i * 16) ((i + 1) * 16)

/-! ## The pheromone steps -/

/-- A difference pattern `s` (after κ) pushed forward through hunt, leak
and spread of round `r`. Returns the pattern at the next κ and `cost` with
one literal added per hunt gate.

Hunt: the bit of `prey` at cell `c` takes in `pred` from cell `c - pm` and
`other` from cell `c - om`. `active` = one of those two has a difference
(cost 1); the gate's output difference `z` is free but needs `active`; the
new prey bit is the old one XOR `z`. A gate tied to an earlier gate (see
"Tied gates" in the file header) is not charged, and the two output
differences are forced to differ.

Leak step `k`: row `k + jump` at cell `c` is XORed with row `k` (as it was
before the step) at the cells `c - m`.

Spread of row `i`: the bit at cell `c` is XORed with the same row (as it
was before) at the cells `c - m`. -/
def symForward (s : Sym) (r : Nat) (cost : Array Lit) : Build (Sym × Array Lit) := do
  let mut s := s
  let mut cost := cost
  -- For each state bit read so far: its place (row, cell), its difference
  -- literal, the difference literal of the reading gate's other input, the
  -- gate's output difference, and whether the bit is the gate's "other" input.
  let mut readers : Array ((Nat × Nat) × (Lit × Lit × Lit × Bool)) := #[]
  let mut written : Array Bool := Array.replicate 8 false
  for h in hunts do
    for c in [0:16] do
      let pc := addCell c (neg h.pm)
      let oc := addCell c (neg h.om)
      let p := s[h.pred * 16 + pc]!
      let o := s[h.other * 16 + oc]!
      let active ← orLit #[p, o]
      let z ← maybe #[active]
      let mut charge := active
      for (key, mine, theirs, isOther) in
          [((h.pred, pc), p, o, false), ((h.other, oc), o, p, true)] do
        if written[key.1]! then
          continue
        match readers.find? (fun e => e.1 == key) with
        | some (_, (_, theirOther, theirZ, theirIsOther)) =>
          -- tied: no difference on the shared bit, one on both other inputs
          charge ← tiedCharge mine theirs theirOther z theirZ charge (isOther != theirIsOther)
        | none =>
          readers := readers.push (key, (mine, theirs, z, isOther))
      cost := cost.push charge
      s := s.set! (h.prey * 16 + c) (← xorLit #[s[h.prey * 16 + c]!, z])
    written := written.set! h.prey true
  for k in [0:8] do
    let dst := (k + jump) % 8
    let ms := leakMoves k r
    if ms.isEmpty then
      continue
    let src := rowOf s k
    for c in [0:16] do
      let xs := #[s[dst * 16 + c]!] ++ ms.map fun m => src[addCell c (neg m)]!
      s := s.set! (dst * 16 + c) (← xorLit xs)
  for i in [0:8] do
    let ms := spreadMoves i r
    let old := rowOf s i
    for c in [0:16] do
      let xs := #[old[c]!] ++ ms.map fun m => old[addCell c (neg m)]!
      s := s.set! (i * 16 + c) (← xorLit xs)
  return (s, cost)

/-- A mask pattern `s` (before the next κ) pulled backward through spread,
leak and hunt of round `r`: the transposed steps in reverse order. Returns
the pattern just after this round's κ and `cost` with two literals added per
hunt gate.

Spread of row `i`, transposed: the mask bit at cell `c` is XORed with the
same row's mask (as it was) at the cells `c + m`.

Leak step `k`, transposed, steps 7 down to 0: the mask of row `k` at cell
`c` is XORed with the mask of row `k + jump` at the cells `c + m`.

Hunt, last hunt first: `u` is the mask bit on the prey at cell `c`; the gate
is under an active mask exactly when `u` is set (cost 2, so `u` is listed
twice). The masks of `pred` at cell `c - pm` and of `other` at cell `c - om`
are each XORed with a free bit that needs `u`. The prey's own mask is
unchanged. A gate tied to one handled before it (see "Tied gates" in the
file header) is not charged when both are active, and the masks on the two
gates' other inputs are then forced to differ. -/
def symBackward (s : Sym) (r : Nat) (cost : Array Lit) : Build (Sym × Array Lit) := do
  let mut s := s
  let mut cost := cost
  for i in [0:8] do
    let ms := spreadMoves i r
    let old := rowOf s i
    for c in [0:16] do
      let xs := #[old[c]!] ++ ms.map fun m => old[addCell c m]!
      s := s.set! (i * 16 + c) (← xorLit xs)
  for k in (List.range 8).reverse do
    let dst := (k + jump) % 8
    let ms := leakMoves k r
    if ms.isEmpty then
      continue
    for c in [0:16] do
      let xs := #[s[k * 16 + c]!] ++ ms.map fun m => s[dst * 16 + addCell c m]!
      s := s.set! (k * 16 + c) (← xorLit xs)
  -- For each state bit read so far: its place (row, cell), the reading
  -- gate's mask literal, and the mask that gate puts on its other input.
  let mut readers : Array ((Nat × Nat) × (Lit × Lit)) := #[]
  for h in hunts.reverse do
    for c in [0:16] do
      let u := s[h.prey * 16 + c]!
      let pc := addCell c (neg h.pm)
      let oc := addCell c (neg h.om)
      let wp ← maybe #[u]
      let wo ← maybe #[u]
      let mut charge := u
      for (key, far) in [((h.pred, pc), wo), ((h.other, oc), wp)] do
        match readers.find? (fun e => e.1 == key) with
        | some (_, (theirU, theirFar)) =>
          -- tied: both gates under an active mask
          let x ← xorLit #[far, theirFar]
          add #[-u, -theirU, x]
          let off ← orLit #[-charge, theirU]
          charge ← orLit #[-off]
        | none =>
          readers := readers.push (key, (u, far))
      cost := (cost.push charge).push charge
      s := s.set! (h.pred * 16 + pc) (← xorLit #[s[h.pred * 16 + pc]!, wp])
      s := s.set! (h.other * 16 + oc) (← xorLit #[s[h.other * 16 + oc]!, wo])
    -- Earlier hunts read this row before it was written: a different bit.
    readers := readers.filter fun e => e.1.1 != h.prey
  return (s, cost)

/-! ## The model -/

/-- One new variable per cell, equal to "the cell's 8 bits of `s` are not
all zero". -/
def cellOr (s : Sym) : Build (Array Lit) := do
  let mut out := #[]
  for c in [0:16] do
    out := out.push (← orLit ((Array.range 8).map fun i => s[i * 16 + c]!))
  return out

/-- The whole formula: some trail over `n` rounds starting at round `start`
weighs at most `k` bits. `known[m]`, where given for `0 < m < n`, is a
bound on every `m`-round window proven before (index 0 is unused); with
fewer than two entries no extra clause is written. See the file header for
the six groups of clauses. Returns the cost literals. -/
def model (n start k : Nat) (kind : Kind) (known : List Nat) : Build (Array Lit) := do
  let mut a ← freshN 128
  let mut units : Array Lit := #[]
  -- Where each round's cell cost starts in `units`, and where it ends.
  let mut begins : Array Nat := #[]
  let mut ends : Array Nat := #[]
  for t in [0:n] do
    -- 1. cell activity at the κ input of round t
    let act ← cellOr a
    begins := begins.push units.size
    -- 2. cell 0 is active in the first round
    if t = 0 then
      add #[act[0]!]
    units := units ++ act ++ act
    ends := ends.push units.size
    if t + 1 = n then
      break
    let r := start + t
    -- 3. `e` is the pattern on the other side of κ in round t, `next` the
    --    pattern at the κ input of round t + 1.
    let (e, next, units') ← match kind with
      | .differential => do
        let e ← freshN 128
        let (next, u) ← symForward e r units
        pure (e, next, u)
      | .linear => do
        let next ← freshN 128
        let (e, u) ← symBackward next r units
        pure (e, next, u)
    units := units'
    -- 4. κ: a cell is active before it iff it is active after it
    let out ← cellOr e
    for c in [0:16] do
      add #[-act[c]!, out[c]!]
      add #[act[c]!, -out[c]!]
    a := next
  -- 5. the weight: at most k cost literals are true
  let s ← atMost units k
  -- 6. known shorter windows
  let kn (m : Nat) : Int := Int.ofNat (known.getD m 0)
  if known.length > 1 then
    let len := units.size
    let s2 ← atMost units.reverse k
    for t in [1:n] do
      cap s begins[t]! (Int.ofNat k - kn (n - t)) k
    for t in [0:n - 1] do
      cap s2 (len - ends[t]!) (Int.ofNat k - kn (t + 1)) k
  return units

/-! ## The certificates' formulas -/

/-- What a certificate claims: every `kind` trail over `rounds` rounds
starting at round `start` weighs at least `w` bits (in the relaxed model). -/
structure Params where
  rounds : Nat
  kind : Kind
  w : Nat
  start : Nat
  /-- Proven bounds on shorter windows (`known[m]` for `m` rounds, index 0
  unused). Empty for every certificate in `designs/ph-32-certs.tsv`. -/
  known : List Nat := []

/-- The clauses for `p`: "some trail weighs at most `w - 1` bits". -/
def build (p : Params) : Cnf :=
  ((model p.rounds p.start (p.w - 1) p.kind p.known).run {}).2

/-- DIMACS text, as the Rust tool writes it. -/
def dimacs (f : Cnf) : String := Id.run do
  let mut out := s!"p cnf {f.vars} {f.clauses.size}\n"
  for c in f.clauses do
    for l in c do
      out := out ++ toString l ++ " "
    out := out ++ "0\n"
  return out

/-- The CNF file of the certificate for `p`. -/
def cnfText (p : Params) : String := dimacs (build p)

/-- The same clauses for Lean's LRAT checker: variable `v` becomes `v - 1`,
as in `Certs.parseDimacs`. -/
def toCNF (f : Cnf) : Std.Sat.CNF Nat :=
  f.clauses.foldl
    (fun cnf c => cnf.add (.ofLiterals (c.toList.map fun l => (l.natAbs - 1, decide (0 < l)))))
    .empty

/-- The formula of the certificate for `p`, defined in Lean from the
specification's tables. -/
def formula (p : Params) : Std.Sat.CNF Nat := toCNF (build p)

/-- The checker's answer: `true` only if `cert` is an LRAT proof that
`formula p` is unsatisfiable. No file written by another tool is read. -/
def check (p : Params) (cert : String) : Bool :=
  Std.Tactic.BVDecide.Reflect.verifyCert (formula p) cert

/-- An accepted certificate proves that no trail of the relaxed model
weighs less than `p.w` bits. -/
theorem check_sound (p : Params) (cert : String) (h : check p cert = true) :
    (formula p).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ _ h

/-- The 16 certificates of `designs/ph-32-certs.tsv`: 2 rounds (15 bits
differential, 12 linear) and 3 rounds (26 bits each), every start round. -/
def certificates : List Params :=
  [(2, Kind.differential, 15), (2, .linear, 12), (3, .differential, 26), (3, .linear, 26)].flatMap
    fun (n, kind, w) => (List.range 4).map fun s => { rounds := n, kind, w, start := s }

/-- `diff` or `lin`, as on the Rust tool's command line. -/
def Kind.parse? : String → Option Kind
  | "diff" => some .differential
  | "lin" => some .linear
  | _ => none

end PheroHash.Encoder
