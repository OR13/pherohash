/-
`lake exe checkcubes N K TWO DIR`: the cube-and-conquer coverage check.

"Some N-round trail weighs at most K bits" is split by the number of active
cells in each round. A trail has at least one active cell per round (nothing
in the model maps a nonzero state to zero) and its cells alone weigh
2 bits each, so its count vector `c` lies in `[1, K/2]^N` with
`2 * sum c <= K`. A vector is dropped without a proof when the cells plus
the hunts forced by the 2-round bound `TWO` already exceed `K` (in two
rounds the hunts weigh at least `TWO - 2 * (c[t] + c[t+1])`; windows
0-1, 2-3, ... are disjoint, and so are 1-2, 3-4, ...).

This enumerates the vectors independently of the Rust code and checks that
every one the rule keeps has `DIR/c<counts>.cnf` with an LRAT proof that
`PheroHash.Certs.check` accepts. Not checked here: that each CNF really
encodes its cube (Rust encoder) and the pruning argument above (prose).
-/
import PheroHash.Certs

/-- All count vectors of length `n` over `1..=m` with `2 * sum <= k`. -/
def vectors (n m k : Nat) : List (List Nat) :=
  (List.range n).foldl (fun acc _ =>
    acc.flatMap fun c => (List.range m).filterMap fun j =>
      let c' := c ++ [j + 1]
      if 2 * c'.sum <= k then some c' else none) [[]]

def pruned (c : List Nat) (k two : Nat) : Bool :=
  let n := c.length
  let hunts (from_ : Nat) : Nat :=
    ((List.range n).filter fun t => t ≥ from_ && t + 1 < n && (t - from_) % 2 == 0).foldl
      (fun a t => a + (two - 2 * (c[t]! + c[t+1]!))) 0
  2 * c.sum + max (hunts 0) (hunts 1) > k

def main (args : List String) : IO UInt32 := do
  let [n, k, two, dir] := args | IO.eprintln "usage: checkcubes N K TWO DIR"; return 2
  let (n, k, two) := (n.toNat!, k.toNat!, two.toNat!)
  let cubes := (vectors n (k / 2) k).filter fun c => !pruned c k two
  let mut bad := 0
  for c in cubes do
    let stem := s!"{dir}/c{"-".intercalate (c.map toString)}"
    let ok ← try
        let cnf ← IO.FS.readFile s!"{stem}.cnf"
        let cert ← IO.FS.readFile s!"{stem}.lrat"
        pure (PheroHash.Certs.check cnf cert)
      catch _ => pure false
    if !ok then
      IO.println s!"{stem}: missing or REJECTED"
      bad := bad + 1
  IO.println s!"{cubes.length} cubes kept, {bad} without a checked proof"
  return if bad == 0 then 0 else 1
