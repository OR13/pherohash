import PheroHash.Encoder
import PheroHash.General.PH256

/-!
# PH-256 differential DIMACS encoder

The concrete encoder below uses the verified PH-256 design and the
same primitive CNF operations as PH-32. It is a byte-level port of
bench/src/bin/trail.rs. The regression compares the produced DIMACS
files, not just clause counts. Semantic and byte-level finite tests
are evidence; universal construction correctness is still separate.
-/
namespace PheroHash.Security.PH256Encoder
open PheroHash.Encoder

abbrev D := PheroHash.General.PH256.design

-- General.PH256 already negates each design move to read the source.
def srcCell (c : Nat) (m : PheroHash.General.Cell 8) : Nat :=
  ((c % 8 + m.1.val) % 8) + 8 * ((c / 8 + m.2.val) % 8)

def rowOf (s : Sym) (i : Nat) : Array Lit := s.extract (i * 64) ((i+1) * 64)

def symForward (s : Sym) (r : Nat) (cost : Array Lit) : Build (Sym × Array Lit) := do
  let mut s := s
  let mut cost := cost
  -- For each state bit read so far: its place (row, cell), its difference
  -- literal, the difference literal of the reading gate's other input, the
  -- gate's output difference, and whether the bit is the gate's "other" input.
  let mut readers : Array ((Nat × Nat) × (Lit × Lit × Lit × Bool)) := #[]
  let mut written : Array Bool := Array.replicate 16 false
  for h in D.hunts do
    for c in [0:64] do
      let pc := srcCell c h.pm
      let oc := srcCell c h.om
      let p := s[h.pred * 64 + pc]!
      let o := s[h.other * 64 + oc]!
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
          let notTied ← orLit #[mine, -theirs, -theirOther]
          let x ← xorLit #[z, theirZ]
          add #[notTied, if isOther != theirIsOther then x else -x]
          let off ← orLit #[-charge, -notTied]
          charge ← orLit #[-off]
        | none =>
          readers := readers.push (key, (mine, theirs, z, isOther))
      cost := cost.push charge
      s := s.set! (h.prey * 64 + c) (← xorLit #[s[h.prey * 64 + c]!, z])
    written := written.set! h.prey true
  for k in [0:16] do
    let dst := (k + D.jump) % 16
    let ms := (D.leak r k).toArray
    if ms.isEmpty then
      continue
    let src := rowOf s k
    for c in [0:64] do
      let xs := #[s[dst * 64 + c]!] ++ ms.map fun m => src[srcCell c m]!
      s := s.set! (dst * 64 + c) (← xorLit xs)
  for i in [0:16] do
    let ms := (D.spread r i).toArray
    let old := rowOf s i
    for c in [0:64] do
      let xs := #[old[c]!] ++ ms.map fun m => old[srcCell c m]!
      s := s.set! (i * 64 + c) (← xorLit xs)
  return (s, cost)

def cellOr (s : Sym) : Build (Array Lit) := do
  let mut out := #[]
  for c in [0:64] do
    out := out.push (← orLit ((Array.range 16).map fun i => s[i*64+c]!))
  return out

def model (n start k : Nat) : Build (Array Lit) := do
  let mut a ← freshN 1024
  let mut units : Array Lit := #[]
  for t in [0:n] do
    let act ← cellOr a
    if t = 0 then add #[act[0]!]
    units := units ++ act ++ act
    if t + 1 = n then break
    let e ← freshN 1024
    let (next, u) ← symForward e (start+t) units
    let out ← cellOr e
    for c in [0:64] do
      add #[-act[c]!, out[c]!]
      add #[act[c]!, -out[c]!]
    a := next
    units := u
  let _ ← atMost units k
  return units

def build (n start w : Nat) : Cnf :=
  ((model n start (w-1)).run {}).2

def cnfText (n start w : Nat) : String := dimacs (build n start w)

def formula (n start w : Nat) : Std.Sat.CNF Nat := toCNF (build n start w)

def check (n start w : Nat) (cert : String) : Bool :=
  Std.Tactic.BVDecide.Reflect.verifyCert (formula n start w) cert

theorem check_sound (n start w : Nat) (cert : String) (h : check n start w cert = true) :
    (formula n start w).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ _ h

end PheroHash.Security.PH256Encoder
