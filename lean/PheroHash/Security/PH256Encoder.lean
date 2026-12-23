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

/-- All outputs of a row read the same pre-step state. This is the
historical leak/spread snapshot rule. -/
def rowSpecs (s : Sym) (dst src : Nat) (ms : List (PheroHash.General.Cell 8)) :
    List (Lit × List Lit) :=
  (List.range 64).map fun c => (s[dst*64+c]!,
    ms.map fun m => s[src*64+srcCell c m]!)

def replaceRow (s : Sym) (dst : Nat) (ys : Array Lit) : Sym :=
  (Array.range s.size).map fun i => if i/64 = dst then ys[i%64]! else s[i]!

def linearRow (s : Sym) (dst src : Nat) (ms : List (PheroHash.General.Cell 8)) : Build Sym :=
  fun f => let r := (xorMany (rowSpecs s dst src ms)).run f
           (replaceRow s dst r.1.toArray,r.2)

def leakProgram (r : Nat) : List (Nat × Nat × List (PheroHash.General.Cell 8)) :=
  ((List.range 16).filter fun k => !(D.leak r k).isEmpty).map fun k =>
    ((k+D.jump)%16,k,D.leak r k)

def spreadProgram (r : Nat) : List (Nat × Nat × List (PheroHash.General.Cell 8)) :=
  (List.range 16).map fun i => (i,i,D.spread r i)

def linearProgram (s : Sym) : List (Nat × Nat × List (PheroHash.General.Cell 8)) → Build Sym
  | [] => pure s
  | (dst,src,ms)::rest => fun f =>
    let r := (linearRow s dst src ms).run f
    (linearProgram r.1 rest).run r.2

def linearTail (s : Sym) (r : Nat) : Build Sym :=
  linearProgram s (leakProgram r ++ spreadProgram r)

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
          charge ← tiedCharge mine theirs theirOther z theirZ charge (isOther != theirIsOther)
        | none =>
          readers := readers.push (key, (mine, theirs, z, isOther))
      cost := cost.push charge
      s := s.set! (h.prey * 64 + c) (← xorLit #[s[h.prey * 64 + c]!, z])
    written := written.set! h.prey true
  s ← linearTail s r
  return (s, cost)

def cellInputs (s : Sym) : List (Array Lit) :=
  (List.range 64).map fun c => (Array.range 16).map fun i => s[i*64+c]!

def cellOr (s : Sym) : Build (Array Lit) := orManyArray (cellInputs s)

def activityClauses (act out : Array Lit) : List Clause :=
  (List.range 64).flatMap fun c => [#[-act[c]!,out[c]!],#[act[c]!,-out[c]!]]

def matchActivity (act out : Array Lit) : Build Unit :=
  modify fun f => { f with clauses := f.clauses ++ (activityClauses act out).toArray }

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
    matchActivity act out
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
