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

/-- Repeated reads in the fixed PH-256 Hunt graph. A tie uses the
current gate's pred/other role, the old gate's role, its index and
the offset of the earlier gate's output cell. The row-15 read after
its write is deliberately not tied. -/
structure TieRead where
  currentOther : Bool
  oldOther : Bool
  oldGate : Nat
  offset : PheroHash.General.Cell 8

def tieSchedule (g : Nat) : List TieRead :=
  match g with
  | 3 => [⟨true,false,0,(7,4)⟩]
  | 4 => [⟨true,true,1,(7,2)⟩]
  | 6 => [⟨false,false,3,(2,3)⟩,⟨true,false,4,(3,2)⟩]
  | 7 => [⟨true,false,2,(2,0)⟩]
  | _ => []

structure GateRead where
  p : Lit
  o : Lit
  z : Lit
  newPrey : Lit
  charge : Lit
  deriving Inhabited

structure TieOperand where
  mine : Lit
  theirs : Lit
  theirOther : Lit
  theirZ : Lit
  opposite : Bool

structure GateSpec where
  p : Lit
  o : Lit
  prey : Lit
  ties : List TieOperand

def tieOperand (p o : Lit) (hist : Array (Array GateRead)) (c : Nat)
    (t : TieRead) : TieOperand :=
  let old := hist[t.oldGate]![srcCell c t.offset]!
  ⟨if t.currentOther then o else p, if t.currentOther then p else o,
   if t.oldOther then old.p else old.o, old.z, t.currentOther != t.oldOther⟩

def applyTies (z charge : Lit) : List TieOperand → Build Lit
  | [] => pure charge
  | t::ts => fun f =>
    let r := (tiedCharge t.mine t.theirs t.theirOther z t.theirZ charge t.opposite).run f
    (applyTies z r.1 ts).run r.2

def huntCell (sp : GateSpec) : Build GateRead := do
  let active ← orLit #[sp.p,sp.o]
  let z ← maybe #[active]
  let charge ← applyTies z active sp.ties
  let prey ← xorPair sp.prey z
  return ⟨sp.p,sp.o,z,prey,charge⟩

def gateAt (g : Nat) : PheroHash.General.Hunt 8 :=
  D.hunts.getD g ⟨0,0,(0,0),0,(0,0)⟩

def gateSpec (s : Sym) (hist : Array (Array GateRead)) (g c : Nat) : GateSpec :=
  let h := gateAt g
  let p := s[h.pred*64+srcCell c h.pm]!
  let o := s[h.other*64+srcCell c h.om]!
  ⟨p,o,s[h.prey*64+c]!, (tieSchedule g).map (tieOperand p o hist c)⟩

def huntMany : List GateSpec → Build (List GateRead)
  | [] => pure []
  | sp::sps => fun f =>
    let r := (huntCell sp).run f
    let rest := (huntMany sps).run r.2
    (r.1::rest.1,rest.2)

def gateSpecs (s : Sym) (hist : Array (Array GateRead)) (g : Nat) : List GateSpec :=
  (List.range 64).map (gateSpec s hist g)

def huntRow (s : Sym) (hist : Array (Array GateRead)) (g : Nat) : Build (Sym × Array GateRead) :=
  fun f =>
    let r := (huntMany (gateSpecs s hist g)).run f
    let ys := r.1.toArray
    ((replaceRow s (gateAt g).prey (ys.map GateRead.newPrey),ys),r.2)

def huntProgram (s : Sym) (hist : Array (Array GateRead)) (cost : Array Lit) :
    List Nat → Build (Sym × Array Lit)
  | [] => pure (s,cost)
  | g::gs => fun f =>
    let r := (huntRow s hist g).run f
    (huntProgram r.1.1 (hist.push r.1.2) (cost ++ r.1.2.map GateRead.charge) gs).run r.2

def symHunt (s : Sym) (cost : Array Lit) : Build (Sym × Array Lit) :=
  huntProgram s #[] cost (List.range 8)

def symForward (s : Sym) (r : Nat) (cost : Array Lit) : Build (Sym × Array Lit) :=
  fun f =>
    let h := (symHunt s cost).run f
    let l := (linearTail h.1.1 r).run h.2
    ((l.1,h.1.2),l.2)

def cellInputs (s : Sym) : List (Array Lit) :=
  (List.range 64).map fun c => (Array.range 16).map fun i => s[i*64+c]!

def cellOr (s : Sym) : Build (Array Lit) := orManyArray (cellInputs s)

def activityClauses (act out : Array Lit) : List Clause :=
  (List.range 64).flatMap fun c => [#[-act[c]!,out[c]!],#[act[c]!,-out[c]!]]

def matchActivity (act out : Array Lit) : Build Unit :=
  modify fun f => { f with clauses := f.clauses ++ (activityClauses act out).toArray }

def nextStep (start : Nat) (act units : Array Lit) : Build (Sym × Array Lit) :=
  fun f =>
    let e := (freshN 1024).run f
    let next := (symForward e.1 start units).run e.2
    let out := (cellOr e.1).run next.2
    (next.1,((matchActivity act out.1).run out.2).2)

/-- Recursive round window, preserving the original allocation and clause order.
Only the initial round anchors cell zero; the final round omits Hunt. -/
def window (start : Nat) (first : Bool) (a : Sym) (units : Array Lit) :
    Nat → Build (Array Lit)
  | 0 => pure units
  | n+1 => fun f =>
    let act := (cellOr a).run f
    let f' := if first then ((add #[act.1[0]!]).run act.2).2 else act.2
    let u := units ++ act.1 ++ act.1
    match n with
    | 0 => (u,f')
    | m+1 =>
      let next := (nextStep start act.1 u).run f'
      (window (start+1) false next.1.1 next.1.2 (m+1)).run next.2

def model (n start k : Nat) : Build (Array Lit) := fun f =>
  let a := (freshN 1024).run f
  let w := (window start true a.1 #[] n).run a.2
  let c := (atMost w.1 k).run w.2
  (w.1,c.2)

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
