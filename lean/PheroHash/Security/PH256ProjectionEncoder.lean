import PheroHash.Security.PH256Exact
import PheroHash.Security.PH256ProjectionExample

/-! Actual-state CNF for the five-state criterion. Structural round and
derivative witnesses are verified here; the top-level unpinned
semantic-to-CNF coverage theorem is in PH256ProjectionWitness.lean.
No unpinned full-round UNSAT certificate is established. -/
namespace PheroHash.Security.PH256ProjectionEncoder
open PheroHash.Encoder
open PheroHash.Security.PH256Exact
open PheroHash.Security.PH256CnfWitness
open PheroHash.Security.CnfWitness
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256Model
open PheroHash.Security.PH256LinearWitness

def equalLit (a b : Lit) : Build Unit := do
  add #[-a,b]
  add #[a,-b]

def equalClauses (a b : Sym) (n : Nat) : List Clause :=
  (List.range n).flatMap fun i => [#[-a[i]!,b[i]!],#[a[i]!,-b[i]!]]

def equalPrefix (a b : Sym) (n : Nat) : Build Unit := fun f =>
  ((), {f with clauses := f.clauses ++ (equalClauses a b n).toArray})

def distinctStates (a b : Sym) : Build Unit := fun f =>
  let z := (exactXor a b).run f
  (add z.1).run z.2

inductive Constraint where
  | equal (a b : Sym) (n : Nat)
  | distinct (a b : Sym)
  | nonzero (a : Sym)

def constraint : Constraint → Build Unit
  | .equal a b n => equalPrefix a b n
  | .distinct a b => distinctStates a b
  | .nonzero a => add a

def constraints : List Constraint → Build Unit
  | [] => pure ()
  | c::cs => fun f => (constraints cs).run ((constraint c).run f).2

def endpoint (d s : Sym) (r n : Nat) : Build Sym := fun f =>
  let t := (exactXor s d).run f
  let x := (exactPrefix r s n).run t.2
  let y := (exactPrefix r t.1 n).run x.2
  (exactXor y.1 x.1).run y.2

theorem endpoint_shape (d s : Sym) (r n : Nat) (f : Cnf) :
    (endpoint d s r n).run f =
      let t := (exactXor s d).run f
      let x := (exactPrefix r s n).run t.2
      let y := (exactPrefix r t.1 n).run x.2
      (exactXor y.1 x.1).run y.2 := rfl

theorem symBounded_mono (f g : Cnf) (a : Sym) (hm : f.vars ≤ g.vars)
    (h : symBounded f a) : symBounded g a :=
  fun l hl => valid_mono _ _ hm _ (h l hl)

/-- Exact actual derivative circuit: both actual permutations start from
the original base and its companion, then XOR the two actual outputs.
No differential relaxation or free gate difference occurs. -/
theorem endpoint_witness (f : Cnf) (v : Assignment) (d s : Sym) (delta base : S)
    (r n : Nat) (hb : bounded f) (hs : satisfied f v)
    (hd : symBounded f d) (hsv : symBounded f s)
    (hdelta : represents v d delta) (hbase : represents v s base) :
    Nonempty (SymWitness f v ((endpoint d s r n).run f) (diffAt r n delta base)) := by
  have pt := exactXor_witness f v s d base delta hb hs hsv hd hbase hdelta
  rw [endpoint_shape]
  dsimp only
  generalize et : (exactXor s d).run f = t at pt ⊢
  have hx := exactPrefix_witness t.2 pt.w s base r n pt.bounds pt.sat
    (symBounded_mono _ _ _ pt.monotone hsv)
    (represents_agreeThrough _ _ _ _ _ hsv hbase pt.agreement)
  generalize ex : (exactPrefix r s n).run t.2 = x at hx ⊢
  obtain ⟨px⟩ := hx
  have hy := exactPrefix_witness x.2 px.w t.1 (sxor base delta) r n px.bounds px.sat
    (symBounded_mono _ _ _ px.monotone pt.symBound)
    (represents_agreeThrough _ _ _ _ _ pt.symBound pt.repr px.agreement)
  generalize ey : (exactPrefix r t.1 n).run x.2 = y at hy ⊢
  obtain ⟨py⟩ := hy
  have po := exactXor_witness y.2 py.w y.1 x.1 _ _ py.bounds py.sat py.symBound
    (symBounded_mono _ _ _ py.monotone px.symBound) py.repr
    (represents_agreeThrough _ _ _ _ _ px.symBound px.repr py.agreement)
  generalize eo : (exactXor y.1 x.1).run y.2 = out at po ⊢
  exact ⟨⟨po.w,agree_trans _ _ _ _ _ (Nat.le_trans (Nat.le_trans pt.monotone px.monotone) py.monotone)
    (agree_trans _ _ _ _ _ (Nat.le_trans pt.monotone px.monotone)
      (agree_trans _ _ _ _ _ pt.monotone pt.agreement px.agreement) py.agreement) po.agreement,
    Nat.le_trans (Nat.le_trans (Nat.le_trans pt.monotone px.monotone) py.monotone) po.monotone,
    po.bounds,po.sat,po.symBound,po.repr⟩⟩

def pin (s : Sym) (bits : Array Bool) : Build Unit := do
  for i in [0:1024] do
    add #[if bits[i]! then s[i]! else -s[i]!]

/-- One contiguous input block, shared difference first, then
the five 1024-bit base states in row-major state order. -/
def subState (a : Sym) (i : Nat) : Sym :=
  (Array.range 1024).map fun j => a[i*1024+j]!

def baseStates (a : Sym) : List Sym :=
  (List.range 5).map fun i => subState a (i+1)

def inputConstraints (a : Sym) : List Constraint :=
  (.nonzero (subState a 0)) ::
    ((List.range 5).flatMap fun i =>
      if i = 0 then [] else
        (.equal (subState a 1) (subState a (i+1)) 766) ::
          ((List.range i).map fun j => .distinct (subState a (j+1)) (subState a (i+1))))

def endpointProgram (d : Sym) (r n : Nat) : List Sym → Build (List Sym)
  | [] => pure []
  | x::xs => fun f =>
    let e := (endpoint d x r n).run f
    let rest := (endpointProgram d r n xs).run e.2
    (e.1::rest.1,rest.2)

def outputConstraints : List Sym → List Constraint
  | [] => []
  | x::xs => xs.map (fun y => .equal x y 1024)

def queryCore (inputs : List Constraint) (d : Sym) (bases : List Sym) (r n : Nat) : Build Unit := fun f =>
  let p := (constraints inputs).run f
  let e := (endpointProgram d r n bases).run p.2
  (constraints (outputConstraints e.1)).run e.2

def queryBody (a : Sym) (r n : Nat) : Build Unit :=
  queryCore (inputConstraints a) (subState a 0) (baseStates a) r n

def allocateQuery (n : Nat) (body : Sym → Build Unit) : Build Unit := fun f =>
  let block := (freshN n).run f
  (body block.1).run block.2

def queryUnpinned (r n : Nat) : Build Unit :=
  allocateQuery 6144 (fun a => queryBody a r n)

def queryPinned (r n : Nat) : Build Unit :=
  allocateQuery 6144 fun a => do
    pin (subState a 0) (stateBits (PH256ProjectionExample.bitState 0))
    for i in [0:5] do
      pin (subState a (i+1)) (stateBits (PH256ProjectionExample.sample (Fin.ofNat 5 i)))
    queryBody a r n

/-- Five actual base states, shared nonzero difference, pairwise
distinctness, equal retained coordinates and equal actual endpoint
differences. Optional pinning is for concrete regressions only. -/
def query (r n : Nat) (examplePin : Bool := false) : Build Unit :=
  if examplePin then queryPinned r n else queryUnpinned r n

def build (r n : Nat) (examplePin : Bool := false) : Cnf :=
  ((query r n examplePin).run {}).2

def formula (r n : Nat) (examplePin : Bool := false) : Std.Sat.CNF Nat :=
  toCNF (build r n examplePin)

def cnfText (r n : Nat) (examplePin : Bool := false) : String :=
  dimacs (build r n examplePin)

end PheroHash.Security.PH256ProjectionEncoder
