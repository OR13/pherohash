import PheroHash.Security.PH256Exact
import PheroHash.Security.PH256ProjectionExample

/-! Experimental actual-state CNF for the five-state criterion. The
round and state-XOR subcircuits have universal constructive witnesses.
The top-level clause composition still requires a coverage theorem
before an UNSAT result can be interpreted as a probability proof. -/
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

def equalPrefix (a b : Sym) (n : Nat) : Build Unit := do
  for i in [0:n] do
    equalLit a[i]! b[i]!

def distinctStates (a b : Sym) : Build Unit := do
  let z ← exactXor a b
  add z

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

/-- Five full base states, shared nonzero difference, pairwise distinct
inputs, agreement on the first 766 row-major coordinates and equal
actual endpoint differences. Optionally pin the known one-round
witness to validate the generated circuit against a concrete trace. -/
def query (r n : Nat) (examplePin : Bool := false) : Build Unit := do
  let d ← freshN 1024
  let mut xs : Array Sym := #[]
  for _i in [0:5] do
    let s ← freshN 1024
    xs := xs.push s
  add d
  if examplePin then
    pin d (stateBits (PH256ProjectionExample.bitState 0))
    for i in [0:5] do
      pin xs[i]! (stateBits (PH256ProjectionExample.sample (Fin.ofNat 5 i)))
  for i in [1:5] do
    equalPrefix xs[0]! xs[i]! 766
    for j in [0:i] do
      distinctStates xs[j]! xs[i]!
  let out ← endpoint d xs[0]! r n
  for i in [1:5] do
    let other ← endpoint d xs[i]! r n
    equalPrefix out other 1024

def build (r n : Nat) (examplePin : Bool := false) : Cnf :=
  ((query r n examplePin).run {}).2

def formula (r n : Nat) (examplePin : Bool := false) : Std.Sat.CNF Nat :=
  toCNF (build r n examplePin)

def cnfText (r n : Nat) (examplePin : Bool := false) : String :=
  dimacs (build r n examplePin)

end PheroHash.Security.PH256ProjectionEncoder
