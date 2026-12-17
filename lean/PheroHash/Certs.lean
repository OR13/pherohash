/-
Checking the SAT bounds of `rust/src/eco.rs` with Lean's verified LRAT
checker.

`rust/examples/eco.rs cert` writes a CNF (DIMACS) saying "some trail weighs
less than `w` bits" and CaDiCaL's LRAT proof that it is unsatisfiable.
`verifyCert` is the checker `bv_decide` uses; `verifyCert_correct` proves
that it only accepts unsatisfiable formulas. What this does *not* check:
that the CNF encodes the trail model faithfully (that is the Rust encoder,
tested in `eco.rs`), nor that the model's weights bound real trails.
-/
import Std.Tactic.BVDecide

namespace PheroHash.Certs

open Std.Sat

/-- DIMACS to `CNF Nat`: variable `v` becomes `v - 1`, the inverse of
`CNF.dimacs` (which adds 1 because 0 is not a DIMACS variable). -/
def parseDimacs (s : String) : CNF Nat := Id.run do
  let mut cnf : CNF Nat := .empty
  let mut lits : List (Literal Nat) := []
  for line in s.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "c" || line.startsWith "p" then continue
    for tok in line.splitOn " " do
      if tok.isEmpty then continue
      match tok.toInt? with
      | some 0 =>
        cnf := cnf.add (.ofLiterals lits.reverse)
        lits := []
      | some i => lits := (i.natAbs - 1, decide (0 < i)) :: lits
      | none => pure ()
  return cnf

/-- The checker's answer: `true` only if `cert` proves `cnf` unsatisfiable. -/
def check (cnf cert : String) : Bool :=
  Std.Tactic.BVDecide.Reflect.verifyCert (parseDimacs cnf) cert

/-- Why `check` can be trusted: Lean's soundness theorem for the checker. -/
theorem check_sound (cnf cert : String) (h : check cnf cert = true) :
    (parseDimacs cnf).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ _ h

end PheroHash.Certs
