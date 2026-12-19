/-!
# The rule κ

Daemen's invertible degree-3 cellular automaton rule, on a ring of `n` cells.
Kept in its own file so that the exhaustive κ tables (`Tables.lean`) do not
depend on the rest of the specification.
-/

namespace PheroHash

/-- κ on a ring of `n` cells held in a `BitVec n`:
`y_j = x_j + (1 + x_{j+1}) x_{j+2} + (1 + x_{j+1}) (1 + x_{j+3}) x_{j+4}`. -/
def kappa {n : Nat} (x : BitVec n) : BitVec n :=
  let n1 := ~~~ x.rotateRight 1
  x ^^^ (n1 &&& x.rotateRight 2) ^^^ (n1 &&& ~~~ x.rotateRight 3 &&& x.rotateRight 4)

end PheroHash
