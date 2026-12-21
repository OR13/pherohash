import PheroHash.Bound.Counter

/-!
# The unary counter of the 4-round trail bound (PH-32.unconfirmed)

The counter of `Bound/Counter.lean`, 40 bits wide. See
`PheroHash/Bound/Four.lean`.
-/

namespace PheroHash.Bound

open PheroHash PheroHash.Trail PheroHash.HuntCost

/-- Shift a one in when `b` is set. -/
def tick40 (s : BitVec 40) (b : Bool) : BitVec 40 :=
  (s <<< (BitVec.ofBool b).zeroExtend 40) ||| (BitVec.ofBool b).zeroExtend 40

/-- One tick for each set bit of `w`. -/
def tickW40 (s : BitVec 40) (w : Word) : BitVec 40 :=
  (List.range 16).foldl (fun s i => tick40 s (w.getLsbD i)) s

end PheroHash.Bound
