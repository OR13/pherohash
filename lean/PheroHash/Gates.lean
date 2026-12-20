/-!
# The cost of one hunt gate (PH-32.unconfirmed)

A hunt computes, for every cell, `prey ^= pred AND NOT other`. The trail
model charges an active gate 1 bit in a differential trail and 2 bits in a
linear trail. These are the exact facts behind those two numbers, for the
one-bit gate `g a b = a AND NOT b`, checked over all inputs.

They are two of the per-component facts the model rests on. The theorem
that composes them into "the model never overstates a real trail's weight"
(counted gate by gate; see `Dependence.lean` for why not as a probability)
is not written yet.
-/

namespace PheroHash

def gate (a b : Bool) : Bool := a && !b

/-- Number of inputs `(a, b)` for which the input difference `(da, db)`
gives the output difference `dz`. -/
def gateDiffCount (da db dz : Bool) : Nat :=
  ([(false, false), (false, true), (true, false), (true, true)].filter fun (a, b) =>
    (gate a b ^^ gate (a ^^ da) (b ^^ db)) == dz).length

/-- Differential: a nonzero input difference gives any output difference
for at most 2 of the 4 inputs, probability at most 1/2: at least 1 bit. -/
theorem gate_diff : ∀ da db dz, (da || db) = true → gateDiffCount da db dz ≤ 2 := by
  decide

/-- Correlation sum (out of 4) between the output and the input mask `(ma, mb)`. -/
def gateCor (ma mb : Bool) : Int :=
  ([(false, false), (false, true), (true, false), (true, true)].map fun (a, b) =>
    if ((ma && a) ^^ (mb && b) ^^ gate a b) then (-1 : Int) else 1).sum

/-- Linear: the output correlates with every input mask by exactly ±1/2,
squared 1/4: 2 bits. -/
theorem gate_cor : ∀ ma mb, (gateCor ma mb).natAbs = 2 := by
  decide

end PheroHash
