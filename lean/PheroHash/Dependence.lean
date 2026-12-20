import PheroHash.Linear

/-!
# Two hunts of one round can depend on each other (PH-32.unconfirmed)

The trail model charges every active hunt gate 1 bit, as if the gates were
independent. Inside one hunt they are. Across hunts they need not be: hunt 2
(`prey 5, predator 6, other 7`) and hunt 3 (`prey 4, predator 5, other 6`)
both read row 6.

The theorem below is one exact case. The input difference has one bit in
row 7 and one bit in row 5. It makes one gate of hunt 2 and one gate of
hunt 3 active, so the model charges 2 bits. But the difference after the
whole Hunt step is the one named below exactly when one bit of row 6 is 0:
for half of all states, a real cost of 1 bit.

So for the Hunt step taken as a whole, the model can charge more than the
real cost. A trail weight in the model is a sum of per-gate costs; it is a
probability only if the gates are independent, and this shows they are not
always.
-/

namespace PheroHash

theorem row_setRow (s : State) (i j : Nat) (w : Word) :
    row (setRow s i w) j = if i % 8 = j % 8 then w else row s j := by
  by_cases h : i % 8 = j % 8
  · simp [h, row, setRow, Vector.getD, Nat.mod_lt]
  · simp [h, row_setRow_ne _ _ _ _ h]

/-- The difference in row `i` after Hunt, for the states `s` and `s ⊕ d`. -/
def huntDiff (s d : State) (i : Nat) : Word := row (hunt (xorState s d)) i ^^^ row (hunt s) i

/-- Input difference: bit 0 of row 7 and bit 10 of row 5. The output
difference "the same two bits, plus bit 15 of row 4" appears exactly when
bit 7 of row 6 is 0: probability 1/2, where the model charges 2 bits. -/
theorem hunt_dependence (s d : State)
    (h0 : row d 0 = 0) (h1 : row d 1 = 0) (h2 : row d 2 = 0) (h3 : row d 3 = 0)
    (h4 : row d 4 = 0) (h5 : row d 5 = 0x0400#16) (h6 : row d 6 = 0)
    (h7 : row d 7 = 0x0001#16) :
    (huntDiff s d 0 = 0 ∧ huntDiff s d 1 = 0 ∧ huntDiff s d 2 = 0 ∧ huntDiff s d 3 = 0 ∧
      huntDiff s d 4 = 0x8000#16 ∧ huntDiff s d 5 = 0x0400#16 ∧ huntDiff s d 6 = 0 ∧
      huntDiff s d 7 = 0x0001#16)
    ↔ (row s 6).getLsbD 7 = false := by
  simp only [huntDiff, hunt, hunts, List.foldl, row_setRow, row_xorState, h0, h1, h2, h3, h4,
    h5, h6, h7]
  simp [move]
  generalize row s 0 = a0; generalize row s 1 = a1; generalize row s 2 = a2
  generalize row s 3 = a3; generalize row s 4 = a4; generalize row s 5 = a5
  generalize row s 6 = a6; generalize row s 7 = a7
  bv_decide

end PheroHash
