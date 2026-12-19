import PheroHash.Spec

/-!
# The round constants break every translation (PH-32.unconfirmed)

Hunt, leak, spread and react treat all 16 cells alike: moving every cell by
the same nonzero move `(a, b)` commutes with them. Only the round constants
tell cells apart. In every one of the 44 rounds, and for each of the 15
nonzero moves, some row of the round constant is changed by the move, so no
round is left with a translation symmetry.
-/

namespace PheroHash

/-- Does the move `(a, b)` leave all 8 rows of round `r`'s constant unchanged? -/
def constantFixedBy (r a b : Nat) : Bool :=
  (List.range 8).all fun i =>
    let c : Word := (rcWords[r * 8 + i]!).setWidth 16
    move c ((a : Int), (b : Int)) == c

theorem constants_break_translations :
    ((List.range rounds).all fun r => (List.range 4).all fun a => (List.range 4).all fun b =>
      (a == 0 && b == 0) || !constantFixedBy r a b) = true := by
  native_decide

end PheroHash
