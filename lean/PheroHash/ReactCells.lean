import PheroHash.Bijection

/-!
# React is the rule κ, cell by cell (PH-32.unconfirmed)

The state is a 4 by 4 torus of 16 cells with 8 chemicals each, held as
eight 16-bit rows: bit `x + 4 y` of row `i` is chemical `i` of cell
`(x, y)`. The react step computes whole rows at once, κ's ring running
down the rows. Here a cell is read out of the state (`cellOf`), and react
is proven to be κ applied to the 8 chemicals of each of the 16 cells
separately:

    cellOf (react s) c = kappa (cellOf s c)

for every state `s` and every cell `c`. React never mixes cells; the
pheromone layer (hunt, leak, spread) is what does.

Both sides are compared bit by bit. The per-bit goals are first reduced
with `simp only`, which keeps `getLsbD` terms as they are: the default
simp set rewrites `x.getLsbD i` into `x[i]` whenever `i < w` is decidable
on the spot, and the append lemmas of `x ++ y` are not in it. A second,
full `simp` then resolves the branch conditions and the row indices.
-/

namespace PheroHash

/-- The 8 chemicals of cell `c`: bit `i` of the result is chemical `i`,
bit `c` of row `i`, of `s`. -/
def cellOf (s : State) (c : Nat) : BitVec 8 :=
  BitVec.ofBool ((s.get 7).getLsbD c) ++ BitVec.ofBool ((s.get 6).getLsbD c) ++
  BitVec.ofBool ((s.get 5).getLsbD c) ++ BitVec.ofBool ((s.get 4).getLsbD c) ++
  BitVec.ofBool ((s.get 3).getLsbD c) ++ BitVec.ofBool ((s.get 2).getLsbD c) ++
  BitVec.ofBool ((s.get 1).getLsbD c) ++ BitVec.ofBool ((s.get 0).getLsbD c)

/-- **React is κ on every cell**: reading cell `c` out of the state before
and after the react step is applying the rule κ of `Kappa.lean` to the
cell's 8 chemicals. -/
theorem react_cell (s : State) (c : Nat) (hc : c < 16) :
    cellOf (react s) c = kappa (cellOf s c) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have hd : decide (c < 16) = true := decide_eq_true hc
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [react, get_ofFn, cellOf, kappa, BitVec.getLsbD_xor, BitVec.getLsbD_and,
        BitVec.getLsbD_not, BitVec.getLsbD_rotateRight, BitVec.getLsbD_append,
        BitVec.getLsbD_ofBool];
      simp [hd])

end PheroHash
