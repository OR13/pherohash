import PheroHash.Bound.Counter

/-! The 3-round statement given to `bv_decide`, start round 3 modulo 4.
A file of its own: the proof it stores is large. See
`PheroHash/Bound.lean`. -/

namespace PheroHash.Bound

open PheroHash PheroHash.Trail PheroHash.HuntCost

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem counter3_3 (a b c b' c' : State) (wa w0 w1 w2 w3 wn v0 v1 v2 v3 wm : Word)
    (ea : wa = activeCells a) (e0 : w0 = gates0 ⟨a, b, c⟩) (e1 : w1 = gates1 ⟨a, b, c⟩)
    (e2 : w2 = gates2 ⟨a, b, c⟩) (e3 : w3 = gates3 ⟨a, b, c⟩ &&& ~~~ tied ⟨a, b, c⟩)
    (en : wn = activeCells (lin 3 c))
    (f0 : v0 = gates0 ⟨lin 3 c, b', c'⟩) (f1 : v1 = gates1 ⟨lin 3 c, b', c'⟩)
    (f2 : v2 = gates2 ⟨lin 3 c, b', c'⟩)
    (f3 : v3 = gates3 ⟨lin 3 c, b', c'⟩ &&& ~~~ tied ⟨lin 3 c, b', c'⟩)
    (em : wm = activeCells (lin 0 c'))
    (hv : Valid ⟨a, b, c⟩) (hv' : Valid ⟨lin 3 c, b', c'⟩) (hn : activeCells a ≠ 0) :
    (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW
      (tickW (tickW 0 wa) wa) w0) w1) w2) w3) wn) wn) v0) v1) v2) v3) wm) wm).getLsbD 25
      = true := by
  obtain ⟨hc, k0, k2, k3, k6, g0, g1, g2, g3, ties⟩ := hv
  obtain ⟨hc', k0', k2', k3', k6', g0', g1', g2', g3', ties'⟩ := hv'
  simp only [lin, spreadStep, leakStep, List.range, List.range.loop, List.foldl, row_setRow,
    activeCells, gates0, gates1, gates2, gates3, tied, out, moved, leak, leakDrift,
    spread, spreadDrift, jump, List.getD_cons_zero, List.getD_cons_succ, drifted,
    Nat.reduceAdd, Nat.reduceMod, row8]
    at ea e0 e1 e2 e3 en hc k0 k2 k3 k6 g0 g1 g2 g3 ties hn f0 f1 f2 f3 em hc' k0' k2' k3' k6' g0' g1' g2' g3' ties'
  simp [move]
    at ea e0 e1 e2 e3 en hc k0 k2 k3 k6 g0 g1 g2 g3 ties hn f0 f1 f2 f3 em hc' k0' k2' k3' k6' g0' g1' g2' g3' ties'
  simp only [tickW, tick, List.range, List.range.loop, List.foldl]
  generalize row a 0 = a0 at *; generalize row a 1 = a1 at *; generalize row a 2 = a2 at *; generalize row a 3 = a3 at *; generalize row a 4 = a4 at *; generalize row a 5 = a5 at *; generalize row a 6 = a6 at *; generalize row a 7 = a7 at *
  generalize row b 0 = b0 at *; generalize row b 1 = b1 at *; generalize row b 2 = b2 at *; generalize row b 3 = b3 at *; generalize row b 4 = b4 at *; generalize row b 5 = b5 at *; generalize row b 6 = b6 at *; generalize row b 7 = b7 at *
  generalize row c 0 = c0 at *; generalize row c 1 = c1 at *; generalize row c 2 = c2 at *; generalize row c 3 = c3 at *; generalize row c 4 = c4 at *; generalize row c 5 = c5 at *; generalize row c 6 = c6 at *; generalize row c 7 = c7 at *
  generalize row b' 0 = p0 at *; generalize row b' 1 = p1 at *; generalize row b' 2 = p2 at *; generalize row b' 3 = p3 at *; generalize row b' 4 = p4 at *; generalize row b' 5 = p5 at *; generalize row b' 6 = p6 at *; generalize row b' 7 = p7 at *
  generalize row c' 0 = q0 at *; generalize row c' 1 = q1 at *; generalize row c' 2 = q2 at *; generalize row c' 3 = q3 at *; generalize row c' 4 = q4 at *; generalize row c' 5 = q5 at *; generalize row c' 6 = q6 at *; generalize row c' 7 = q7 at *
  bv_decide (config := { timeout := 7200 })

end PheroHash.Bound
