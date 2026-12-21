import PheroHash.LinTrail
import PheroHash.Bound.Counter

/-! The 3-round linear statement given to `bv_decide`, start round 0
modulo 4. See `PheroHash/LinBound.lean`. -/

namespace PheroHash.Bound

open PheroHash PheroHash.Trail PheroHash.LinTrail

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem lcounter3_0 (a m0 m1 m2 m3 a' m0' m1' m2' m3' n : State)
    (wa u0 u1 u2 u3 wn v0 v1 v2 v3 wm : Word)
    (ea : wa = activeCells a) (e0 : u0 = row m1 7) (e1 : u1 = row m2 1) (e2 : u2 = row m3 5)
    (e3 : u3 = row (linT 0 a') 4 &&& ~~~ LinTrail.tied ⟨a, m0, m1, m2, m3, linT 0 a'⟩)
    (en : wn = activeCells a')
    (f0 : v0 = row m1' 7) (f1 : v1 = row m2' 1) (f2 : v2 = row m3' 5)
    (f3 : v3 = row (linT 1 n) 4 &&& ~~~ LinTrail.tied ⟨a', m0', m1', m2', m3', linT 1 n⟩)
    (em : wm = activeCells n)
    (hv : LBasic ⟨a, m0, m1, m2, m3, linT 0 a'⟩)
    (hv' : LBasic ⟨a', m0', m1', m2', m3', linT 1 n⟩) (hn : activeCells a ≠ 0) :
    (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW 0 wa) u0) u1)
      u2) u3) wn) v0) v1) v2) v3) wm).getLsbD 12 = true := by
  obtain ⟨hc, h0, h1, h2, h3⟩ := hv
  obtain ⟨hc', h0', h1', h2', h3'⟩ := hv'
  simp only [HuntOK, huntAt, hunts, List.getD_cons_zero, List.getD_cons_succ, LinTrail.tied,
    linT, leakT, spreadT, List.range, List.range.loop, List.reverse, List.reverseAux, List.foldl,
    row_setRow, activeCells, movedT, leak, leakDrift, spread, spreadDrift, jump, drifted,
    PheroHash.neg, Nat.reduceAdd, Nat.reduceMod, row8, row_viol _ _ _ _ (by decide : 0 < 8), row_viol _ _ _ _ (by decide : 1 < 8), row_viol _ _ _ _ (by decide : 2 < 8), row_viol _ _ _ _ (by decide : 3 < 8), row_viol _ _ _ _ (by decide : 4 < 8), row_viol _ _ _ _ (by decide : 5 < 8), row_viol _ _ _ _ (by decide : 6 < 8), row_viol _ _ _ _ (by decide : 7 < 8)]
    at ea e0 e1 e2 e3 en f0 f1 f2 f3 em hc h0 h1 h2 h3 hc' h0' h1' h2' h3' hn
  simp [move] at ea e0 e1 e2 e3 en f0 f1 f2 f3 em hc h0 h1 h2 h3 hc' h0' h1' h2' h3' hn
  simp only [tickW, tick, List.range, List.range.loop, List.foldl]
  generalize row a 0 = a0 at *; generalize row a 1 = a1 at *; generalize row a 2 = a2 at *; generalize row a 3 = a3 at *; generalize row a 4 = a4 at *; generalize row a 5 = a5 at *; generalize row a 6 = a6 at *; generalize row a 7 = a7 at *
  generalize row m0 0 = p0 at *; generalize row m0 1 = p1 at *; generalize row m0 2 = p2 at *; generalize row m0 3 = p3 at *; generalize row m0 4 = p4 at *; generalize row m0 5 = p5 at *; generalize row m0 6 = p6 at *; generalize row m0 7 = p7 at *
  generalize row m1 0 = q0 at *; generalize row m1 1 = q1 at *; generalize row m1 2 = q2 at *; generalize row m1 3 = q3 at *; generalize row m1 4 = q4 at *; generalize row m1 5 = q5 at *; generalize row m1 6 = q6 at *; generalize row m1 7 = q7 at *
  generalize row m2 0 = r0 at *; generalize row m2 1 = r1 at *; generalize row m2 2 = r2 at *; generalize row m2 3 = r3 at *; generalize row m2 4 = r4 at *; generalize row m2 5 = r5 at *; generalize row m2 6 = r6 at *; generalize row m2 7 = r7 at *
  generalize row m3 0 = s0 at *; generalize row m3 1 = s1 at *; generalize row m3 2 = s2 at *; generalize row m3 3 = s3 at *; generalize row m3 4 = s4 at *; generalize row m3 5 = s5 at *; generalize row m3 6 = s6 at *; generalize row m3 7 = s7 at *
  generalize row a' 0 = b0 at *; generalize row a' 1 = b1 at *; generalize row a' 2 = b2 at *; generalize row a' 3 = b3 at *; generalize row a' 4 = b4 at *; generalize row a' 5 = b5 at *; generalize row a' 6 = b6 at *; generalize row a' 7 = b7 at *
  generalize row m0' 0 = c0 at *; generalize row m0' 1 = c1 at *; generalize row m0' 2 = c2 at *; generalize row m0' 3 = c3 at *; generalize row m0' 4 = c4 at *; generalize row m0' 5 = c5 at *; generalize row m0' 6 = c6 at *; generalize row m0' 7 = c7 at *
  generalize row m1' 0 = d0 at *; generalize row m1' 1 = d1 at *; generalize row m1' 2 = d2 at *; generalize row m1' 3 = d3 at *; generalize row m1' 4 = d4 at *; generalize row m1' 5 = d5 at *; generalize row m1' 6 = d6 at *; generalize row m1' 7 = d7 at *
  generalize row m2' 0 = e0 at *; generalize row m2' 1 = e1 at *; generalize row m2' 2 = e2 at *; generalize row m2' 3 = e3 at *; generalize row m2' 4 = e4 at *; generalize row m2' 5 = e5 at *; generalize row m2' 6 = e6 at *; generalize row m2' 7 = e7 at *
  generalize row m3' 0 = f0 at *; generalize row m3' 1 = f1 at *; generalize row m3' 2 = f2 at *; generalize row m3' 3 = f3 at *; generalize row m3' 4 = f4 at *; generalize row m3' 5 = f5 at *; generalize row m3' 6 = f6 at *; generalize row m3' 7 = f7 at *
  generalize row n 0 = n0 at *; generalize row n 1 = n1 at *; generalize row n 2 = n2 at *; generalize row n 3 = n3 at *; generalize row n 4 = n4 at *; generalize row n 5 = n5 at *; generalize row n 6 = n6 at *; generalize row n 7 = n7 at *
  bv_decide (config := { timeout := 14400 })

end PheroHash.Bound
