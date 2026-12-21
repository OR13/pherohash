import PheroHash.LinTrail
import PheroHash.Bound.Counter

/-! The 2-round linear statements given to `bv_decide`, one for each start
round modulo 4. See `PheroHash/LinBound.lean`. -/

namespace PheroHash.Bound

open PheroHash PheroHash.Trail PheroHash.LinTrail

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem lcounter_0 (a m0 m1 m2 m3 n : State) (wa u0 u1 u2 u3 wn : Word)
    (ea : wa = activeCells a) (e0 : u0 = row m1 7) (e1 : u1 = row m2 1) (e2 : u2 = row m3 5)
    (e3 : u3 = row (linT 0 n) 4 &&& ~~~ LinTrail.tied ⟨a, m0, m1, m2, m3, linT 0 n⟩)
    (en : wn = activeCells n)
    (hv : LBasic ⟨a, m0, m1, m2, m3, linT 0 n⟩) (hn : activeCells a ≠ 0) :
    (tickW (tickW (tickW (tickW (tickW (tickW 0 wa) u0) u1) u2) u3) wn).getLsbD 5 = true := by
  obtain ⟨hc, h0, h1, h2, h3⟩ := hv
  simp only [HuntOK, huntAt, hunts, List.getD_cons_zero, List.getD_cons_succ, LinTrail.tied,
    linT, leakT, spreadT, List.range, List.range.loop, List.reverse, List.reverseAux, List.foldl,
    row_setRow, activeCells, movedT, leak, leakDrift, spread, spreadDrift, jump, drifted,
    PheroHash.neg, Nat.reduceAdd, Nat.reduceMod, row8, row_viol _ _ _ _ (by decide : 0 < 8), row_viol _ _ _ _ (by decide : 1 < 8), row_viol _ _ _ _ (by decide : 2 < 8), row_viol _ _ _ _ (by decide : 3 < 8), row_viol _ _ _ _ (by decide : 4 < 8), row_viol _ _ _ _ (by decide : 5 < 8), row_viol _ _ _ _ (by decide : 6 < 8), row_viol _ _ _ _ (by decide : 7 < 8)]
    at ea e0 e1 e2 e3 en hc h0 h1 h2 h3 hn
  simp [move] at ea e0 e1 e2 e3 en hc h0 h1 h2 h3 hn
  simp only [tickW, tick, List.range, List.range.loop, List.foldl]
  generalize row a 0 = a0 at *; generalize row a 1 = a1 at *; generalize row a 2 = a2 at *; generalize row a 3 = a3 at *; generalize row a 4 = a4 at *; generalize row a 5 = a5 at *; generalize row a 6 = a6 at *; generalize row a 7 = a7 at *
  generalize row m0 0 = p0 at *; generalize row m0 1 = p1 at *; generalize row m0 2 = p2 at *; generalize row m0 3 = p3 at *; generalize row m0 4 = p4 at *; generalize row m0 5 = p5 at *; generalize row m0 6 = p6 at *; generalize row m0 7 = p7 at *
  generalize row m1 0 = q0 at *; generalize row m1 1 = q1 at *; generalize row m1 2 = q2 at *; generalize row m1 3 = q3 at *; generalize row m1 4 = q4 at *; generalize row m1 5 = q5 at *; generalize row m1 6 = q6 at *; generalize row m1 7 = q7 at *
  generalize row m2 0 = r0 at *; generalize row m2 1 = r1 at *; generalize row m2 2 = r2 at *; generalize row m2 3 = r3 at *; generalize row m2 4 = r4 at *; generalize row m2 5 = r5 at *; generalize row m2 6 = r6 at *; generalize row m2 7 = r7 at *
  generalize row m3 0 = s0 at *; generalize row m3 1 = s1 at *; generalize row m3 2 = s2 at *; generalize row m3 3 = s3 at *; generalize row m3 4 = s4 at *; generalize row m3 5 = s5 at *; generalize row m3 6 = s6 at *; generalize row m3 7 = s7 at *
  generalize row n 0 = n0 at *; generalize row n 1 = n1 at *; generalize row n 2 = n2 at *; generalize row n 3 = n3 at *; generalize row n 4 = n4 at *; generalize row n 5 = n5 at *; generalize row n 6 = n6 at *; generalize row n 7 = n7 at *
  bv_decide (config := { timeout := 3600 })

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem lcounter_1 (a m0 m1 m2 m3 n : State) (wa u0 u1 u2 u3 wn : Word)
    (ea : wa = activeCells a) (e0 : u0 = row m1 7) (e1 : u1 = row m2 1) (e2 : u2 = row m3 5)
    (e3 : u3 = row (linT 1 n) 4 &&& ~~~ LinTrail.tied ⟨a, m0, m1, m2, m3, linT 1 n⟩)
    (en : wn = activeCells n)
    (hv : LBasic ⟨a, m0, m1, m2, m3, linT 1 n⟩) (hn : activeCells a ≠ 0) :
    (tickW (tickW (tickW (tickW (tickW (tickW 0 wa) u0) u1) u2) u3) wn).getLsbD 5 = true := by
  obtain ⟨hc, h0, h1, h2, h3⟩ := hv
  simp only [HuntOK, huntAt, hunts, List.getD_cons_zero, List.getD_cons_succ, LinTrail.tied,
    linT, leakT, spreadT, List.range, List.range.loop, List.reverse, List.reverseAux, List.foldl,
    row_setRow, activeCells, movedT, leak, leakDrift, spread, spreadDrift, jump, drifted,
    PheroHash.neg, Nat.reduceAdd, Nat.reduceMod, row8, row_viol _ _ _ _ (by decide : 0 < 8), row_viol _ _ _ _ (by decide : 1 < 8), row_viol _ _ _ _ (by decide : 2 < 8), row_viol _ _ _ _ (by decide : 3 < 8), row_viol _ _ _ _ (by decide : 4 < 8), row_viol _ _ _ _ (by decide : 5 < 8), row_viol _ _ _ _ (by decide : 6 < 8), row_viol _ _ _ _ (by decide : 7 < 8)]
    at ea e0 e1 e2 e3 en hc h0 h1 h2 h3 hn
  simp [move] at ea e0 e1 e2 e3 en hc h0 h1 h2 h3 hn
  simp only [tickW, tick, List.range, List.range.loop, List.foldl]
  generalize row a 0 = a0 at *; generalize row a 1 = a1 at *; generalize row a 2 = a2 at *; generalize row a 3 = a3 at *; generalize row a 4 = a4 at *; generalize row a 5 = a5 at *; generalize row a 6 = a6 at *; generalize row a 7 = a7 at *
  generalize row m0 0 = p0 at *; generalize row m0 1 = p1 at *; generalize row m0 2 = p2 at *; generalize row m0 3 = p3 at *; generalize row m0 4 = p4 at *; generalize row m0 5 = p5 at *; generalize row m0 6 = p6 at *; generalize row m0 7 = p7 at *
  generalize row m1 0 = q0 at *; generalize row m1 1 = q1 at *; generalize row m1 2 = q2 at *; generalize row m1 3 = q3 at *; generalize row m1 4 = q4 at *; generalize row m1 5 = q5 at *; generalize row m1 6 = q6 at *; generalize row m1 7 = q7 at *
  generalize row m2 0 = r0 at *; generalize row m2 1 = r1 at *; generalize row m2 2 = r2 at *; generalize row m2 3 = r3 at *; generalize row m2 4 = r4 at *; generalize row m2 5 = r5 at *; generalize row m2 6 = r6 at *; generalize row m2 7 = r7 at *
  generalize row m3 0 = s0 at *; generalize row m3 1 = s1 at *; generalize row m3 2 = s2 at *; generalize row m3 3 = s3 at *; generalize row m3 4 = s4 at *; generalize row m3 5 = s5 at *; generalize row m3 6 = s6 at *; generalize row m3 7 = s7 at *
  generalize row n 0 = n0 at *; generalize row n 1 = n1 at *; generalize row n 2 = n2 at *; generalize row n 3 = n3 at *; generalize row n 4 = n4 at *; generalize row n 5 = n5 at *; generalize row n 6 = n6 at *; generalize row n 7 = n7 at *
  bv_decide (config := { timeout := 3600 })

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem lcounter_2 (a m0 m1 m2 m3 n : State) (wa u0 u1 u2 u3 wn : Word)
    (ea : wa = activeCells a) (e0 : u0 = row m1 7) (e1 : u1 = row m2 1) (e2 : u2 = row m3 5)
    (e3 : u3 = row (linT 2 n) 4 &&& ~~~ LinTrail.tied ⟨a, m0, m1, m2, m3, linT 2 n⟩)
    (en : wn = activeCells n)
    (hv : LBasic ⟨a, m0, m1, m2, m3, linT 2 n⟩) (hn : activeCells a ≠ 0) :
    (tickW (tickW (tickW (tickW (tickW (tickW 0 wa) u0) u1) u2) u3) wn).getLsbD 5 = true := by
  obtain ⟨hc, h0, h1, h2, h3⟩ := hv
  simp only [HuntOK, huntAt, hunts, List.getD_cons_zero, List.getD_cons_succ, LinTrail.tied,
    linT, leakT, spreadT, List.range, List.range.loop, List.reverse, List.reverseAux, List.foldl,
    row_setRow, activeCells, movedT, leak, leakDrift, spread, spreadDrift, jump, drifted,
    PheroHash.neg, Nat.reduceAdd, Nat.reduceMod, row8, row_viol _ _ _ _ (by decide : 0 < 8), row_viol _ _ _ _ (by decide : 1 < 8), row_viol _ _ _ _ (by decide : 2 < 8), row_viol _ _ _ _ (by decide : 3 < 8), row_viol _ _ _ _ (by decide : 4 < 8), row_viol _ _ _ _ (by decide : 5 < 8), row_viol _ _ _ _ (by decide : 6 < 8), row_viol _ _ _ _ (by decide : 7 < 8)]
    at ea e0 e1 e2 e3 en hc h0 h1 h2 h3 hn
  simp [move] at ea e0 e1 e2 e3 en hc h0 h1 h2 h3 hn
  simp only [tickW, tick, List.range, List.range.loop, List.foldl]
  generalize row a 0 = a0 at *; generalize row a 1 = a1 at *; generalize row a 2 = a2 at *; generalize row a 3 = a3 at *; generalize row a 4 = a4 at *; generalize row a 5 = a5 at *; generalize row a 6 = a6 at *; generalize row a 7 = a7 at *
  generalize row m0 0 = p0 at *; generalize row m0 1 = p1 at *; generalize row m0 2 = p2 at *; generalize row m0 3 = p3 at *; generalize row m0 4 = p4 at *; generalize row m0 5 = p5 at *; generalize row m0 6 = p6 at *; generalize row m0 7 = p7 at *
  generalize row m1 0 = q0 at *; generalize row m1 1 = q1 at *; generalize row m1 2 = q2 at *; generalize row m1 3 = q3 at *; generalize row m1 4 = q4 at *; generalize row m1 5 = q5 at *; generalize row m1 6 = q6 at *; generalize row m1 7 = q7 at *
  generalize row m2 0 = r0 at *; generalize row m2 1 = r1 at *; generalize row m2 2 = r2 at *; generalize row m2 3 = r3 at *; generalize row m2 4 = r4 at *; generalize row m2 5 = r5 at *; generalize row m2 6 = r6 at *; generalize row m2 7 = r7 at *
  generalize row m3 0 = s0 at *; generalize row m3 1 = s1 at *; generalize row m3 2 = s2 at *; generalize row m3 3 = s3 at *; generalize row m3 4 = s4 at *; generalize row m3 5 = s5 at *; generalize row m3 6 = s6 at *; generalize row m3 7 = s7 at *
  generalize row n 0 = n0 at *; generalize row n 1 = n1 at *; generalize row n 2 = n2 at *; generalize row n 3 = n3 at *; generalize row n 4 = n4 at *; generalize row n 5 = n5 at *; generalize row n 6 = n6 at *; generalize row n 7 = n7 at *
  bv_decide (config := { timeout := 3600 })

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem lcounter_3 (a m0 m1 m2 m3 n : State) (wa u0 u1 u2 u3 wn : Word)
    (ea : wa = activeCells a) (e0 : u0 = row m1 7) (e1 : u1 = row m2 1) (e2 : u2 = row m3 5)
    (e3 : u3 = row (linT 3 n) 4 &&& ~~~ LinTrail.tied ⟨a, m0, m1, m2, m3, linT 3 n⟩)
    (en : wn = activeCells n)
    (hv : LBasic ⟨a, m0, m1, m2, m3, linT 3 n⟩) (hn : activeCells a ≠ 0) :
    (tickW (tickW (tickW (tickW (tickW (tickW 0 wa) u0) u1) u2) u3) wn).getLsbD 5 = true := by
  obtain ⟨hc, h0, h1, h2, h3⟩ := hv
  simp only [HuntOK, huntAt, hunts, List.getD_cons_zero, List.getD_cons_succ, LinTrail.tied,
    linT, leakT, spreadT, List.range, List.range.loop, List.reverse, List.reverseAux, List.foldl,
    row_setRow, activeCells, movedT, leak, leakDrift, spread, spreadDrift, jump, drifted,
    PheroHash.neg, Nat.reduceAdd, Nat.reduceMod, row8, row_viol _ _ _ _ (by decide : 0 < 8), row_viol _ _ _ _ (by decide : 1 < 8), row_viol _ _ _ _ (by decide : 2 < 8), row_viol _ _ _ _ (by decide : 3 < 8), row_viol _ _ _ _ (by decide : 4 < 8), row_viol _ _ _ _ (by decide : 5 < 8), row_viol _ _ _ _ (by decide : 6 < 8), row_viol _ _ _ _ (by decide : 7 < 8)]
    at ea e0 e1 e2 e3 en hc h0 h1 h2 h3 hn
  simp [move] at ea e0 e1 e2 e3 en hc h0 h1 h2 h3 hn
  simp only [tickW, tick, List.range, List.range.loop, List.foldl]
  generalize row a 0 = a0 at *; generalize row a 1 = a1 at *; generalize row a 2 = a2 at *; generalize row a 3 = a3 at *; generalize row a 4 = a4 at *; generalize row a 5 = a5 at *; generalize row a 6 = a6 at *; generalize row a 7 = a7 at *
  generalize row m0 0 = p0 at *; generalize row m0 1 = p1 at *; generalize row m0 2 = p2 at *; generalize row m0 3 = p3 at *; generalize row m0 4 = p4 at *; generalize row m0 5 = p5 at *; generalize row m0 6 = p6 at *; generalize row m0 7 = p7 at *
  generalize row m1 0 = q0 at *; generalize row m1 1 = q1 at *; generalize row m1 2 = q2 at *; generalize row m1 3 = q3 at *; generalize row m1 4 = q4 at *; generalize row m1 5 = q5 at *; generalize row m1 6 = q6 at *; generalize row m1 7 = q7 at *
  generalize row m2 0 = r0 at *; generalize row m2 1 = r1 at *; generalize row m2 2 = r2 at *; generalize row m2 3 = r3 at *; generalize row m2 4 = r4 at *; generalize row m2 5 = r5 at *; generalize row m2 6 = r6 at *; generalize row m2 7 = r7 at *
  generalize row m3 0 = s0 at *; generalize row m3 1 = s1 at *; generalize row m3 2 = s2 at *; generalize row m3 3 = s3 at *; generalize row m3 4 = s4 at *; generalize row m3 5 = s5 at *; generalize row m3 6 = s6 at *; generalize row m3 7 = s7 at *
  generalize row n 0 = n0 at *; generalize row n 1 = n1 at *; generalize row n 2 = n2 at *; generalize row n 3 = n3 at *; generalize row n 4 = n4 at *; generalize row n 5 = n5 at *; generalize row n 6 = n6 at *; generalize row n 7 = n7 at *
  bv_decide (config := { timeout := 3600 })

/-! A mask going into a round the model allows is zero if the mask going
into the next round is. -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem lactive_0 (a m0 m1 m2 m3 n : State)
    (hv : LBasic ⟨a, m0, m1, m2, m3, linT 0 n⟩) (hz : activeCells n = 0) :
    activeCells a = 0 := by
  obtain ⟨hc, h0, h1, h2, h3⟩ := hv
  simp only [HuntOK, huntAt, hunts, List.getD_cons_zero, List.getD_cons_succ,
    linT, leakT, spreadT, List.range, List.range.loop, List.reverse, List.reverseAux, List.foldl,
    row_setRow, activeCells, movedT, leak, leakDrift, spread, spreadDrift, jump, drifted,
    PheroHash.neg, Nat.reduceAdd, Nat.reduceMod, row8, row_viol _ _ _ _ (by decide : 0 < 8), row_viol _ _ _ _ (by decide : 1 < 8), row_viol _ _ _ _ (by decide : 2 < 8), row_viol _ _ _ _ (by decide : 3 < 8), row_viol _ _ _ _ (by decide : 4 < 8), row_viol _ _ _ _ (by decide : 5 < 8), row_viol _ _ _ _ (by decide : 6 < 8), row_viol _ _ _ _ (by decide : 7 < 8)]
    at hc h0 h1 h2 h3 hz ⊢
  simp [move] at hc h0 h1 h2 h3 hz ⊢
  generalize row a 0 = a0 at *; generalize row a 1 = a1 at *; generalize row a 2 = a2 at *; generalize row a 3 = a3 at *; generalize row a 4 = a4 at *; generalize row a 5 = a5 at *; generalize row a 6 = a6 at *; generalize row a 7 = a7 at *
  generalize row m0 0 = p0 at *; generalize row m0 1 = p1 at *; generalize row m0 2 = p2 at *; generalize row m0 3 = p3 at *; generalize row m0 4 = p4 at *; generalize row m0 5 = p5 at *; generalize row m0 6 = p6 at *; generalize row m0 7 = p7 at *
  generalize row m1 0 = q0 at *; generalize row m1 1 = q1 at *; generalize row m1 2 = q2 at *; generalize row m1 3 = q3 at *; generalize row m1 4 = q4 at *; generalize row m1 5 = q5 at *; generalize row m1 6 = q6 at *; generalize row m1 7 = q7 at *
  generalize row m2 0 = r0 at *; generalize row m2 1 = r1 at *; generalize row m2 2 = r2 at *; generalize row m2 3 = r3 at *; generalize row m2 4 = r4 at *; generalize row m2 5 = r5 at *; generalize row m2 6 = r6 at *; generalize row m2 7 = r7 at *
  generalize row m3 0 = s0 at *; generalize row m3 1 = s1 at *; generalize row m3 2 = s2 at *; generalize row m3 3 = s3 at *; generalize row m3 4 = s4 at *; generalize row m3 5 = s5 at *; generalize row m3 6 = s6 at *; generalize row m3 7 = s7 at *
  generalize row n 0 = n0 at *; generalize row n 1 = n1 at *; generalize row n 2 = n2 at *; generalize row n 3 = n3 at *; generalize row n 4 = n4 at *; generalize row n 5 = n5 at *; generalize row n 6 = n6 at *; generalize row n 7 = n7 at *
  bv_decide (config := { timeout := 3600 })

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem lactive_1 (a m0 m1 m2 m3 n : State)
    (hv : LBasic ⟨a, m0, m1, m2, m3, linT 1 n⟩) (hz : activeCells n = 0) :
    activeCells a = 0 := by
  obtain ⟨hc, h0, h1, h2, h3⟩ := hv
  simp only [HuntOK, huntAt, hunts, List.getD_cons_zero, List.getD_cons_succ,
    linT, leakT, spreadT, List.range, List.range.loop, List.reverse, List.reverseAux, List.foldl,
    row_setRow, activeCells, movedT, leak, leakDrift, spread, spreadDrift, jump, drifted,
    PheroHash.neg, Nat.reduceAdd, Nat.reduceMod, row8, row_viol _ _ _ _ (by decide : 0 < 8), row_viol _ _ _ _ (by decide : 1 < 8), row_viol _ _ _ _ (by decide : 2 < 8), row_viol _ _ _ _ (by decide : 3 < 8), row_viol _ _ _ _ (by decide : 4 < 8), row_viol _ _ _ _ (by decide : 5 < 8), row_viol _ _ _ _ (by decide : 6 < 8), row_viol _ _ _ _ (by decide : 7 < 8)]
    at hc h0 h1 h2 h3 hz ⊢
  simp [move] at hc h0 h1 h2 h3 hz ⊢
  generalize row a 0 = a0 at *; generalize row a 1 = a1 at *; generalize row a 2 = a2 at *; generalize row a 3 = a3 at *; generalize row a 4 = a4 at *; generalize row a 5 = a5 at *; generalize row a 6 = a6 at *; generalize row a 7 = a7 at *
  generalize row m0 0 = p0 at *; generalize row m0 1 = p1 at *; generalize row m0 2 = p2 at *; generalize row m0 3 = p3 at *; generalize row m0 4 = p4 at *; generalize row m0 5 = p5 at *; generalize row m0 6 = p6 at *; generalize row m0 7 = p7 at *
  generalize row m1 0 = q0 at *; generalize row m1 1 = q1 at *; generalize row m1 2 = q2 at *; generalize row m1 3 = q3 at *; generalize row m1 4 = q4 at *; generalize row m1 5 = q5 at *; generalize row m1 6 = q6 at *; generalize row m1 7 = q7 at *
  generalize row m2 0 = r0 at *; generalize row m2 1 = r1 at *; generalize row m2 2 = r2 at *; generalize row m2 3 = r3 at *; generalize row m2 4 = r4 at *; generalize row m2 5 = r5 at *; generalize row m2 6 = r6 at *; generalize row m2 7 = r7 at *
  generalize row m3 0 = s0 at *; generalize row m3 1 = s1 at *; generalize row m3 2 = s2 at *; generalize row m3 3 = s3 at *; generalize row m3 4 = s4 at *; generalize row m3 5 = s5 at *; generalize row m3 6 = s6 at *; generalize row m3 7 = s7 at *
  generalize row n 0 = n0 at *; generalize row n 1 = n1 at *; generalize row n 2 = n2 at *; generalize row n 3 = n3 at *; generalize row n 4 = n4 at *; generalize row n 5 = n5 at *; generalize row n 6 = n6 at *; generalize row n 7 = n7 at *
  bv_decide (config := { timeout := 3600 })

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem lactive_2 (a m0 m1 m2 m3 n : State)
    (hv : LBasic ⟨a, m0, m1, m2, m3, linT 2 n⟩) (hz : activeCells n = 0) :
    activeCells a = 0 := by
  obtain ⟨hc, h0, h1, h2, h3⟩ := hv
  simp only [HuntOK, huntAt, hunts, List.getD_cons_zero, List.getD_cons_succ,
    linT, leakT, spreadT, List.range, List.range.loop, List.reverse, List.reverseAux, List.foldl,
    row_setRow, activeCells, movedT, leak, leakDrift, spread, spreadDrift, jump, drifted,
    PheroHash.neg, Nat.reduceAdd, Nat.reduceMod, row8, row_viol _ _ _ _ (by decide : 0 < 8), row_viol _ _ _ _ (by decide : 1 < 8), row_viol _ _ _ _ (by decide : 2 < 8), row_viol _ _ _ _ (by decide : 3 < 8), row_viol _ _ _ _ (by decide : 4 < 8), row_viol _ _ _ _ (by decide : 5 < 8), row_viol _ _ _ _ (by decide : 6 < 8), row_viol _ _ _ _ (by decide : 7 < 8)]
    at hc h0 h1 h2 h3 hz ⊢
  simp [move] at hc h0 h1 h2 h3 hz ⊢
  generalize row a 0 = a0 at *; generalize row a 1 = a1 at *; generalize row a 2 = a2 at *; generalize row a 3 = a3 at *; generalize row a 4 = a4 at *; generalize row a 5 = a5 at *; generalize row a 6 = a6 at *; generalize row a 7 = a7 at *
  generalize row m0 0 = p0 at *; generalize row m0 1 = p1 at *; generalize row m0 2 = p2 at *; generalize row m0 3 = p3 at *; generalize row m0 4 = p4 at *; generalize row m0 5 = p5 at *; generalize row m0 6 = p6 at *; generalize row m0 7 = p7 at *
  generalize row m1 0 = q0 at *; generalize row m1 1 = q1 at *; generalize row m1 2 = q2 at *; generalize row m1 3 = q3 at *; generalize row m1 4 = q4 at *; generalize row m1 5 = q5 at *; generalize row m1 6 = q6 at *; generalize row m1 7 = q7 at *
  generalize row m2 0 = r0 at *; generalize row m2 1 = r1 at *; generalize row m2 2 = r2 at *; generalize row m2 3 = r3 at *; generalize row m2 4 = r4 at *; generalize row m2 5 = r5 at *; generalize row m2 6 = r6 at *; generalize row m2 7 = r7 at *
  generalize row m3 0 = s0 at *; generalize row m3 1 = s1 at *; generalize row m3 2 = s2 at *; generalize row m3 3 = s3 at *; generalize row m3 4 = s4 at *; generalize row m3 5 = s5 at *; generalize row m3 6 = s6 at *; generalize row m3 7 = s7 at *
  generalize row n 0 = n0 at *; generalize row n 1 = n1 at *; generalize row n 2 = n2 at *; generalize row n 3 = n3 at *; generalize row n 4 = n4 at *; generalize row n 5 = n5 at *; generalize row n 6 = n6 at *; generalize row n 7 = n7 at *
  bv_decide (config := { timeout := 3600 })

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem lactive_3 (a m0 m1 m2 m3 n : State)
    (hv : LBasic ⟨a, m0, m1, m2, m3, linT 3 n⟩) (hz : activeCells n = 0) :
    activeCells a = 0 := by
  obtain ⟨hc, h0, h1, h2, h3⟩ := hv
  simp only [HuntOK, huntAt, hunts, List.getD_cons_zero, List.getD_cons_succ,
    linT, leakT, spreadT, List.range, List.range.loop, List.reverse, List.reverseAux, List.foldl,
    row_setRow, activeCells, movedT, leak, leakDrift, spread, spreadDrift, jump, drifted,
    PheroHash.neg, Nat.reduceAdd, Nat.reduceMod, row8, row_viol _ _ _ _ (by decide : 0 < 8), row_viol _ _ _ _ (by decide : 1 < 8), row_viol _ _ _ _ (by decide : 2 < 8), row_viol _ _ _ _ (by decide : 3 < 8), row_viol _ _ _ _ (by decide : 4 < 8), row_viol _ _ _ _ (by decide : 5 < 8), row_viol _ _ _ _ (by decide : 6 < 8), row_viol _ _ _ _ (by decide : 7 < 8)]
    at hc h0 h1 h2 h3 hz ⊢
  simp [move] at hc h0 h1 h2 h3 hz ⊢
  generalize row a 0 = a0 at *; generalize row a 1 = a1 at *; generalize row a 2 = a2 at *; generalize row a 3 = a3 at *; generalize row a 4 = a4 at *; generalize row a 5 = a5 at *; generalize row a 6 = a6 at *; generalize row a 7 = a7 at *
  generalize row m0 0 = p0 at *; generalize row m0 1 = p1 at *; generalize row m0 2 = p2 at *; generalize row m0 3 = p3 at *; generalize row m0 4 = p4 at *; generalize row m0 5 = p5 at *; generalize row m0 6 = p6 at *; generalize row m0 7 = p7 at *
  generalize row m1 0 = q0 at *; generalize row m1 1 = q1 at *; generalize row m1 2 = q2 at *; generalize row m1 3 = q3 at *; generalize row m1 4 = q4 at *; generalize row m1 5 = q5 at *; generalize row m1 6 = q6 at *; generalize row m1 7 = q7 at *
  generalize row m2 0 = r0 at *; generalize row m2 1 = r1 at *; generalize row m2 2 = r2 at *; generalize row m2 3 = r3 at *; generalize row m2 4 = r4 at *; generalize row m2 5 = r5 at *; generalize row m2 6 = r6 at *; generalize row m2 7 = r7 at *
  generalize row m3 0 = s0 at *; generalize row m3 1 = s1 at *; generalize row m3 2 = s2 at *; generalize row m3 3 = s3 at *; generalize row m3 4 = s4 at *; generalize row m3 5 = s5 at *; generalize row m3 6 = s6 at *; generalize row m3 7 = s7 at *
  generalize row n 0 = n0 at *; generalize row n 1 = n1 at *; generalize row n 2 = n2 at *; generalize row n 3 = n3 at *; generalize row n 4 = n4 at *; generalize row n 5 = n5 at *; generalize row n 6 = n6 at *; generalize row n 7 = n7 at *
  bv_decide (config := { timeout := 3600 })

end PheroHash.Bound
