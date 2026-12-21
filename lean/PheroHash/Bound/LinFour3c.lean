import PheroHash.LinTrail
import PheroHash.Bound.Counter

/-! The 4-round linear statement given to `bv_decide`, start round 3
modulo 4. A file of its own: the proof it stores is several GB. Build
these one at a time. See `PheroHash/Bound/LinFour.lean`.

The file is `LinFour3c`, not `LinFour3`: Lean loads a stored proof at an
address it derives from the module's name, and at the address for
`LinFour3` a proof this large would overlap a file of Lean's own library. -/

namespace PheroHash.Bound

open PheroHash PheroHash.Trail PheroHash.LinTrail

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 80000000 in
theorem lcounter4_3 (a m0 m1 m2 m3 a' m0' m1' m2' m3' a'' m0'' m1'' m2'' m3'' n : State)
    (wa0 u00 u01 u02 u03 wa1 u10 u11 u12 u13 wa2 u20 u21 u22 u23 wk : Word)
    (Ewa0 : wa0 = activeCells a)
    (Eu00 : u00 = row m1 7)
    (Eu01 : u01 = row m2 1)
    (Eu02 : u02 = row m3 5)
    (Eu03 : u03 = row (linT 3 a') 4 &&& ~~~ LinTrail.tied ⟨a, m0, m1, m2, m3, linT 3 a'⟩)
    (Ewa1 : wa1 = activeCells a')
    (Eu10 : u10 = row m1' 7)
    (Eu11 : u11 = row m2' 1)
    (Eu12 : u12 = row m3' 5)
    (Eu13 : u13 = row (linT 0 a'') 4 &&& ~~~ LinTrail.tied ⟨a', m0', m1', m2', m3', linT 0 a''⟩)
    (Ewa2 : wa2 = activeCells a'')
    (Eu20 : u20 = row m1'' 7)
    (Eu21 : u21 = row m2'' 1)
    (Eu22 : u22 = row m3'' 5)
    (Eu23 : u23 = row (linT 1 n) 4 &&& ~~~ LinTrail.tied ⟨a'', m0'', m1'', m2'', m3'', linT 1 n⟩)
    (Ewk : wk = activeCells n)
    (hv0 : LBasic ⟨a, m0, m1, m2, m3, linT 3 a'⟩)
    (hv1 : LBasic ⟨a', m0', m1', m2', m3', linT 0 a''⟩)
    (hv2 : LBasic ⟨a'', m0'', m1'', m2'', m3'', linT 1 n⟩)
    (hn : activeCells a ≠ 0) :
    (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW (tickW 0 wa0) u00) u01) u02) u03) wa1) u10) u11) u12) u13) wa2) u20) u21) u22) u23) wk).getLsbD 18 = true := by
  obtain ⟨hc0, h00, h10, h20, h30⟩ := hv0
  obtain ⟨hc1, h01, h11, h21, h31⟩ := hv1
  obtain ⟨hc2, h02, h12, h22, h32⟩ := hv2
  simp only [HuntOK, huntAt, hunts, List.getD_cons_zero, List.getD_cons_succ, LinTrail.tied,
    linT, leakT, spreadT, List.range, List.range.loop, List.reverse, List.reverseAux, List.foldl,
    row_setRow, activeCells, movedT, leak, leakDrift, spread, spreadDrift, jump, drifted,
    PheroHash.neg, Nat.reduceAdd, Nat.reduceMod, row8, row_viol _ _ _ _ (by decide : 0 < 8), row_viol _ _ _ _ (by decide : 1 < 8), row_viol _ _ _ _ (by decide : 2 < 8), row_viol _ _ _ _ (by decide : 3 < 8), row_viol _ _ _ _ (by decide : 4 < 8), row_viol _ _ _ _ (by decide : 5 < 8), row_viol _ _ _ _ (by decide : 6 < 8), row_viol _ _ _ _ (by decide : 7 < 8)]
    at Ewa0 Eu00 Eu01 Eu02 Eu03 hc0 h00 h10 h20 h30 Ewa1 Eu10 Eu11 Eu12 Eu13 hc1 h01 h11 h21 h31 Ewa2 Eu20 Eu21 Eu22 Eu23 hc2 h02 h12 h22 h32 Ewk hn
  simp [move] at Ewa0 Eu00 Eu01 Eu02 Eu03 hc0 h00 h10 h20 h30 Ewa1 Eu10 Eu11 Eu12 Eu13 hc1 h01 h11 h21 h31 Ewa2 Eu20 Eu21 Eu22 Eu23 hc2 h02 h12 h22 h32 Ewk hn
  simp only [tickW, tick, List.range, List.range.loop, List.foldl]
  generalize row a 0 = x0_0 at *; generalize row a 1 = x0_1 at *; generalize row a 2 = x0_2 at *; generalize row a 3 = x0_3 at *; generalize row a 4 = x0_4 at *; generalize row a 5 = x0_5 at *; generalize row a 6 = x0_6 at *; generalize row a 7 = x0_7 at *
  generalize row m0 0 = x1_0 at *; generalize row m0 1 = x1_1 at *; generalize row m0 2 = x1_2 at *; generalize row m0 3 = x1_3 at *; generalize row m0 4 = x1_4 at *; generalize row m0 5 = x1_5 at *; generalize row m0 6 = x1_6 at *; generalize row m0 7 = x1_7 at *
  generalize row m1 0 = x2_0 at *; generalize row m1 1 = x2_1 at *; generalize row m1 2 = x2_2 at *; generalize row m1 3 = x2_3 at *; generalize row m1 4 = x2_4 at *; generalize row m1 5 = x2_5 at *; generalize row m1 6 = x2_6 at *; generalize row m1 7 = x2_7 at *
  generalize row m2 0 = x3_0 at *; generalize row m2 1 = x3_1 at *; generalize row m2 2 = x3_2 at *; generalize row m2 3 = x3_3 at *; generalize row m2 4 = x3_4 at *; generalize row m2 5 = x3_5 at *; generalize row m2 6 = x3_6 at *; generalize row m2 7 = x3_7 at *
  generalize row m3 0 = x4_0 at *; generalize row m3 1 = x4_1 at *; generalize row m3 2 = x4_2 at *; generalize row m3 3 = x4_3 at *; generalize row m3 4 = x4_4 at *; generalize row m3 5 = x4_5 at *; generalize row m3 6 = x4_6 at *; generalize row m3 7 = x4_7 at *
  generalize row a' 0 = x5_0 at *; generalize row a' 1 = x5_1 at *; generalize row a' 2 = x5_2 at *; generalize row a' 3 = x5_3 at *; generalize row a' 4 = x5_4 at *; generalize row a' 5 = x5_5 at *; generalize row a' 6 = x5_6 at *; generalize row a' 7 = x5_7 at *
  generalize row m0' 0 = x6_0 at *; generalize row m0' 1 = x6_1 at *; generalize row m0' 2 = x6_2 at *; generalize row m0' 3 = x6_3 at *; generalize row m0' 4 = x6_4 at *; generalize row m0' 5 = x6_5 at *; generalize row m0' 6 = x6_6 at *; generalize row m0' 7 = x6_7 at *
  generalize row m1' 0 = x7_0 at *; generalize row m1' 1 = x7_1 at *; generalize row m1' 2 = x7_2 at *; generalize row m1' 3 = x7_3 at *; generalize row m1' 4 = x7_4 at *; generalize row m1' 5 = x7_5 at *; generalize row m1' 6 = x7_6 at *; generalize row m1' 7 = x7_7 at *
  generalize row m2' 0 = x8_0 at *; generalize row m2' 1 = x8_1 at *; generalize row m2' 2 = x8_2 at *; generalize row m2' 3 = x8_3 at *; generalize row m2' 4 = x8_4 at *; generalize row m2' 5 = x8_5 at *; generalize row m2' 6 = x8_6 at *; generalize row m2' 7 = x8_7 at *
  generalize row m3' 0 = x9_0 at *; generalize row m3' 1 = x9_1 at *; generalize row m3' 2 = x9_2 at *; generalize row m3' 3 = x9_3 at *; generalize row m3' 4 = x9_4 at *; generalize row m3' 5 = x9_5 at *; generalize row m3' 6 = x9_6 at *; generalize row m3' 7 = x9_7 at *
  generalize row a'' 0 = x10_0 at *; generalize row a'' 1 = x10_1 at *; generalize row a'' 2 = x10_2 at *; generalize row a'' 3 = x10_3 at *; generalize row a'' 4 = x10_4 at *; generalize row a'' 5 = x10_5 at *; generalize row a'' 6 = x10_6 at *; generalize row a'' 7 = x10_7 at *
  generalize row m0'' 0 = x11_0 at *; generalize row m0'' 1 = x11_1 at *; generalize row m0'' 2 = x11_2 at *; generalize row m0'' 3 = x11_3 at *; generalize row m0'' 4 = x11_4 at *; generalize row m0'' 5 = x11_5 at *; generalize row m0'' 6 = x11_6 at *; generalize row m0'' 7 = x11_7 at *
  generalize row m1'' 0 = x12_0 at *; generalize row m1'' 1 = x12_1 at *; generalize row m1'' 2 = x12_2 at *; generalize row m1'' 3 = x12_3 at *; generalize row m1'' 4 = x12_4 at *; generalize row m1'' 5 = x12_5 at *; generalize row m1'' 6 = x12_6 at *; generalize row m1'' 7 = x12_7 at *
  generalize row m2'' 0 = x13_0 at *; generalize row m2'' 1 = x13_1 at *; generalize row m2'' 2 = x13_2 at *; generalize row m2'' 3 = x13_3 at *; generalize row m2'' 4 = x13_4 at *; generalize row m2'' 5 = x13_5 at *; generalize row m2'' 6 = x13_6 at *; generalize row m2'' 7 = x13_7 at *
  generalize row m3'' 0 = x14_0 at *; generalize row m3'' 1 = x14_1 at *; generalize row m3'' 2 = x14_2 at *; generalize row m3'' 3 = x14_3 at *; generalize row m3'' 4 = x14_4 at *; generalize row m3'' 5 = x14_5 at *; generalize row m3'' 6 = x14_6 at *; generalize row m3'' 7 = x14_7 at *
  generalize row n 0 = x15_0 at *; generalize row n 1 = x15_1 at *; generalize row n 2 = x15_2 at *; generalize row n 3 = x15_3 at *; generalize row n 4 = x15_4 at *; generalize row n 5 = x15_5 at *; generalize row n 6 = x15_6 at *; generalize row n 7 = x15_7 at *
  bv_decide (config := { timeout := 14400 })

end PheroHash.Bound
