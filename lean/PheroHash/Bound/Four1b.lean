import PheroHash.Bound.Counter40

/-! The 4-round statement given to `bv_decide`, start round 1 modulo 4.
A file of its own: the proof it stores is about 6 GB, and building it
takes about half an hour and 43 GB of memory. Build these one at a time.
See `PheroHash/Bound/Four.lean`.

The file is `Four1b`, not `Four1`: Lean loads a stored proof at an address
it derives from the module's name, and the 7 GB that `Four1` stored
overlapped a file of Lean's own library, so it could not be loaded. -/

namespace PheroHash.Bound

open PheroHash PheroHash.Trail PheroHash.HuntCost

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 80000000 in
theorem counter4_1 (a b c b' c' b'' c'' : State) (wa w0 w1 w2 w3 wn v0 v1 v2 v3 vn u0 u1 u2 u3 un : Word)
    (ea : wa = activeCells a) (ew0 : w0 = gates0 ⟨a, b, c⟩) (ew1 : w1 = gates1 ⟨a, b, c⟩) (ew2 : w2 = gates2 ⟨a, b, c⟩) (ew3 : w3 = gates3 ⟨a, b, c⟩ &&& ~~~ tied ⟨a, b, c⟩) (ewn : wn = activeCells (lin 1 c)) (ev0 : v0 = gates0 ⟨lin 1 c, b', c'⟩) (ev1 : v1 = gates1 ⟨lin 1 c, b', c'⟩) (ev2 : v2 = gates2 ⟨lin 1 c, b', c'⟩) (ev3 : v3 = gates3 ⟨lin 1 c, b', c'⟩ &&& ~~~ tied ⟨lin 1 c, b', c'⟩) (evn : vn = activeCells (lin 2 c')) (eu0 : u0 = gates0 ⟨lin 2 c', b'', c''⟩) (eu1 : u1 = gates1 ⟨lin 2 c', b'', c''⟩) (eu2 : u2 = gates2 ⟨lin 2 c', b'', c''⟩) (eu3 : u3 = gates3 ⟨lin 2 c', b'', c''⟩ &&& ~~~ tied ⟨lin 2 c', b'', c''⟩) (eun : un = activeCells (lin 3 c'')) (hv0 : Valid ⟨a, b, c⟩) (hv1 : Valid ⟨lin 1 c, b', c'⟩) (hv2 : Valid ⟨lin 2 c', b'', c''⟩) (hn : activeCells a ≠ 0) :
    (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 (tickW40 0 wa) wa) w0) w1) w2) w3) wn) wn) v0) v1) v2) v3) vn) vn) u0) u1) u2) u3) un) un).getLsbD 39 = true := by
  obtain ⟨hc0, k00, k20, k30, k60, g00, g10, g20, g30, ties0⟩ := hv0
  obtain ⟨hc1, k01, k21, k31, k61, g01, g11, g21, g31, ties1⟩ := hv1
  obtain ⟨hc2, k02, k22, k32, k62, g02, g12, g22, g32, ties2⟩ := hv2
  simp only [lin, spreadStep, leakStep, List.range, List.range.loop, List.foldl, row_setRow,
    activeCells, gates0, gates1, gates2, gates3, tied, out, moved, leak, leakDrift,
    spread, spreadDrift, jump, List.getD_cons_zero, List.getD_cons_succ, drifted,
    Nat.reduceAdd, Nat.reduceMod, row8]
    at ea ew0 ew1 ew2 ew3 ewn ev0 ev1 ev2 ev3 evn eu0 eu1 eu2 eu3 eun hc0 k00 k20 k30 k60 g00 g10 g20 g30 ties0 hc1 k01 k21 k31 k61 g01 g11 g21 g31 ties1 hc2 k02 k22 k32 k62 g02 g12 g22 g32 ties2 hn
  simp [move]
    at ea ew0 ew1 ew2 ew3 ewn ev0 ev1 ev2 ev3 evn eu0 eu1 eu2 eu3 eun hc0 k00 k20 k30 k60 g00 g10 g20 g30 ties0 hc1 k01 k21 k31 k61 g01 g11 g21 g31 ties1 hc2 k02 k22 k32 k62 g02 g12 g22 g32 ties2 hn
  simp only [tickW40, tick40, List.range, List.range.loop, List.foldl]
  generalize row a 0 = a0 at *; generalize row a 1 = a1 at *; generalize row a 2 = a2 at *; generalize row a 3 = a3 at *; generalize row a 4 = a4 at *; generalize row a 5 = a5 at *; generalize row a 6 = a6 at *; generalize row a 7 = a7 at *
  generalize row b 0 = b0 at *; generalize row b 1 = b1 at *; generalize row b 2 = b2 at *; generalize row b 3 = b3 at *; generalize row b 4 = b4 at *; generalize row b 5 = b5 at *; generalize row b 6 = b6 at *; generalize row b 7 = b7 at *
  generalize row c 0 = c0 at *; generalize row c 1 = c1 at *; generalize row c 2 = c2 at *; generalize row c 3 = c3 at *; generalize row c 4 = c4 at *; generalize row c 5 = c5 at *; generalize row c 6 = c6 at *; generalize row c 7 = c7 at *
  generalize row b' 0 = p0 at *; generalize row b' 1 = p1 at *; generalize row b' 2 = p2 at *; generalize row b' 3 = p3 at *; generalize row b' 4 = p4 at *; generalize row b' 5 = p5 at *; generalize row b' 6 = p6 at *; generalize row b' 7 = p7 at *
  generalize row c' 0 = q0 at *; generalize row c' 1 = q1 at *; generalize row c' 2 = q2 at *; generalize row c' 3 = q3 at *; generalize row c' 4 = q4 at *; generalize row c' 5 = q5 at *; generalize row c' 6 = q6 at *; generalize row c' 7 = q7 at *
  generalize row b'' 0 = r0 at *; generalize row b'' 1 = r1 at *; generalize row b'' 2 = r2 at *; generalize row b'' 3 = r3 at *; generalize row b'' 4 = r4 at *; generalize row b'' 5 = r5 at *; generalize row b'' 6 = r6 at *; generalize row b'' 7 = r7 at *
  generalize row c'' 0 = s0 at *; generalize row c'' 1 = s1 at *; generalize row c'' 2 = s2 at *; generalize row c'' 3 = s3 at *; generalize row c'' 4 = s4 at *; generalize row c'' 5 = s5 at *; generalize row c'' 6 = s6 at *; generalize row c'' 7 = s7 at *
  bv_decide (config := { timeout := 10800 })

end PheroHash.Bound
