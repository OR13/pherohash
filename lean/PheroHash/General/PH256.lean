import PheroHash.General.PH32

/-!
# PH-256: a concrete instance of the size-independent reference model

The tables below transcribe `designs/ph-256.txt` used by
`bench/build.rs` and `bench/src/ph256.rs`: 8×8 cells, 16 chemicals,
44 rounds, 64-byte rate, 512-bit capacity. The proofs establish
structural injectivity and an exact full-state collision consequence,
not a cryptographic security level. Known-answer comparisons with bench
implementations are tests, not a verified compiler or implementation-equivalence proof.
-/
namespace PheroHash.General.PH256
open PheroHash.General

def rounds : Nat := 44
def rate : Nat := 64
def domain : UInt8 := 0x1F
abbrev State := GState 8 16
abbrev Move := Int × Int
def toCell (m : Move) : Cell 8 :=
  (Fin.ofNat 8 ((-m.1) % 8).toNat, Fin.ofNat 8 ((-m.2) % 8).toNat)

def drifted (m d : Move) (r : Nat) : Move :=
  (m.1 + (r % 4 : Nat) * d.1, m.2 + (r % 4 : Nat) * d.2)

def leakMoves : List (List Move) := [[(4, 1), (3, 2)],
  [(3, -3), (4, 3)],
  [(0, -1), (-3, 1)],
  [(-2, 3), (-2, 1)],
  [(-1, 1), (4, -3)],
  [(-3, 3), (1, -1)],
  [(3, 0), (-3, 0)],
  [(-2, 3), (1, -1)],
  [(4, 1), (4, -2)],
  [(-1, 1), (1, 3)],
  [(0, -2), (3, -3)],
  [(-2, 2), (-1, -1)],
  [(3, 0), (-3, 0)],
  [(0, 0), (-1, -3)],
  [(4, 0), (2, 3)],
  [(-3, 4), (-2, 0)]]

def leakDrift : List Move := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]

def spreadMoves : List (List Move) := [[(4, -3), (-2, 3)],
  [(-3, 2), (4, 4)],
  [(-3, -3), (3, 0)],
  [(3, 0), (-3, 1)],
  [(0, -2), (2, -3)],
  [(-1, -2), (1, 1)],
  [(1, -3), (0, 1)],
  [(0, 3), (-3, -1)],
  [(0, 4), (0, 3)],
  [(2, 3), (3, 3)],
  [(-1, -2), (2, 4)],
  [(-1, 3), (3, 4)],
  [(-2, 3), (-2, 4)],
  [(4, 2), (-2, 0)],
  [(-3, 4), (1, -1)],
  [(3, 0), (0, 4)]]

def spreadDrift : List Move := [(0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

def hunts : List (Hunt 8) := [⟨2, 14, toCell (-3, 4), 9, toCell (0, 4)⟩,
  ⟨15, 8, toCell (-2, 1), 3, toCell (3, -2)⟩,
  ⟨12, 10, toCell (-1, -3), 15, toCell (4, 2)⟩,
  ⟨12, 5, toCell (-3, 1), 14, toCell (-2, 0)⟩,
  ⟨13, 0, toCell (4, 3), 3, toCell (4, 4)⟩,
  ⟨3, 4, toCell (-2, 0), 1, toCell (0, 0)⟩,
  ⟨11, 5, toCell (3, -2), 0, toCell (1, 1)⟩,
  ⟨9, 7, toCell (0, -3), 10, toCell (-3, -3)⟩]

def rcWords : Array (BitVec 64) :=
  (PheroHash.rcStream (rounds * 16) PheroHash.rcSeed).toArray

def encW (w : BitVec 64) : Row 8 := fun p => w.getLsbD (p.1.val + 8 * p.2.val)

def design : Design 8 16 where
  hunts := hunts
  jump := 15
  leak := fun r k => (leakMoves.getD k []).map fun m =>
    toCell (drifted m (leakDrift.getD k (0, 0)) r)
  spread := fun r i => (spreadMoves.getD i []).map fun m =>
    toCell (drifted m (spreadDrift.getD i (0, 0)) r)
  rc := fun r i => encW (rcWords[r * 16 + i]!)

theorem kappa16_injective (u v : Fin 16 → Bool)
    (h : kappa u = kappa v) : u = v := by
  have e : ∀ i : Fin 16, kappa u i = kappa v i := fun i => congrFun h i
  have e0 := e ⟨0, by decide⟩; have e1 := e ⟨1, by decide⟩; have e2 := e ⟨2, by decide⟩; have e3 := e ⟨3, by decide⟩; have e4 := e ⟨4, by decide⟩; have e5 := e ⟨5, by decide⟩; have e6 := e ⟨6, by decide⟩; have e7 := e ⟨7, by decide⟩; have e8 := e ⟨8, by decide⟩; have e9 := e ⟨9, by decide⟩; have e10 := e ⟨10, by decide⟩; have e11 := e ⟨11, by decide⟩; have e12 := e ⟨12, by decide⟩; have e13 := e ⟨13, by decide⟩; have e14 := e ⟨14, by decide⟩; have e15 := e ⟨15, by decide⟩
  simp [kappa, Fin.ofNat] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  have all : u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 ∧ u 4 = v 4 ∧ u 5 = v 5 ∧ u 6 = v 6 ∧ u 7 = v 7 ∧ u 8 = v 8 ∧ u 9 = v 9 ∧ u 10 = v 10 ∧ u 11 = v 11 ∧ u 12 = v 12 ∧ u 13 = v 13 ∧ u 14 = v 14 ∧ u 15 = v 15 := by
    generalize u 0 = a0 at *; generalize u 1 = a1 at *; generalize u 2 = a2 at *; generalize u 3 = a3 at *; generalize u 4 = a4 at *; generalize u 5 = a5 at *; generalize u 6 = a6 at *; generalize u 7 = a7 at *; generalize u 8 = a8 at *; generalize u 9 = a9 at *; generalize u 10 = a10 at *; generalize u 11 = a11 at *; generalize u 12 = a12 at *; generalize u 13 = a13 at *; generalize u 14 = a14 at *; generalize u 15 = a15 at *
    generalize v 0 = b0 at *; generalize v 1 = b1 at *; generalize v 2 = b2 at *; generalize v 3 = b3 at *; generalize v 4 = b4 at *; generalize v 5 = b5 at *; generalize v 6 = b6 at *; generalize v 7 = b7 at *; generalize v 8 = b8 at *; generalize v 9 = b9 at *; generalize v 10 = b10 at *; generalize v 11 = b11 at *; generalize v 12 = b12 at *; generalize v 13 = b13 at *; generalize v 14 = b14 at *; generalize v 15 = b15 at *
    bv_decide
  funext i
  rcases i with ⟨i, hi⟩
  have q : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact all.1
  · exact all.2.1
  · exact all.2.2.1
  · exact all.2.2.2.1
  · exact all.2.2.2.2.1
  · exact all.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem spread_lengths (i : Nat) : (spreadMoves.getD i []).length % 2 = 0 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => simp [spreadMoves]

theorem valid : Valid design 3 where
  side := rfl
  kappa := kappa16_injective
  hunts := by
    intro h hm
    simp only [design, hunts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  jump := by decide
  spread := fun r i => by simp only [design, List.length_map]; exact spread_lengths i

def permutation : State → State := permute design rounds

theorem permutation_injective (s t : State) (h : permutation s = permutation t) : s = t :=
  General.permute_injective design 3 valid rounds s t h

/-! ## Absorbing and capacity separation -/

def initial : State := fun _ _ => false

/-- Rows 0–7 receive eight little-endian bytes apiece:
    byte 8*i+y supplies the eight bits at cell (x,y), chemical i. -/
def xorBlock (s : State) (b : List UInt8) : State :=
  fun i p => if i.val < 8 then
    s i p ^^ (b.getD (8 * i.val + p.2.val) 0).toBitVec.getLsbD p.1.val
  else s i p

/-- Rows 8–15 of the state. -/
def capacity (s : State) : Fin 8 → Row 8 := fun i =>
  s ⟨8 + i.val, by omega⟩

theorem capacity_preserved (s : State) (b : List UInt8) :
    capacity (xorBlock s b) = capacity s := by
  funext i p
  simp only [capacity, xorBlock]
  rw [ite_eq_right (by omega)]

theorem xorBlock_block (s : State) (b b' : List UInt8)
    (hb : b.length = 64) (hb' : b'.length = 64)
    (he : xorBlock s b = xorBlock s b') : b = b' := by
  apply List.ext_getElem (hb.trans hb'.symm)
  intro j hj hj'
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro x hx
  let i : Fin 16 := ⟨j / 8, by omega⟩
  let p : Cell 8 := (⟨x, hx⟩, ⟨j % 8, Nat.mod_lt _ (by decide)⟩)
  have hi : i.val < 8 := by simp [i]; omega
  have hjj : 8 * i.val + p.2.val = j := by simp [i, p]; omega
  have k := congrFun (congrFun he i) p
  simp only [xorBlock, hi, ite_true, hjj, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', Option.getD_some] at k
  change (s i p ^^ b[j].toBitVec.getLsbD x) = (s i p ^^ b'[j].toBitVec.getLsbD x) at k
  cases s i p <;> simpa using k

theorem parts : Sponge.Parts permutation xorBlock capacity rate where
  perm := permutation_injective
  cap := fun s b _ => capacity_preserved s b
  block := xorBlock_block

theorem padding_injective (m m' : List UInt8)
    (h : Sponge.pad rate domain m = Sponge.pad rate domain m') : m = m' :=
  Sponge.pad_injective rate domain (by decide) m m' h

theorem padding_aligned (m : List UInt8) : (Sponge.pad rate domain m).length % rate = 0 :=
  Sponge.pad_length rate (by decide) domain m

def absorbed (m : List UInt8) : State :=
  Sponge.absorbed permutation xorBlock rate domain initial m

/-- A full-state collision between distinct messages entails an inner
capacity collision between their block-prefix states or a nonempty
prefix returning to the initial state. This does not bound either event,
and is not a digest-collision theorem. -/
theorem message_collision (m m' : List UInt8) (hne : m ≠ m')
    (h : absorbed m = absorbed m') :
    ∃ Q T Q' T',
      Sponge.chunks rate (Sponge.pad rate domain m).length (Sponge.pad rate domain m) = Q ++ T ∧
      Sponge.chunks rate (Sponge.pad rate domain m').length (Sponge.pad rate domain m') = Q' ++ T' ∧
      Q ≠ Q' ∧
      ((Sponge.absorbB permutation xorBlock initial Q ≠
          Sponge.absorbB permutation xorBlock initial Q' ∧
        capacity (Sponge.absorbB permutation xorBlock initial Q) =
          capacity (Sponge.absorbB permutation xorBlock initial Q')) ∨
       (Sponge.absorbB permutation xorBlock initial Q = initial ∧ Q ≠ [] ∧ Q' = []) ∨
       (Sponge.absorbB permutation xorBlock initial Q' = initial ∧ Q' ≠ [] ∧ Q = [])) :=
  Sponge.message_collision parts (by decide) domain (by decide) _ m m' hne h

/-! ## Evaluation with materialized rounds (no change in model) -/

/-- Evaluate all rows into a finite nested table, so the next round
reads cached bits instead of re-evaluating the previous round. -/
abbrev Table := Array (Array (Array Bool))

@[noinline] def packTable (s : State) : Table := Array.ofFn (n := 16) (fun i =>
  Array.ofFn (n := 8) (fun y => Array.ofFn (n := 8) (fun x => s i (x,y))))

@[noinline] def unpackTable (a : Table) : State := fun i p =>
  a[i.val]![p.2.val]![p.1.val]!

theorem unpack_pack (s : State) : unpackTable (packTable s) = s := by
  funext i p
  simp [unpackTable, packTable, getElem!_pos]

@[noinline] def tableRound (a : Table) (r : Nat) : Table :=
  let s := unpackTable a
  let a := packTable (react s)
  let a := packTable (hunt design (unpackTable a))
  let a := packTable (leakStep design r (unpackTable a))
  let a := packTable (spreadStep design r (unpackTable a))
  let cs := rcWords
  let d := { design with rc := fun rr i => encW (cs[rr * 16 + i]!) }
  packTable (addConstant d r (unpackTable a))

theorem tableRound_eq (a : Table) (r : Nat) :
    unpackTable (tableRound a r) = round design r (unpackTable a) := by
  simp only [tableRound, unpack_pack, round]
  rfl

theorem tableFold_eq (rs : List Nat) (a : Table) :
    unpackTable (rs.foldl tableRound a) =
      rs.foldl (fun s r => round design r s) (unpackTable a) := by
  induction rs generalizing a with
  | nil => simp only [List.foldl_nil]
  | cons r rs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, tableRound_eq]

def permutationFast (s : State) : State :=
  unpackTable ((List.range rounds).foldl tableRound (packTable s))

theorem permutationFast_eq (s : State) : permutationFast s = permutation s := by
  unfold permutationFast permutation permute
  rw [tableFold_eq, unpack_pack]

/-- The output byte at a row / byte-position. -/
def readByte (s : State) (j : Nat) : UInt8 :=
  UInt8.ofNat ((List.range 8).foldl (fun acc x =>
    acc + (if s (Fin.ofNat 16 (j/8)) (Fin.ofNat 8 x, Fin.ofNat 8 (j%8))
          then 2^x else 0)) 0)

@[noinline] def tablePermute (a : Table) : Table :=
  (List.range rounds).foldl tableRound a

theorem tablePermute_eq (a : Table) :
    unpackTable (tablePermute a) = permutation (unpackTable a) :=
  tableFold_eq _ _

def absorbTable : Nat → Table → List UInt8 → Table
  | 0, a, _ => a
  | _ + 1, a, [] => a
  | fuel + 1, a, b :: bs =>
    absorbTable fuel (tablePermute (packTable (xorBlock (unpackTable a) ((b::bs).take rate))))
      ((b::bs).drop rate)

theorem absorbTable_eq (fuel : Nat) (a : Table) (bs : List UInt8) :
    unpackTable (absorbTable fuel a bs) =
      Sponge.absorb permutation xorBlock rate fuel (unpackTable a) bs := by
  induction fuel generalizing a bs with
  | zero => rfl
  | succ f ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [absorbTable, Sponge.absorb, ih, tablePermute_eq, unpack_pack]

def absorbedTable (m : List UInt8) : Table :=
  let padded := Sponge.pad rate domain m
  absorbTable padded.length (packTable initial) padded

theorem absorbedTable_eq (m : List UInt8) : unpackTable (absorbedTable m) = absorbed m := by
  unfold absorbedTable absorbed Sponge.absorbed
  rw [absorbTable_eq, unpack_pack]

def squeezeTable : Nat → Nat → Table → List UInt8
  | 0, _, _ => []
  | fuel + 1, n, a =>
    if n = 0 then [] else
      let out := (List.range (min rate n)).map (readByte (unpackTable a))
      if n ≤ rate then out else out ++ squeezeTable fuel (n - rate) (tablePermute a)

def xof (m : List UInt8) (n : Nat) : List UInt8 :=
  squeezeTable ((n + rate - 1) / rate) n (absorbedTable m)


/-! ## Cross-implementation known-answer tests

Expected bytes were generated by the current Rust scalar AND NEON
implementations, rebuilding their tables from `designs/ph-256.txt`.
The full 44-round permutation traverses all four drift phases, including
phase 3 → 0. The 63-byte message exercises the merged domain/end bit,
64 bytes the additional padding block, and 65 bytes with 80 output
bytes exercises a second squeeze block. These are finite tests, not
universal implementation-equivalence proofs. Like the PH-32 vectors,
they use compiled evaluation (`native_decide`).
-/

theorem vector_0_32 : xof [] 32 =
    [9, 150, 198, 65, 14, 86, 20, 88, 72, 64, 239, 176, 110, 139, 183, 49, 243, 90, 121, 214, 40, 51, 81, 110, 48, 247, 237, 33, 13, 177, 18, 202] := by native_decide

theorem vector_3_32 : xof [97,98,99] 32 =
    [87, 213, 39, 49, 5, 135, 152, 243, 185, 9, 115, 218, 37, 215, 214, 151, 150, 224, 203, 134, 55, 98, 69, 133, 74, 168, 134, 47, 12, 65, 211, 108] := by native_decide

theorem vector_63_32 : xof ((List.range 63).map UInt8.ofNat) 32 =
    [154, 150, 94, 131, 125, 118, 85, 49, 100, 165, 129, 117, 178, 145, 42, 175, 201, 90, 97, 215, 93, 168, 71, 26, 248, 126, 148, 210, 81, 249, 146, 23] := by native_decide

theorem vector_64_32 : xof ((List.range 64).map UInt8.ofNat) 32 =
    [242, 24, 23, 77, 160, 23, 80, 223, 174, 107, 210, 229, 224, 49, 14, 155, 191, 18, 134, 19, 50, 241, 12, 103, 87, 132, 63, 89, 155, 71, 128, 19] := by native_decide

theorem vector_65_80 : xof ((List.range 65).map UInt8.ofNat) 80 =
    [190, 165, 88, 243, 73, 105, 143, 90, 9, 60, 185, 108, 60, 8, 234, 11, 65, 4, 109, 226, 41, 172, 157, 31, 183, 207, 254, 17, 184, 199, 217, 11, 145, 23, 130, 236, 39, 191, 123, 183, 151, 54, 61, 75, 186, 116, 19, 49, 139, 40, 165, 182, 164, 184, 191, 156, 180, 172, 34, 34, 127, 13, 51, 8, 42, 121, 81, 155, 99, 160, 255, 134, 83, 206, 125, 19, 34, 162, 211, 98] := by native_decide

end PheroHash.General.PH256
