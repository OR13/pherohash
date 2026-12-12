/-!
# PheroHash reference specification

An executable Lean model of the PheroHash permutation and XOF, written to be
read next to `draft-steele-pherohash.md`. It favours clarity over speed: every
definition here should match one paragraph of the draft.
-/

namespace PheroHash

/-- One row of the grid: 64 cells, cell `j` is bit `j`. -/
abbrev Word := BitVec 64

/-- The 512-bit state: eight rows. -/
abbrev State := Vector Word 8

def rounds : Nat := 24
def rate : Nat := 32
def domainXof : UInt8 := 0x1F

/-- `rot x a`: cell `j` of the result is cell `(j + a) mod 64` of `x`. -/
def rot (x : Word) (a : Int) : Word :=
  x.rotateRight (a % 64).toNat

/-! ## The rule κ -/

/-- κ on a ring of `n` cells held in a `BitVec n`:
`y_j = x_j + (1 + x_{j+1}) x_{j+2} + (1 + x_{j+1}) (1 + x_{j+3}) x_{j+4}`. -/
def kappa {n : Nat} (x : BitVec n) : BitVec n :=
  let n1 := ~~~ x.rotateRight 1
  x ^^^ (n1 &&& x.rotateRight 2) ^^^ (n1 &&& ~~~ x.rotateRight 3 &&& x.rotateRight 4)

/-- κ along a row (a ring of 64 cells). -/
def kappaRow (x : Word) : Word := kappa x

/-- κ across the rows: column `j` is a ring of 8 cells, one from each row. -/
def kappaColumns (s : State) : State :=
  Vector.ofFn fun i =>
    let n1 := ~~~ s.get (i + 1)
    s.get i ^^^ (n1 &&& s.get (i + 2)) ^^^ (n1 &&& ~~~ s.get (i + 3) &&& s.get (i + 4))

/-! ## Leak and spread (the first design, v0)

The permutation no longer uses these; they stay because `Proofs.lean` and
`Exercises.lean` reason about them. -/

def leakOffsets : Vector (Int × Int) 8 :=
  #v[(1, -3), (3, -7), (7, -15), (15, -2), (2, -5), (5, -11), (11, -23), (23, -1)]

def spreadOffsets : Vector (Int × Int) 8 :=
  #v[(1, 4), (2, 11), (5, 19), (7, 30), (9, 23), (13, 41), (17, 50), (3, 29)]

/-- Leak step `k`: row `k + 1` (mod 8) takes in row `k` at two offsets. -/
def leakStep (k : Fin 8) (s : State) : State :=
  let (a, b) := leakOffsets.get k
  Vector.ofFn fun j =>
    if j = k + 1 then s.get j ^^^ rot (s.get k) a ^^^ rot (s.get k) b else s.get j

/-- Leak: steps `0` to `7` in order. -/
def leak (s : State) : State :=
  s |> leakStep 0 |> leakStep 1 |> leakStep 2 |> leakStep 3
    |> leakStep 4 |> leakStep 5 |> leakStep 6 |> leakStep 7

/-- Spread one row with offsets `(a, b)`. -/
def spreadWord (a b : Int) (x : Word) : Word :=
  x ^^^ rot x a ^^^ rot x b

def spread (s : State) : State :=
  Vector.ofFn fun i =>
    let (a, b) := spreadOffsets.get i
    spreadWord a b (s.get i)

/-! ## Shift and mix (the wide-trail linear layer)

Column `j` is read as a byte whose bit `r` is the cell in row `r`. The 64
columns form 8 groups of 8: column `8 g + i` is entry `i` of group `g`. -/

/-- Multiplication in GF(2^8) modulo `x^8 + x^4 + x^3 + x^2 + 1`. -/
def gmul (a b : UInt8) : UInt8 := Id.run do
  let mut a := a
  let mut b := b
  let mut r : UInt8 := 0
  for _ in [0:8] do
    if b &&& 1 == 1 then r := r ^^^ a
    let hi := a &&& 0x80
    a := a <<< 1
    if hi != 0 then a := a ^^^ 0x1D
    b := b >>> 1
  return r

/-- First row of the circulant mixing matrix. -/
def mixCoeffs : List UInt8 := [1, 1, 4, 1, 8, 5, 2, 9]

/-- Column `j` as a byte. -/
def column (s : State) (j : Nat) : UInt8 :=
  (List.range 8).foldl
    (fun acc r => acc ||| ((((s.getD r 0#64) >>> j).toNat % 2).toUInt8 <<< r.toUInt8)) 0

def toColumns (s : State) : Array UInt8 := (Array.range 64).map (column s)

def ofColumns (c : Array UInt8) : State :=
  Vector.ofFn fun (r : Fin 8) =>
    (List.range 64).foldl
      (fun acc j => acc ||| (BitVec.ofNat 64 ((c.getD j 0 >>> r.val.toUInt8) &&& 1).toNat <<< j)) 0#64

/-- Shift: column `8 g + i` moves to column `8 ((g + i) mod 8) + i`. So new
column `8 h + i` is old column `8 ((h - i) mod 8) + i`. -/
def shiftColumns (c : Array UInt8) : Array UInt8 :=
  (Array.range 64).map fun j =>
    let h := j / 8
    let i := j % 8
    c.getD (8 * ((h + 8 - i) % 8) + i) 0

/-- Mix: entry `i` of each group becomes the sum over `k` of
`mixCoeffs[(k - i) mod 8] * entry k`. -/
def mixColumns (c : Array UInt8) : Array UInt8 :=
  (Array.range 64).map fun j =>
    let g := j / 8
    let i := j % 8
    (List.range 8).foldl
      (fun acc k => acc ^^^ gmul (mixCoeffs.getD ((k + 8 - i) % 8) 0) (c.getD (8 * g + k) 0)) 0

/-! ## Round constants -/

def rcSeed : Word := 0x6A09E667F3BCC908#64

/-- Multiply by `x` modulo `x^64 + x^4 + x^3 + x + 1`. -/
def lfsrStep (s : Word) : Word :=
  (s <<< 1) ^^^ (if s.msb then 0x1B#64 else 0#64)

def clock64 (s : Word) : Word :=
  (List.range 64).foldl (fun s _ => lfsrStep s) s

/-- `n` successive 64-clock outputs of the shift register starting after `s`. -/
def rcStream : Nat → Word → List Word
  | 0, _ => []
  | n + 1, s => let s' := clock64 s; s' :: rcStream n s'

def rcWords : Array Word := (rcStream (rounds * 8) rcSeed).toArray

/-- Round constant for round `r`, row `i`. -/
def rc (r : Nat) (i : Fin 8) : Word := rcWords[r * 8 + i.val]!

def addConstant (r : Nat) (s : State) : State :=
  Vector.ofFn fun i => s.get i ^^^ rc r i

/-! ## The permutation -/

/-- Round `r`: react (κ across the columns), shift, mix, add the round
constant. -/
def round (r : Nat) (s : State) : State :=
  addConstant r (ofColumns (mixColumns (shiftColumns (toColumns (kappaColumns s)))))

def permute (s : State) : State :=
  (List.range rounds).foldl (fun s r => round r s) s

/-! ## Sponge -/

/-- Little-endian word from up to 8 bytes. -/
def wordOfBytes : List UInt8 → Word
  | [] => 0#64
  | b :: bs => BitVec.ofNat 64 b.toNat ||| (wordOfBytes bs <<< 8)

def bytesOfWord (w : Word) : List UInt8 :=
  (List.range 8).map fun j => (w >>> (8 * j)).toNat.toUInt8

/-- SHAKE-style padding: domain byte, zeros, and a final `0x80` bit. -/
def pad (domain : UInt8) (m : List UInt8) : List UInt8 :=
  let q := rate - m.length % rate
  if q = 1 then m ++ [domain ^^^ 0x80]
  else m ++ [domain] ++ List.replicate (q - 2) 0 ++ [0x80]

/-- XOR a 32-byte block into rows 0 to 3. -/
def xorBlock (s : State) (blk : List UInt8) : State :=
  Vector.ofFn fun i =>
    if i.val < 4 then s.get i ^^^ wordOfBytes ((blk.drop (8 * i.val)).take 8) else s.get i

/-- Absorb a padded message, one block per permutation call.
`fuel` bounds the recursion; the message length is always enough. -/
def absorb : (fuel : Nat) → State → List UInt8 → State
  | 0, s, _ => s
  | _ + 1, s, [] => s
  | fuel + 1, s, l => absorb fuel (permute (xorBlock s (l.take rate))) (l.drop rate)

def rateBytes (s : State) : List UInt8 :=
  (List.range 4).flatMap fun i => bytesOfWord (s.getD i 0)

def squeeze : Nat → State → List UInt8
  | 0, _ => []
  | k + 1, s => rateBytes s ++ squeeze k (permute s)

/-- PheroHash-XOF: `len` bytes of output for message `m`. -/
def xof (m : List UInt8) (len : Nat) : List UInt8 :=
  let p := pad domainXof m
  let s := absorb p.length (Vector.replicate 8 0#64) p
  (squeeze ((len + rate - 1) / rate) s).take len

/-- PheroHash-256. -/
def hash256 (m : List UInt8) : List UInt8 := xof m 32

/-! ## Helpers for printing -/

def hexByte (b : UInt8) : String :=
  let d := Nat.toDigits 16 b.toNat
  String.ofList (if d.length = 1 then '0' :: d else d)

def toHex (l : List UInt8) : String := String.join (l.map hexByte)

def wordHex (w : Word) : String :=
  toHex ((bytesOfWord w).reverse)

end PheroHash
