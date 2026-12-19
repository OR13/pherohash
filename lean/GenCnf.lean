/-
`lake exe gencnf ROUNDS diff|lin W START [KNOWN]`: print the CNF of
`PheroHash.Encoder.cnfText` ("some trail weighs at most W-1 bits"), the
same text as `ECO_START=START eco cnf ROUNDS diff|lin W`. KNOWN is a comma
separated list of proven shorter-window bounds (1 round, 2 rounds, ...);
no recorded certificate uses it.
-/
import PheroHash.Encoder

open PheroHash.Encoder

def main (args : List String) : IO UInt32 := do
  match args with
  | n :: kind :: w :: start :: rest =>
    let known := match rest with
      | k :: _ => 0 :: (k.splitOn ",").filterMap (·.trimAscii.toString.toNat?)
      | [] => []
    match n.toNat?, Kind.parse? kind, w.toNat?, start.toNat? with
    | some n, some kind, some w, some start =>
      (← IO.getStdout).putStr (cnfText { rounds := n, kind, w, start, known })
      return 0
    | _, _, _, _ =>
      IO.eprintln "gencnf: bad argument"
      return 2
  | _ =>
    IO.eprintln "usage: gencnf ROUNDS diff|lin W START [KNOWN]"
    return 2
