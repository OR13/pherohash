import PheroHash.Security.PH256FoldedPair

open PheroHash.Security.PH256CapacityPair
open PheroHash.Security.PH256CapacityTail

def main (args : List String) : IO UInt32 := do
  let (check,args) := match args with
    | "--check" :: rest => (true,rest)
    | _ => (false,args)
  let (cut,args) := match args with
    | "--cut" :: rest => (true,rest)
    | _ => (false,args)
  let (folded,args) := match args with
    | "--folded" :: rest => (true,rest)
    | _ => (false,args)
  if cut && folded then return 2
  let text := fun a b c d n => if folded then PheroHash.Security.PH256FoldedPair.cnfText a b c d n else if cut then cutCnfText a b c d n else cnfText a b c d n
  let form := fun a b c d n => if folded then PheroHash.Security.PH256FoldedPair.formula a b c d n else if cut then cutFormula a b c d n else formula a b c d n
  match args with
  | [a,b,c,d,n] | [a,b,c,d,n,_] =>
    match a.toNat?,b.toNat?,c.toNat?,d.toNat?,n.toNat? with
    | some a,some b,some c,some d,some n =>
      if b ≤ a || b > 512 || d ≤ c || d > 512 || n == 0 || n > 44 then
        IO.eprintln "require 0 <= LO1 < HI1 <= 512, 0 <= LO2 < HI2 <= 512, 1 <= ROUNDS <= 44"
        return 2
      if check then
        match args with
        | [_,_,_,_,_,stem] =>
          let bytes ← IO.FS.readFile (stem ++ ".cnf")
          if bytes != text a b c d n then
            IO.eprintln "REJECTED: CNF differs from exact generator"
            return 1
          let cert ← IO.FS.readFile (stem ++ ".lrat")
          let ok := Std.Tactic.BVDecide.Reflect.verifyCert (form a b c d n) cert
          IO.println (if ok then "UNSAT proof checked against exact capacity-pair query" else "REJECTED")
          return if ok then 0 else 1
        | _ => return 2
      else
        if args.length != 5 then return 2
        (← IO.getStdout).putStr (text a b c d n)
        return 0
    | _,_,_,_,_ => return 2
  | _ =>
    IO.eprintln "usage: gencapacitypair256 [--check] [--cut|--folded] LO1 HI1 LO2 HI2 ROUNDS [STEM]"
    return 2
