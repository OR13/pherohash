import PheroHash.Security.PH256CapacityEncoder

open PheroHash.Security.PH256CapacityEncoder

def main (args : List String) : IO UInt32 := do
  let (check,args) := match args with
    | "--check" :: rest => (true,rest)
    | _ => (false,args)
  match args with
  | [lo,hi,n] | [lo,hi,n,_] =>
    match lo.toNat?,hi.toNat?,n.toNat? with
    | some lo,some hi,some n =>
      if hi ≤ lo || hi > 512 || n == 0 || n > 44 then
        IO.eprintln "require 0 <= LO < HI <= 512 and 1 <= ROUNDS <= 44"
        return 2
      if check then
        match args with
        | [_,_,_,stem] =>
          let bytes ← IO.FS.readFile (stem ++ ".cnf")
          if bytes != cnfText lo hi n then
            IO.eprintln "REJECTED: CNF differs from exact generator"
            return 1
          let cert ← IO.FS.readFile (stem ++ ".lrat")
          let ok := Std.Tactic.BVDecide.Reflect.verifyCert (formula lo hi n) cert
          IO.println (if ok then "UNSAT proof checked against exact capacity query" else "REJECTED")
          return if ok then 0 else 1
        | _ => return 2
      else
        if args.length != 3 then return 2
        (← IO.getStdout).putStr (cnfText lo hi n)
        return 0
    | _,_,_ => return 2
  | _ =>
    IO.eprintln "usage: gencapacity256 [--check] LO HI ROUNDS [STEM]"
    return 2
