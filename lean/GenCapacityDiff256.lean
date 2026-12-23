import PheroHash.Security.PH256FoldedDiff

open PheroHash.Security.PH256FoldedDiff

def main (args : List String) : IO UInt32 := do
  let (check,args) := match args with
    | "--check" :: rest => (true,rest)
    | _ => (false,args)
  match args with
  | [a,b,bit,n] | [a,b,bit,n,_] =>
    match a.toNat?,b.toNat?,(bit.splitOn ",").mapM String.toNat?,n.toNat? with
    | some a,some b,some bits,some n =>
      if b ≤ a || b > 512 || bits.isEmpty || bits.any (fun i => i < a || i ≥ b) || bits.length != bits.eraseDups.length || n == 0 || n > 44 then
        IO.eprintln "require distinct bits, 0 <= LO <= BIT < HI <= 512 and 1 <= ROUNDS <= 44"
        return 2
      if check then
        match args with
        | [_,_,_,_,stem] =>
          let bytes ← IO.FS.readFile (stem ++ ".cnf")
          if bytes != Mask.cnfText a b bits n then
            IO.eprintln "REJECTED: CNF differs from exact generator"
            return 1
          let cert ← IO.FS.readFile (stem ++ ".lrat")
          let ok := Std.Tactic.BVDecide.Reflect.verifyCert (Mask.formula a b bits n) cert
          IO.println (if ok then "UNSAT proof checked against exact capacity differential query" else "REJECTED")
          return if ok then 0 else 1
        | _ => return 2
      else
        if args.length != 4 then return 2
        (← IO.getStdout).putStr (Mask.cnfText a b bits n)
        return 0
    | _,_,_,_ => return 2
  | _ =>
    IO.eprintln "usage: gencapacitydiff256 [--check] LO HI BIT[,BIT...] ROUNDS [STEM]"
    return 2
