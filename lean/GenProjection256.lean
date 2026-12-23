import PheroHash.Security.PH256ProjectionEncoder

def main (args : List String) : IO UInt32 := do
  let (check,args) := match args with
    | "--check" :: rest => (true,rest)
    | _ => (false,args)
  let (pin,args) := match args with
    | "--example" :: rest => (true,rest)
    | _ => (false,args)
  match args with
  | [r,n,stem] =>
    match r.toNat?, n.toNat? with
    | some r,some n =>
      if !check || r+n > 44 || n == 0 then return 2
      let cnf ← IO.FS.readFile (stem ++ ".cnf")
      if cnf != PheroHash.Security.PH256ProjectionEncoder.cnfText r n pin then
        IO.eprintln "REJECTED: CNF differs from exact generator"
        return 1
      let cert ← IO.FS.readFile (stem ++ ".lrat")
      let ok := Std.Tactic.BVDecide.Reflect.verifyCert (PheroHash.Security.PH256ProjectionEncoder.formula r n pin) cert
      IO.println (if ok then "UNSAT proof checked against exact generated CNF" else "REJECTED")
      return if ok then 0 else 1
    | _,_ => return 2
  | [r,n] =>
    match r.toNat?, n.toNat? with
    | some r, some n =>
      if check || r+n > 44 || n == 0 then
        IO.eprintln "round window must be within the 44-round permutation"
        return 2
      (← IO.getStdout).putStr (PheroHash.Security.PH256ProjectionEncoder.cnfText r n pin)
      return 0
    | _, _ => return 2
  | _ =>
    IO.eprintln "usage: genprojection256 [--check] [--example] START ROUNDS [STEM]"
    return 2
