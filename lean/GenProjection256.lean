import PheroHash.Security.PH256ProjectionOrder

open PheroHash.Security.PH256ProjectionEncoder
open PheroHash.Security.PH256ProjectionOrder

def main (args : List String) : IO UInt32 := do
  let (check,args) := match args with
    | "--check" :: rest => (true,rest)
    | _ => (false,args)
  let (compact,args) := match args with
    | "--compact" :: rest => (true,rest)
    | _ => (false,args)
  let (ordered,args) := match args with
    | "--ordered" :: rest => (true,rest)
    | _ => (false,args)
  let (pin,args) := match args with
    | "--example" :: rest => (true,rest)
    | _ => (false,args)
  if compact && ordered then return 2
  let text := fun r n => if compact then (if pin then compactPinnedCnfText r n else compactCnfText r n) else if ordered then (if pin then orderedPinnedCnfText r n else orderedCnfText r n) else PheroHash.Security.PH256ProjectionEncoder.cnfText r n pin
  let form := fun r n => if compact then (if pin then compactPinnedFormula r n else compactFormula r n) else if ordered then (if pin then orderedPinnedFormula r n else orderedFormula r n) else PheroHash.Security.PH256ProjectionEncoder.formula r n pin
  match args with
  | [r,n,stem] =>
    match r.toNat?, n.toNat? with
    | some r,some n =>
      if !check || r+n > 44 || n == 0 then return 2
      let cnf ← IO.FS.readFile (stem ++ ".cnf")
      if cnf != text r n then
        IO.eprintln "REJECTED: CNF differs from exact generator"
        return 1
      let cert ← IO.FS.readFile (stem ++ ".lrat")
      let ok := Std.Tactic.BVDecide.Reflect.verifyCert (form r n) cert
      IO.println (if ok then "UNSAT proof checked against exact generated CNF" else "REJECTED")
      return if ok then 0 else 1
    | _,_ => return 2
  | [r,n] =>
    match r.toNat?, n.toNat? with
    | some r, some n =>
      if check || r+n > 44 || n == 0 then
        IO.eprintln "round window must be within the 44-round permutation"
        return 2
      (← IO.getStdout).putStr (text r n)
      return 0
    | _, _ => return 2
  | _ =>
    IO.eprintln "usage: genprojection256 [--check] [--ordered|--compact] [--example] START ROUNDS [STEM]"
    return 2
