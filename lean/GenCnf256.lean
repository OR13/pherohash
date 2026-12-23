import PheroHash.Security.PH256Encoder

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--check",n,w,start,stem] =>
    match n.toNat?, w.toNat?, start.toNat? with
    | some n, some w, some start =>
      let cnfFile : System.FilePath := s!"{stem}.cnf"
      if ← cnfFile.pathExists then
        if (← IO.FS.readFile cnfFile) != PheroHash.Security.PH256Encoder.cnfText n start w then
          IO.eprintln "REJECTED: CNF differs from Lean"
          return 1
      let cert ← IO.FS.readFile s!"{stem}.lrat"
      let ok := PheroHash.Security.PH256Encoder.check n start w cert
      IO.println (if ok then "UNSAT proof checked against Lean-generated PH-256 CNF" else "REJECTED")
      return if ok then 0 else 1
    | _,_,_ => IO.eprintln "gencnf256: bad argument"; return 2
  | [n,w,start] =>
    match n.toNat?, w.toNat?, start.toNat? with
    | some n, some w, some start =>
      (← IO.getStdout).putStr (PheroHash.Security.PH256Encoder.cnfText n start w)
      return 0
    | _,_,_ => IO.eprintln "gencnf256: bad argument"; return 2
  | _ => IO.eprintln "usage: gencnf256 ROUNDS W START | gencnf256 --check ROUNDS W START STEM"; return 2
