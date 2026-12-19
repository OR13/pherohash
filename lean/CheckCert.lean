/-
`lake exe checkcert --gen ROUNDS diff|lin W START STEM`: check the LRAT
proof `STEM.lrat` against the formula Lean itself defines for these
parameters (`PheroHash.Encoder.formula`, sound by
`PheroHash.Encoder.check_sound`). The file `STEM.cnf`, if there is one, is
only compared: the certificate is rejected unless it is byte for byte
`PheroHash.Encoder.cnfText`.

`lake exe checkcert STEM...` (the earlier behaviour): check `STEM.cnf`
against `STEM.lrat` with `PheroHash.Certs.check` (sound by
`PheroHash.Certs.check_sound`). This says only that the file is
unsatisfiable, whatever wrote it.
-/
import PheroHash.Certs
import PheroHash.Encoder

open PheroHash

def checkGenerated (n kind w start stem : String) : IO UInt32 := do
  match n.toNat?, Encoder.Kind.parse? kind, w.toNat?, start.toNat? with
  | some n, some kind, some w, some start =>
    let p : Encoder.Params := { rounds := n, kind, w, start }
    let cnfFile : System.FilePath := s!"{stem}.cnf"
    if ← cnfFile.pathExists then
      if (← IO.FS.readFile cnfFile) != Encoder.cnfText p then
        IO.println s!"{stem}: REJECTED ({stem}.cnf is not the CNF Lean generates)"
        return 1
    let cert ← IO.FS.readFile s!"{stem}.lrat"
    let ok := Encoder.check p cert
    IO.println s!"{stem}: {if ok then "UNSAT proof checked against the Lean-generated CNF" else "REJECTED"}"
    return if ok then 0 else 1
  | _, _, _, _ =>
    IO.eprintln "usage: checkcert --gen ROUNDS diff|lin W START STEM"
    return 2

def main (args : List String) : IO UInt32 := do
  if let ["--gen", n, kind, w, start, stem] := args then
    return ← checkGenerated n kind w start stem
  if args.head? == some "--gen" then
    IO.eprintln "usage: checkcert --gen ROUNDS diff|lin W START STEM"
    return 2
  let mut bad := 0
  for stem in args do
    let cnf ← IO.FS.readFile s!"{stem}.cnf"
    let cert ← IO.FS.readFile s!"{stem}.lrat"
    let ok := PheroHash.Certs.check cnf cert
    IO.println s!"{stem}: {if ok then "UNSAT proof checked" else "REJECTED"}"
    if !ok then bad := bad + 1
  return if bad == 0 then 0 else 1
