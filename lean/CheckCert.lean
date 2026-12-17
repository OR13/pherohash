/-
`lake exe checkcert STEM...`: check `STEM.cnf` against `STEM.lrat` with
`PheroHash.Certs.check` (sound by `PheroHash.Certs.check_sound`).
-/
import PheroHash.Certs

def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  for stem in args do
    let cnf ← IO.FS.readFile s!"{stem}.cnf"
    let cert ← IO.FS.readFile s!"{stem}.lrat"
    let ok := PheroHash.Certs.check cnf cert
    IO.println s!"{stem}: {if ok then "UNSAT proof checked" else "REJECTED"}"
    if !ok then bad := bad + 1
  return if bad == 0 then 0 else 1
