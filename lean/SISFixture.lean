import PheroHash.Research.ParameterizedGames

/-! Deliberately tiny, deterministic PUBLIC conformance fixture.
Not a key-generation algorithm or candidate security parameter set. -/
open PheroHash.Research.ParameterizedSIS
open PheroHash.Research.ParameterizedTree

def toyMatrix : Matrix 2 1024 257 :=
  fun i j => Fin.ofNat 257 (17 + 29*i.val + 13*j.val + j.val*j.val)

def main : IO Unit := do
  for n in [0,1,126,127,128,255,256,513] do
    let msg := (List.range n).map fun i => UInt8.ofNat (i*251+7)
    let digest := hashBytesCached (k:=1) toyMatrix (by decide) 9 (by decide) (by decide) (by decide) msg
    IO.println s!"{n} {(digest[0]?.getD 0).val} {(digest[1]?.getD 0).val}"
