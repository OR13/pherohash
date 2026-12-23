import PheroHash.Research.BalancedTree

/-! Tiny deterministic public research fixture, not secure parameters. -/
open PheroHash.Research.ParameterizedRing
open PheroHash.Research.ParameterizedGames
open PheroHash.Research.BalancedTree

def toyKey : PolyKey 128 8 257 :=
  fun i j => Fin.ofNat 257 (17 + 29*i.val + 13*j.val + j.val*j.val)

def toyParams : Params 8 1 257 :=
  ⟨by decide,9,by decide,by decide,by decide⟩

def main : IO Unit := do
  for n in [0,1,126,127,128,255,256,513] do
    let msg := (List.range n).map fun i => UInt8.ofNat (i*251+7)
    let digest := cachedBytesBalanced (expand toyKey (by decide) (by decide) (by decide)) toyParams msg
    IO.println (toString n ++ " " ++ String.intercalate " " (digest.toList.map (fun v => toString v.val)))
