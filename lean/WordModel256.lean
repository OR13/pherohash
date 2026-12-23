import PheroHash.Security.PH256WordModel

open PheroHash.Security.PH256WordModel

def main (args : List String) : IO UInt32 := do
  let (xofMode,args) := match args with
    | "--xof" :: rest => (true,rest)
    | _ => (false,args)
  let [path] := args | return 2
  let raw ← IO.FS.readFile path
  for line in raw.splitOn "\n" do
    if line.isEmpty then continue
    let some (n :: ws) := (line.splitOn " ").mapM String.toNat? | return 2
    if xofMode then
      if n > 1024 || ws.length > 1024 || ws.any (· ≥ 256) then return 2
      let out := wXof (ws.map UInt8.ofNat) n
      IO.println (String.intercalate " " (out.map fun w => toString w.toNat))
    else
      if n == 0 || n > 44 || ws.length != 16 || ws.any (· ≥ 2^64) then return 2
      let a := ws.toArray.map (BitVec.ofNat 64)
      let out := wPrefix n a
      IO.println (String.intercalate " " (out.toList.map fun w => toString w.toNat))
  return 0
