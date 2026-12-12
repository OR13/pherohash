import PheroHash

/-- `lake exe pherohash [STRING...]`: PheroHash-256 of each argument's UTF-8 bytes. -/
def main (args : List String) : IO Unit := do
  let args := if args.isEmpty then [""] else args
  for a in args do
    IO.println s!"{PheroHash.toHex (PheroHash.hash256 a.toUTF8.toList)}  {repr a}"
