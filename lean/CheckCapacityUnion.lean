import PheroHash.Security.PH256CapacityFingerprint

open PheroHash.Security.PH256CapacityFingerprint

def main (args : List String) : IO UInt32 := do
  match args with
  | k::n::row::starts =>
    match k.toNat?,n.toNat?,row.toNat?,starts.mapM String.toNat? with
    | some k,some n,some row,some los =>
      if k == 0 || k > 16 || n == 0 || n > 44 || row >= 8 || los.isEmpty || los.length > 32 ||
          los.any (fun lo => lo+k>512) then
        IO.eprintln "require 1 <= K <= 16, 1 <= ROUNDS <= 44, 0 <= ROW < 8, 1..32 slice starts, each LO+K <= 512"
        return 2
      let r := Fin.ofNat 8 row
      let checked := unionCheck los k n r
      IO.println s!"{1+los.length*(2^k-1)} labels; distinct capacity-row fingerprints: {checked}"
      return if checked then 0 else 1
    | _,_,_,_ => return 2
  | _ => IO.eprintln "usage: checkcapacityunion K ROUNDS CAPACITY_ROW LO..."; return 2
