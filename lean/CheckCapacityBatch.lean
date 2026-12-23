import PheroHash.Security.PH256Batched

open PheroHash.Security.PH256Batched

def main (args : List String) : IO UInt32 := do
  match args with
  | [lo,k,n] =>
    match lo.toNat?,k.toNat?,n.toNat? with
    | some lo,some k,some n =>
      if k == 0 || k > 16 || lo+k > 512 || n == 0 || n > 44 then
        IO.eprintln "require 1 <= K <= 16, LO+K <= 512, and 1 <= ROUNDS <= 44"
        return 2
      let mask := capacityMatchMask lo k n
      let hits := (List.range (2^k)).countP fun i => mask.getLsbD i
      IO.println s!"{hits} of {2^k} lanes match zero capacity; only zero: {mask == 1}"
      return if mask == 1 then 0 else 1
    | _,_,_ => return 2
  | _ => IO.eprintln "usage: checkcapacitybatch LO K ROUNDS"; return 2
