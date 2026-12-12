import PheroHash.Spec

/-!
# Known-answer tests

The same values are in the draft's appendix and in `rust/tests/vectors.rs`.
`native_decide` compiles both sides and compares them, so these lines fail
to build if the Lean model and the Rust implementation ever disagree.
-/

namespace PheroHash

def seq (n : Nat) : List UInt8 := (List.range n).map Nat.toUInt8

def zeroState : State := Vector.replicate 8 0#64

example : (permute zeroState).toList.map wordHex =
    ["4176a9e898d15b21", "51a201da83ee2f34", "21e7404f579e4562", "729164ea6d2ef41b",
     "caafdfbff42f8374", "9036b09bb923333f", "d2d2b2f0d5536dfd", "34a1ce2c55b0a86e"] := by
  native_decide

example : toHex (xof [] 64) =
    "40ac22747fddbf64c1147096ee344cfa8b7dd86ab6181066e62aef18d149d612" ++
    "dc166c8d8f2ecae5414c316cd775499bdcc309c40eca0f88b8dc660f34249cc2" := by
  native_decide

example : toHex (xof "abc".toUTF8.toList 32) =
    "57f5756e36ba5cec5d08d265a186eca7219b3394c1e0af7396e45f62e4233ccd" := by
  native_decide

example : toHex (xof (seq 31) 32) =
    "b331d087017ba4521a59e0ba63dd32496aaa905536e6a33bd9c71620c0776b2e" := by
  native_decide

example : toHex (xof (seq 32) 32) =
    "d94f72052004ab04f0dfbada6e01d8a03eb613c9c43eb53dbdac17933485875f" := by
  native_decide

example : toHex (xof (seq 256) 32) =
    "5eede91aff68ffb59ba17a206459ee5c947d5ed3a893928e097cb16280371833" := by
  native_decide

end PheroHash
