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
    ["fbe6547747d1542b", "8065f6c0e3fab986", "01ae8805461d965f", "79faa7152d3c5f7b",
     "dfd07d4350c5606a", "eeaa3788b164065e", "d973ce2b691da115", "3326e51f2708471a"] := by
  native_decide

example : toHex (xof [] 64) =
    "81e8aef6b44a1fab39cbb4423b4fa4690bb1e06e64e658ddf2b2e3bd0388e7da" ++
    "57db5b5db2ba094ac39bb8c9a48b2c3cd853211f207a3c047d498df0fa70ab80" := by
  native_decide

example : toHex (xof "abc".toUTF8.toList 32) =
    "4e3f594b12102c9120aba9fca52cc4c0ba3cbf8b979f6799fd0023be58cbdcca" := by
  native_decide

example : toHex (xof (seq 31) 32) =
    "f9464b718a613cca46a8eb3ff8c9f20f3884f5099002376b33891963397a837d" := by
  native_decide

example : toHex (xof (seq 32) 32) =
    "042fdab28e90e310484da17acb753b747ec80a5efdddd4a417a8468fcc89cfb6" := by
  native_decide

example : toHex (xof (seq 256) 32) =
    "a6c70ad35f8b5ecfe5fbc59c034a72b0903af387427b79371914fc164009220a" := by
  native_decide

end PheroHash
