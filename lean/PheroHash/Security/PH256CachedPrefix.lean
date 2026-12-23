import PheroHash.Security.PH256Trace

/-! Cached layer evaluation of the exact reference round. The
previous table evaluator materializes each layer; this additionally
materializes individual sequential Hunt and leak updates so that
the zero-prefix target can be computed in bounded time. -/
namespace PheroHash.Security.PH256CachedPrefix
open PheroHash.General
open PheroHash.General.PH256
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Trace

def materializeFold {α : Type} (step : S → α → S) (a : Table) (xs : List α) : Table :=
  xs.foldl (fun a x => packTable (step (unpackTable a) x)) a

theorem materializeFold_eq {α : Type} (step : S → α → S) (a : Table) (xs : List α) :
    unpackTable (materializeFold step a xs) = xs.foldl step (unpackTable a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [materializeFold,List.foldl_cons]
    rw [← materializeFold,ih,unpack_pack]

def leakUpdate (r : Nat) (s : S) (k : Nat) : S :=
  PheroHash.General.setRow s (k+PH256.design.jump)
    (PheroHash.General.xr (PheroHash.General.row s (k+PH256.design.jump))
      (PheroHash.General.moved (PH256.design.leak r k) (PheroHash.General.row s k)))

def spreadUpdate (r : Nat) (s : S) (k : Nat) : S :=
  PheroHash.General.setRow s k
    (PheroHash.General.spreadRow (PH256.design.spread r k) (PheroHash.General.row s k))

@[noinline] def cachedRound (a : Table) (r : Nat) : Table :=
  let b := packTable (PheroHash.General.react (unpackTable a))
  let c := materializeFold PheroHash.General.huntStep b PH256.design.hunts
  let d := materializeFold (leakUpdate r) c (List.range 16)
  let e := materializeFold (spreadUpdate r) d (List.range 16)
  let cs := PH256.rcWords
  let design' := {PH256.design with rc := fun rr i => PH256.encW (cs[rr*16+i]!)}
  packTable (PheroHash.General.addConstant design' r (unpackTable e))

theorem cachedRound_eq (a : Table) (r : Nat) :
    unpackTable (cachedRound a r) = PheroHash.General.round PH256.design r (unpackTable a) := by
  unfold cachedRound PheroHash.General.round
  dsimp only
  rw [unpack_pack,materializeFold_eq,materializeFold_eq,materializeFold_eq,unpack_pack]
  rfl

def cachedPrefix : Nat → Table → Table
  | 0,a => a
  | n+1,a => cachedRound (cachedPrefix n a) n

theorem cachedPrefix_eq (n : Nat) (a : Table) :
    unpackTable (cachedPrefix n a) = runPrefix 0 n (unpackTable a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cachedPrefix,cachedRound_eq,runPrefix,Nat.zero_add,ih]

end PheroHash.Security.PH256CachedPrefix
