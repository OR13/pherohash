import PheroHash.Security.PH256Hunt

/-!
# PH-256 actual multi-round differential traces

A trace specifies the true input, React output, and all Hunt gate
differences in each round. Every base state following the full trace
belongs to each of its single-layer events after a bijective prefix.
Consequently the actual full-trace population is bounded by every
single-layer population. This does not multiply conditional
probabilities or bound the sum over endpoint traces.
-/
namespace PheroHash.Security.PH256Trace
open PheroHash.General
open PheroHash.Security.LocalCounts
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Hunt

def runPrefix (r : Nat) : Nat → S → S
  | 0, s => s
  | n+1, s => PheroHash.General.round PheroHash.General.PH256.design (r+n) (runPrefix r n s)

theorem prefix_injective (r n : Nat) (s t : S) (h : runPrefix r n s = runPrefix r n t) : s = t := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    exact PheroHash.General.round_injective _ 3 PheroHash.General.PH256.valid _ _ _ h

theorem injective_enumeration (f : S → S) (h : ∀ x y, f x = f y → x = y) :
    (stateInputs.map f).Perm stateInputs := by
  have hn : (stateInputs.map f).Nodup := List.Pairwise.map _
    (fun a b e hh => e (h a b hh)) stateInputs_nodup
  apply (List.perm_ext_iff_of_nodup hn stateInputs_nodup).2
  intro y
  constructor
  · intro _
    exact stateInputs_complete y
  · intro _
    apply Classical.byContradiction
    intro he
    have hnd : (y :: stateInputs.map f).Nodup := List.nodup_cons.mpr ⟨he,hn⟩
    have hs : (y :: stateInputs.map f) ⊆ stateInputs := fun x _ => stateInputs_complete x
    have hlen := hnd.length_le_of_subset hs
    rw [List.length_cons, List.length_map] at hlen
    omega

theorem prefix_enum (r n : Nat) :
    (stateInputs.map (runPrefix r n)).Perm stateInputs :=
  injective_enumeration (runPrefix r n) (prefix_injective r n)

theorem react_prefix_enum (r n : Nat) :
    (stateInputs.map (PheroHash.General.react ∘ runPrefix r n)).Perm stateInputs := by
  apply injective_enumeration
  intro s t h
  apply prefix_injective r n
  exact PheroHash.General.react_injective PheroHash.General.PH256.kappa16_injective _ _ h

structure RoundObservation where
  a : S
  b : S
  z : GateTrace

def observation (r n : Nat) (d s : S) : RoundObservation :=
  let x := runPrefix r n s
  let y := runPrefix r n (sxor s d)
  let a := sxor y x
  let b := sxor (PheroHash.General.react y) (PheroHash.General.react x)
  ⟨a,b,gateDelta (PheroHash.General.react x) b⟩

def trace (r n : Nat) (d s : S) : Fin n → RoundObservation :=
  fun i => observation r i.val d s

noncomputable def traceCount (r n : Nat) (d w : S) : Nat := by
  classical
  exact stateInputs.countP (fun s => decide (trace r n d s = trace r n d w))

theorem trace_realized_positive (r n : Nat) (d w : S) :
    0 < traceCount r n d w := by
  classical
  unfold traceCount
  exact List.countP_pos_iff.mpr ⟨w, stateInputs_complete w, by simp⟩

theorem observation_hunt_realizes (r n : Nat) (d s : S) :
    realizes (PheroHash.General.react (runPrefix r n s)) (observation r n d s).b
      (observation r n d s).z := by
  intro j p
  rfl

/-- Complete realized trace count is bounded by the population of any
    one of its actual React or Hunt events, with the same denominator. -/
theorem trace_local_counts (r n : Nat) (d w : S) (i : Fin n) :
    traceCount r n d w ≤ PH256React.reactCount (observation r i.val d w).a
      (observation r i.val d w).b ∧
    traceCount r n d w ≤ huntTraceCount (observation r i.val d w).b
      (observation r i.val d w).z := by
  classical
  constructor
  · unfold traceCount PH256React.reactCount
    let a := (observation r i.val d w).a
    let b := (observation r i.val d w).b
    let p : S → Bool := fun s =>
      decide (sxor (PheroHash.General.react (sxor s a)) (PheroHash.General.react s) = b)
    change _ ≤ stateInputs.countP p
    rw [← (prefix_enum r i.val).countP_eq p, List.countP_map]
    refine count_mono stateInputs _ _ ?_
    intro s h
    have hobs := congrFun (decide_eq_true_eq.mp h) i
    have ha : (observation r i.val d s).a = a := congrArg RoundObservation.a hobs
    have hb : (observation r i.val d s).b = b := congrArg RoundObservation.b hobs
    have hy : runPrefix r i.val (sxor s d) = sxor (runPrefix r i.val s) a :=
      sxor_recover _ _ _ ha
    apply decide_eq_true_eq.mpr
    change sxor (PheroHash.General.react (sxor (runPrefix r i.val s) a))
      (PheroHash.General.react (runPrefix r i.val s)) = b
    rw [← hy]
    exact hb
  · unfold traceCount huntTraceCount
    let b := (observation r i.val d w).b
    let z := (observation r i.val d w).z
    let p : S → Bool := fun s => decide (realizes s b z)
    change _ ≤ stateInputs.countP p
    rw [← (react_prefix_enum r i.val).countP_eq p, List.countP_map]
    refine count_mono stateInputs _ _ ?_
    intro s h
    have hobs := congrFun (decide_eq_true_eq.mp h) i
    have hb : (observation r i.val d s).b = b := congrArg RoundObservation.b hobs
    have hz : (observation r i.val d s).z = z := congrArg RoundObservation.z hobs
    apply decide_eq_true_eq.mpr
    change realizes (PheroHash.General.react (runPrefix r i.val s)) b z
    rw [← hb, ← hz]
    exact observation_hunt_realizes r i.val d s

def activeReact (a : S) : Nat := (List.ofFn fun i : Fin 64 => active (cellView a i)).countP id

/-- Probability bounds on a specific realized trace of arbitrary
    length. Each exponent applies separately, not in a sum. -/
theorem trace_local_probability_bounds (r n : Nat) (d w : S) (i : Fin n) :
    traceCount r n d w * 2^(2*activeReact (observation r i.val d w).a) ≤ 2^1024 ∧
    traceCount r n d w * 2^huntCost (observation r i.val d w).b
      (observation r i.val d w).z ≤ 2^1024 := by
  obtain ⟨hr,hh⟩ := trace_local_counts r n d w i
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_right _ hr)
      (react_quarter_normalized (observation r i.val d w).a (observation r i.val d w).b)
  · have e := realized_hunt_probability _ _ _ (observation_hunt_realizes r i.val d w)
    exact Nat.le_trans (Nat.mul_le_mul_right _ hh) (Nat.le_of_eq e)


/-- No realized fixed-permutation trail can be assigned an actual
    probability smaller than one over the 1024-bit state space. -/
theorem no_uniform_weight_bound (r n w : Nat) (d s : S) (hw : 1024 < w) :
    ¬ (traceCount r n d s * 2^w ≤ 2^1024) := by
  intro h
  have pos := trace_realized_positive r n d s
  have hle := Nat.le_mul_of_pos_left (2^w) pos
  have hlt := Nat.pow_lt_pow_right (a := 2) (by decide) hw
  omega

end PheroHash.Security.PH256Trace
