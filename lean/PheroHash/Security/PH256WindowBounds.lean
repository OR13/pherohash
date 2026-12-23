import PheroHash.Security.PH256WindowWitness

/-!
# Additive lower bounds from independently checked short windows.

Model charges are additive except for the omitted Hunt at each cut.
Nonzero differences remain nonzero through the bijective permutation.
The results do not multiply probabilities or assert a security level.
-/
namespace PheroHash.Security.PH256WindowBounds
open PheroHash.Encoder
open PheroHash.Security.PH256Encoder
open PheroHash.Security.PH256WindowWitness
open PheroHash.Security.PH256Trace
open PheroHash.Security.PH256React
open PheroHash.Security.PH256Hunt
open PheroHash.Security.PH256Model

theorem linearTail_phase (s : Sym) (r t : Nat) (h : r % 4 = t % 4) :
    linearTail s r = linearTail s t := by
  have hl : D.leak r = D.leak t := by
    funext k
    simp only [PheroHash.General.PH256.design, PheroHash.General.PH256.drifted,h]
  have hs : D.spread r = D.spread t := by
    funext k
    simp only [PheroHash.General.PH256.design,PheroHash.General.PH256.drifted,h]
  simp only [linearTail,leakProgram,spreadProgram,hl,hs]

theorem forward_phase (s : Sym) (r t : Nat) (cost : Array Lit) (h : r % 4 = t % 4) :
    PH256Encoder.symForward s r cost = PH256Encoder.symForward s t cost := by
  unfold PH256Encoder.symForward
  funext f
  dsimp only
  rw [linearTail_phase _ r t h]

theorem nextStep_phase (r t : Nat) (act cost : Array Lit) (h : r % 4 = t % 4) :
    nextStep r act cost = nextStep t act cost := by
  unfold nextStep
  funext f
  dsimp only
  rw [forward_phase _ r t _ h]

/-- The exact generated window depends only on the start phase, not on
the concrete round constants (which cancel in differences). -/
theorem window_phase (n r t : Nat) (first : Bool) (s : Sym) (cost : Array Lit)
    (f : Cnf) (h : r % 4 = t % 4) :
    (window r first s cost n).run f = (window t first s cost n).run f := by
  induction n generalizing r t first s cost f with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rw [window_one,window_one]
    | succ m =>
      rw [window_more,window_more]
      dsimp only
      rw [nextStep_phase r t _ _ h]
      generalize (PH256Encoder.cellOr s).run f = a
      generalize (nextStep t a.1 (cost ++ a.1 ++ a.1)).run (anchored first a.1 a.2) = nxt
      exact ih (r+1) (t+1) false nxt.1.1 nxt.1.2 nxt.2 (by omega)

theorem formula_phase (n r t w : Nat) (h : r % 4 = t % 4) :
    PH256Encoder.formula n r w = PH256Encoder.formula n t w := by
  unfold PH256Encoder.formula PH256Encoder.build
  rw [model_shape,model_shape]
  dsimp only
  generalize (freshN 1024).run ({} : Cnf) = a
  rw [window_phase _ _ _ _ _ _ _ h]

theorem check_phase (n r t w : Nat) (cert : String) (h : r % 4 = t % 4) :
    PH256Encoder.check n r w cert = PH256Encoder.check n t w cert := by
  unfold PH256Encoder.check
  rw [formula_phase _ _ _ _ h]

theorem runPrefix_add (r m n : Nat) (s : S) :
    runPrefix r (m+n) s = runPrefix (r+m) n (runPrefix r m s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change PheroHash.General.round PheroHash.General.PH256.design (r+(m+n)) (runPrefix r (m+n) s) =
      PheroHash.General.round PheroHash.General.PH256.design (r+m+n) (runPrefix (r+m) n (runPrefix r m s))
    rw [ih,Nat.add_assoc]

theorem sxor_eq_zero_right (s t : S) (h : sxor s t = fun _ _ => false) : s = t := by
  have e := sxor_recover s t (fun _ _ => false) h
  rw [e]
  funext j p
  simp [sxor]

theorem sxor_ne_left (s d : S) (hd : d ≠ fun _ _ => false) : sxor s d ≠ s := by
  intro h
  apply hd
  funext j p
  have e := congrFun (congrFun h j) p
  change (s j p ^^ d j p) = s j p at e
  cases hs : s j p <;> cases ht : d j p <;> simp_all

theorem observation_nonzero (r m : Nat) (d s : S) (hd : d ≠ fun _ _ => false) :
    (observation r m d s).a ≠ fun _ _ => false := by
  intro h
  change sxor (runPrefix r m (sxor s d)) (runPrefix r m s) = _ at h
  have e := prefix_injective r m _ _ (sxor_eq_zero_right _ _ h)
  exact sxor_ne_left s d hd e

/-- Rebasing a realized window on the states at a cut is exact. -/
theorem observation_shift (r m n : Nat) (d s : S) :
    observation r (m+n) d s =
      observation (r+m) n (observation r m d s).a (runPrefix r m s) := by
  have e : runPrefix r m (sxor s d) =
      sxor (runPrefix r m s) (observation r m d s).a :=
    sxor_recover _ _ _ rfl
  generalize ea : (observation r m d s).a = a at e ⊢
  unfold observation
  simp only [runPrefix_add]
  rw [e]

/-- Cutting after two rounds discards at most the nonnegative connecting
Hunt charge. All React charges are retained exactly once. -/
theorem traceCost_cut_two (n : Nat) (obs : Nat → RoundObservation) :
    traceCost 2 obs + traceCost n (fun i => obs (i+2)) ≤ traceCost (n+2) obs := by
  cases n with
  | zero => simp [traceCost]
  | succ n =>
    cases n with
    | zero => simp only [traceCost,Nat.zero_add,Nat.add_assoc,show (1:Nat)+1=2 by decide]; omega
    | succ n =>
      simp only [traceCost,Nat.zero_add,Nat.add_assoc,show (1:Nat)+1=2 by decide,show (1:Nat)+2=3 by decide]
      omega

/-- If each disjoint consecutive pair has weight at least w, their
combined model weight is at least the sum of those lower bounds. -/
theorem paired_weight_lower_bound (pairs w : Nat) (obs : Nat → RoundObservation)
    (h : ∀ j < pairs, w ≤ windowCost 2 (fun i => obs (2*j+i))) :
    pairs*w ≤ windowCost (2*pairs) obs := by
  rw [← traceCost_exact]
  induction pairs generalizing obs with
  | zero => simp [traceCost]
  | succ k ih =>
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero,Nat.zero_add] at h0
    rw [← traceCost_exact] at h0
    change w ≤ traceCost 2 obs at h0
    have ht : ∀ j < k, w ≤ windowCost 2 (fun i => obs (2*j+i+2)) := by
      intro j hj
      have e : (fun i => obs (2*j+i+2)) = (fun i => obs (2*(j+1)+i)) := by
        funext i
        congr 1
        omega
      rw [e]
      exact h (j+1) (by omega)
    have htail := ih (fun i => obs (i+2)) ht
    have hcut := traceCost_cut_two (2*k) obs
    rw [show 2*(k+1) = 2*k+2 by omega,Nat.add_mul,Nat.one_mul]
    omega

/-- For any actual pair of distinct input states, a checked certificate
for its start phase supplies a lower bound for each disjoint pair. -/
theorem realized_pair_bound (w r j : Nat) (cert : Fin 4 → String)
    (hc : ∀ phase : Fin 4, PH256Encoder.check 2 phase.val w (cert phase) = true)
    (hw : 0 < w) (d s : S) (hd : d ≠ fun _ _ => false) :
    w ≤ windowCost 2 (fun i => observation r (2*j+i) d s) := by
  let phase : Fin 4 := ⟨(r+2*j)%4,Nat.mod_lt _ (by decide)⟩
  have hp : PH256Encoder.check 2 (r+2*j) w (cert phase) = true := by
    rw [check_phase 2 (r+2*j) phase.val w (cert phase) (by dsimp [phase]; rw [Nat.mod_mod])]
    exact hc phase
  have h := actual_weight_lower_bound 2 (r+2*j) w (cert phase) hp hw
    (observation r (2*j) d s).a (runPrefix r (2*j) s)
    (observation_nonzero r (2*j) d s hd)
  have e : (fun i => observation r (2*j+i) d s) =
      (fun i => observation (r+2*j) i (observation r (2*j) d s).a (runPrefix r (2*j) s)) := by
    funext i
    exact observation_shift r (2*j) i d s
  rwa [e]

/-- Soundly checked two-round certificates give a lower bound on all
realized even-length windows, independent of round constants and
without any independence assumption about state differences. -/
theorem realized_paired_bound (pairs w r : Nat) (cert : Fin 4 → String)
    (hc : ∀ phase : Fin 4, PH256Encoder.check 2 phase.val w (cert phase) = true)
    (hw : 0 < w) (d s : S) (hd : d ≠ fun _ _ => false) :
    pairs*w ≤ windowCost (2*pairs) (fun i => observation r i d s) := by
  apply paired_weight_lower_bound pairs w
  intro j _
  exact realized_pair_bound w r j cert hc hw d s hd

/-- At the four independently checked thresholds of 8 the full
44-round realized model weight is at least 176. Certificates are explicit
inputs to the theorem; the bounded regression script regenerates and
checks them. This is not a differential probability exponent. -/
theorem realized_full44_bound (r : Nat) (cert : Fin 4 → String)
    (hc : ∀ phase : Fin 4, PH256Encoder.check 2 phase.val 8 (cert phase) = true)
    (d s : S) (hd : d ≠ fun _ _ => false) :
    176 ≤ windowCost 44 (fun i => observation r i d s) :=
  realized_paired_bound 22 8 r cert hc (by decide) d s hd

/-- Stronger threshold-9 certificates raise the bound to 22 times 9,
or 198 weight units, over the full 44 rounds. -/
theorem realized_full44_bound9 (r : Nat) (cert : Fin 4 → String)
    (hc : ∀ phase : Fin 4, PH256Encoder.check 2 phase.val 9 (cert phase) = true)
    (d s : S) (hd : d ≠ fun _ _ => false) :
    198 ≤ windowCost 44 (fun i => observation r i d s) :=
  realized_paired_bound 22 9 r cert hc (by decide) d s hd

/-- At threshold 10 the model lower bound is 220 weight units over
44 rounds, proved using four independently checked certificates. -/
theorem realized_full44_bound10 (r : Nat) (cert : Fin 4 → String)
    (hc : ∀ phase : Fin 4, PH256Encoder.check 2 phase.val 10 (cert phase) = true)
    (d s : S) (hd : d ≠ fun _ _ => false) :
    220 ≤ windowCost 44 (fun i => observation r i d s) :=
  realized_paired_bound 22 10 r cert hc (by decide) d s hd

/-- A short-window *sum* lower bound can imply a lower bound on at
least one local exponent. Only that exponent, not the sum, can be
transported directly to the population of an actual full trace. -/
theorem pair_weight_local_exponent (obs : Nat → RoundObservation) (w k : Nat)
    (hw : w ≤ windowCost 2 obs) (hk : 3*(k-1) < w) :
    k ≤ 2*activeReact (obs 0).a ∨
    k ≤ huntCost (obs 0).b (obs 0).z ∨
    k ≤ 2*activeReact (obs 1).a := by
  have he : windowCost 2 obs =
      2*activeReact (obs 0).a + huntCost (obs 0).b (obs 0).z + 2*activeReact (obs 1).a := by
    rw [← traceCost_exact]
    simp only [traceCost,Nat.zero_add]
  rw [he] at hw
  omega

/-- The population bound for one specified full trace from a certified
two-round lower bound. No assumption about independent rounds. This
does not bound the total population of traces with the same endpoint. -/
theorem certified_trace_population (n w k r : Nat) (cert : Fin 4 → String)
    (hc : ∀ phase : Fin 4, PH256Encoder.check 2 phase.val w (cert phase) = true)
    (hw : 0 < w) (hk : 3*(k-1) < w) (hn : 2 ≤ n)
    (d s : S) (hd : d ≠ fun _ _ => false) :
    traceCount r n d s * 2^k ≤ 2^1024 := by
  have hp := realized_pair_bound w r 0 cert hc hw d s hd
  simp only [Nat.mul_zero,Nat.zero_add] at hp
  have e := pair_weight_local_exponent (fun i => observation r i d s) w k hp hk
  have h0 := trace_local_probability_bounds r n d s ⟨0,by omega⟩
  have h1 := trace_local_probability_bounds r n d s ⟨1,by omega⟩
  rcases e with he | he | he
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)) h0.1
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)) h0.2
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)) h1.1

/-- The checked threshold of 8 gives at least one local
exponent of 3, hence a whole-trace population no larger than one
eighth of the state space. It is deliberately a weak but unconditional
count bound given the checked certificates, not a hull bound. -/
theorem certified_trace_eighth (n r : Nat) (cert : Fin 4 → String)
    (hc : ∀ phase : Fin 4, PH256Encoder.check 2 phase.val 8 (cert phase) = true)
    (hn : 2 ≤ n) (d s : S) (hd : d ≠ fun _ _ => false) :
    traceCount r n d s * 8 ≤ 2^1024 :=
  certified_trace_population n 8 3 r cert hc (by decide) (by decide) hn d s hd

/-- The threshold-10 certificates guarantee a local exponent of at
least four, hence a whole specified trace has population at most
one sixteenth of the state space. This is not an endpoint bound. -/
theorem certified_trace_sixteenth (n r : Nat) (cert : Fin 4 → String)
    (hc : ∀ phase : Fin 4, PH256Encoder.check 2 phase.val 10 (cert phase) = true)
    (hn : 2 ≤ n) (d s : S) (hd : d ≠ fun _ _ => false) :
    traceCount r n d s * 16 ≤ 2^1024 :=
  certified_trace_population n 10 4 r cert hc (by decide) (by decide) hn d s hd

end PheroHash.Security.PH256WindowBounds
