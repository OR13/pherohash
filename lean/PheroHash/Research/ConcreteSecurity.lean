import PheroHash.Research.BalancedTree
import PheroHash.Security.PH256WorkModel

/-! The concrete classical security target is a work/success ratio,
not an absolute guarantee against every program. A single program
is fixed before the public key is sampled. The transfer below is
arithmetically exact, but the cost model and the lattice hardness
bound are explicit premises, not consequences of Lean verification. -/
namespace PheroHash.Research.ConcreteSecurity
set_option exponentiation.threshold 1024
open ParameterizedSIS ParameterizedGames ParameterizedRing BalancedTree
open PheroHash.Security.PH256WorkModel

abbrev PairProgram (Program Key : Type) := WorkModel Program Key (List UInt8 × List UInt8)

def budgetedPair (M : PairProgram Program Key) (program : Program) (T : Nat)
    (A : Key) : Option (List UInt8 × List UInt8) :=
  (M.eval program A).bind fun (pair,cost) =>
    if cost.total ≤ T then some pair else none

/-- Account for the complete additional reduction cost (description,
preparation, execution and output) via an externally justified bound E.
This is an abstract resource meter, not a bit-level implementation. -/
def ringLiftModel (p : Params n k q) (hn : n > 0) (hm : k*1024 = r*n)
    (M : PairProgram Program (PolyKey r n q)) (E : Nat) :
    WorkModel Program (PolyKey r n q) (ZVec (k*1024)) :=
  ⟨fun program A => (M.eval program A).bind fun (pair,cost) =>
    (liftBalancedPair (expand A hn p.qpos hm) p pair.1 pair.2).map
      (fun z => (z,cost.combine ⟨0,0,E,0⟩))⟩

def budgetedRelation (M : WorkModel Program Key (ZVec m)) (program : Program) (T : Nat)
    (A : Key) : Option (ZVec m) :=
  (M.eval program A).bind fun (z,cost) =>
    if cost.total ≤ T then some z else none

theorem budgeted_ring_transfer (p : Params n k q) (hn : n > 0)
    (hm : k*1024 = r*n) (M : PairProgram Program (PolyKey r n q))
    (program : Program) (T E : Nat) :
    (keys r n q).countP (balancedRingWin p hn hm (budgetedPair M program T)) ≤
    (keys r n q).countP (ringWin hn hm (budgetedRelation (ringLiftModel p hn hm M E) program (T+E))) := by
  apply PheroHash.Security.PH256Cut.countP_mono _ _ _
  intro A _ hw
  classical
  cases he : M.eval program A with
  | none => simp [budgetedPair,balancedRingWin,he] at hw
  | some result =>
    rcases result with ⟨⟨a,b⟩,cost⟩
    by_cases hc : cost.total ≤ T
    · have hb := hw
      simp [budgetedPair,balancedRingWin,he,hc] at hb
      obtain ⟨z,hz,hrel⟩ := liftBalancedPair_complete (expand A hn p.qpos hm) p a b hb.1 hb.2
      have hr : ringRelation A hn hm z := (expansion_relation A hn p.qpos hm z).mp hrel
      have hbudget : (cost.combine ⟨0,0,E,0⟩).total ≤ T+E := by
        rw [Usage.combine_total]
        simpa [Usage.total] using Nat.add_le_add_right hc E
      simp [budgetedRelation,ringLiftModel,ringWin,he,hz,hbudget,hr]
    · simp [budgetedPair,balancedRingWin,he,hc] at hw

/-- For any finite candidate family of size K, a concrete lattice
assumption of lambda+1 work bits with reduction overhead at most T
implies lambda bits for this hash adversary at work budget T. The
premise is on the exact reduced adversary and actual charged total
resource convention; it is not supplied by an asymptotic theorem. -/
theorem work_success_transfer (lambda T E K hashWins relationWins : Nat)
    (hcount : hashWins ≤ relationWins) (hoverhead : E ≤ T)
    (hardness : 2^(lambda+1) * relationWins ≤ (T+E)*K) :
    2^lambda * hashWins ≤ T*K := by
  have h1 := Nat.mul_le_mul_left (2^(lambda+1)) hcount
  have h2 : (T+E)*K ≤ (2*T)*K := Nat.mul_le_mul_right K (by omega)
  have h3 := Nat.le_trans (Nat.le_trans h1 hardness) h2
  rw [Nat.pow_succ] at h3
  have h4 : 2*(2^lambda*hashWins) ≤ 2*(T*K) := by
    rw [show 2*(2^lambda*hashWins) = 2^lambda*2*hashWins by ac_rfl,
        show 2*(T*K) = 2*T*K by ac_rfl]
    exact h3
  omega

/-- Conditional 256-bit classical work/success bound for the
balanced Ring-SIS candidate. The premises explicitly include the
257-bit structured lattice hardness bound for the lifted program
at T+E and an overhead allowance E <= T. -/
theorem ring_256_conditional (p : Params n k q) (hn : n > 0)
    (hm : k*1024 = r*n) (M : PairProgram Program (PolyKey r n q))
    (program : Program) (T E : Nat) (hoverhead : E ≤ T)
    (hardness : 2^257 * (keys r n q).countP
      (ringWin hn hm (budgetedRelation (ringLiftModel p hn hm M E) program (T+E))) ≤
      (T+E)*(keys r n q).length) :
    2^256 * (keys r n q).countP (balancedRingWin p hn hm (budgetedPair M program T)) ≤
      T*(keys r n q).length :=
  work_success_transfer 256 T E _ _ _
    (budgeted_ring_transfer p hn hm M program T E) hoverhead hardness

/-! Computational overhead of the constructive reduction. These
units count top-encoding tree node visits (including nested root
computations) and comparisons, not machine instructions. The cost of
each visit and comparison and other framing/output work must be
bounded in the same concrete convention as the lattice assumption. -/
open HashTree

def meteredExtract [DecidableEq Block] (enc : Encoding α D Block) (C : Block → D) :
    Tree α → Tree α → Option (Block × Block) × Nat
  | .leaf a,u =>
    let x := enc.leaf a
    let y := top enc C u
    (if x = y then none else some (x,y), 2 + countNodes u)
  | .branch l r,.leaf a =>
    let x := enc.branch (root enc C l) (root enc C r)
    let y := enc.leaf a
    (if x = y then none else some (x,y), 3 + countNodes l + countNodes r)
  | .branch l r,.branch u v =>
    let x := enc.branch (root enc C l) (root enc C r)
    let y := enc.branch (root enc C u) (root enc C v)
    let base := 3 + countNodes l + countNodes r + countNodes u + countNodes v
    if x = y then
      let left := meteredExtract enc C l u
      match left.1 with
      | some pair => (some pair,base+left.2)
      | none =>
        let right := meteredExtract enc C r v
        (right.1,base+left.2+right.2)
    else (some (x,y),base)

theorem meter_result [DecidableEq Block] (enc : Encoding α D Block) (C : Block → D)
    (t u : Tree α) : (meteredExtract enc C t u).1 = extract enc C t u := by
  induction t generalizing u with
  | leaf a => simp [meteredExtract,extract]
  | branch l r ihl ihr =>
    cases u with
    | leaf a => simp [meteredExtract,extract]
    | branch u v =>
      simp only [meteredExtract,extract]
      split
      · rw [← ihl u,← ihr v]
        cases (meteredExtract enc C l u).1 <;> simp
      · rfl

/-- Each descent level charges at most both input tree sizes plus
one comparison per visited pair. The size of a paired forest of
subtrees cannot increase. -/
def meterWorst : Tree α → Tree α → Nat
  | .leaf _, u => 2+countNodes u
  | .branch l r,.leaf _ => 3+countNodes l+countNodes r
  | .branch l r,.branch u v => 3+countNodes l+countNodes r+countNodes u+countNodes v+
    meterWorst l u + meterWorst r v

theorem meter_le_worst [DecidableEq Block] (enc : Encoding α D Block) (C : Block → D)
    (t u : Tree α) : (meteredExtract enc C t u).2 ≤ meterWorst t u := by
  induction t generalizing u with
  | leaf a => simp [meteredExtract,meterWorst]
  | branch l r ihl ihr =>
    cases u with
    | leaf a => simp [meteredExtract,meterWorst]
    | branch u v =>
      simp only [meteredExtract,meterWorst]
      split
      · have hl := ihl u
        have hr := ihr v
        cases (meteredExtract enc C l u).1 <;> simp only <;> omega
      · omega

theorem countNodes_pos (t : Tree α) : 0 < countNodes t := by cases t <;> simp [countNodes] <;> omega

theorem meter_depth (t u : Tree α) :
    meterWorst t u ≤ (height t + 1) * (countNodes t + countNodes u + countNodes t) := by
  induction t generalizing u with
  | leaf a => simp [meterWorst,countNodes,height]; omega
  | branch l r ihl ihr =>
    cases u with
    | leaf a =>
      simp only [meterWorst,height,countNodes]
      rw [show 1+max (height l) (height r)+1 = max (height l) (height r)+2 by omega,Nat.add_mul]
      omega
    | branch u v =>
      let h := max (height l) (height r)+1
      have hl : height l + 1 ≤ h := by unfold h; omega
      have hr : height r + 1 ≤ h := by unfold h; omega
      have hleft := Nat.le_trans (ihl u) (Nat.mul_le_mul_right (countNodes l+countNodes u+countNodes l) hl)
      have hright := Nat.le_trans (ihr v) (Nat.mul_le_mul_right (countNodes r+countNodes v+countNodes r) hr)
      simp only [meterWorst,countNodes,height]
      rw [show 1+max (height l) (height r)+1 = h+1 by unfold h; omega]
      change _ ≤ (h+1)*(1+countNodes l+countNodes r+(1+countNodes u+countNodes v)+(1+countNodes l+countNodes r))
      rw [Nat.add_mul,Nat.one_mul]
      simp only [Nat.mul_add] at hleft hright ⊢
      omega

theorem metered_bound [DecidableEq Block] (enc : Encoding α D Block) (C : Block → D)
    (t u : Tree α) :
    (meteredExtract enc C t u).2 ≤ (height t + 1) * (countNodes t + countNodes u + countNodes t) :=
  Nat.le_trans (meter_le_worst enc C t u) (meter_depth t u)

/-- Balanced input framing suppresses repeated-root extraction overhead:
for at most 2^d framed blocks in either message, the abstract meter
cost is at most (d+1)*6*2^d. The bound also covers unequal lengths. -/
theorem balanced_meter_bound [DecidableEq Block] (enc : Encoding (Option α) D Block)
    (C : Block → D) (xs ys : List α) (d : Nat)
    (hx : xs.length ≤ 2^d) (hy : ys.length ≤ 2^d) :
    (meteredExtract enc C (balanced xs) (balanced ys)).2 ≤ (d+1)*(6*2^d) := by
  have hp : 1 ≤ 2^d := Nat.one_le_pow d 2 (by decide)
  have h1 := balanced_count xs
  have h2 := balanced_count ys
  have h3 : countNodes (balanced xs) ≤ 2*2^d := by omega
  have h4 : countNodes (balanced ys) ≤ 2*2^d := by omega
  refine Nat.le_trans (metered_bound enc C _ _) ?_
  exact Nat.mul_le_mul (by have := balanced_height xs d hx; omega) (by omega)

end PheroHash.Research.ConcreteSecurity
