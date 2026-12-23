import PheroHash.General.Grid
import PheroHash.General.KappaGraphTable

/-! An exact finite certificate of injectivity of React on the 16-bit
ring, without a native evaluation axiom. Equal outputs induce a closed
walk on paired four-symbol windows. Every edge increases a component
rank or stays in the same rank. Every same-rank non-diagonal edge
advances phase modulo six. A closed walk of length 16 cannot do that. -/
namespace PheroHash.General.KappaGraph

abbrev Symbol := Fin 4
abbrev Node := Fin 256

def symbol (a b : Bool) : Symbol := ⟨(if a then 1 else 0)+(if b then 2 else 0), by
  cases a <;> cases b <;> decide⟩
def low (a : Symbol) : Bool := a.val%2 == 1
def high (a : Symbol) : Bool := a.val/2 == 1
theorem low_symbol (a b) : low (symbol a b) = a := by cases a <;> cases b <;> rfl
theorem high_symbol (a b) : high (symbol a b) = b := by cases a <;> cases b <;> rfl

def pack4 (a b c d : Symbol) : Node :=
  ⟨a.val+4*b.val+16*c.val+64*d.val,by omega⟩
def digit (n : Node) (i : Nat) : Symbol := Fin.ofNat 4 (n.val/4^i)
theorem digits (a b c d : Symbol) :
    digit (pack4 a b c d) 0 = a ∧ digit (pack4 a b c d) 1 = b ∧
    digit (pack4 a b c d) 2 = c ∧ digit (pack4 a b c d) 3 = d := by
  revert a b c d
  decide +kernel

def k5 (a b c d e : Bool) := a ^^ (!b && c) ^^ (!b && !d && e)
def allowed (n : Node) (t : Symbol) : Bool :=
  k5 (low (digit n 0)) (low (digit n 1)) (low (digit n 2)) (low (digit n 3)) (low t) ==
  k5 (high (digit n 0)) (high (digit n 1)) (high (digit n 2)) (high (digit n 3)) (high t)
def next (n : Node) (t : Symbol) : Node := pack4 (digit n 1) (digit n 2) (digit n 3) t
def diagonal (n : Node) : Bool :=
  (low (digit n 0) == high (digit n 0)) &&
  (low (digit n 1) == high (digit n 1)) &&
  (low (digit n 2) == high (digit n 2)) &&
  (low (digit n 3) == high (digit n 3))
def rank (n : Node) : Nat := ranks[n.val]!
def phase (n : Node) : Nat := phases[n.val]!

/-- The 1024 possible local edges check the entire certificate.
The generated tables do not have to be trusted. -/
theorem edge_certificate (n : Node) (t : Symbol) :
    allowed n t = true →
    rank n ≤ rank (next n t) ∧
    (rank n = rank (next n t) →
      diagonal n = diagonal (next n t) ∧
      (diagonal n = false → phase (next n t) = (phase n+1)%6)) := by
  revert n t
  decide +kernel

def symAt (u v : Fin 16 → Bool) (i : Nat) : Symbol :=
  symbol (u (Fin.ofNat 16 i)) (v (Fin.ofNat 16 i))
def nodeAt (u v : Fin 16 → Bool) (i : Nat) : Node :=
  pack4 (symAt u v i) (symAt u v (i+1)) (symAt u v (i+2)) (symAt u v (i+3))

theorem next_node (u v : Fin 16 → Bool) (i : Nat) :
    next (nodeAt u v i) (symAt u v (i+4)) = nodeAt u v (i+1) := by
  unfold next nodeAt
  have h := digits (symAt u v i) (symAt u v (i+1)) (symAt u v (i+2)) (symAt u v (i+3))
  rw [h.2.1,h.2.2.1,h.2.2.2]

theorem wrap_add (i k : Nat) :
    Fin.ofNat 16 ((Fin.ofNat 16 i).val+k) = Fin.ofNat 16 (i+k) := by
  apply Fin.ext
  simp [Fin.val_ofNat,Nat.add_mod]

theorem allowed_node (u v : Fin 16 → Bool) (h : kappa u = kappa v) (i : Nat) :
    allowed (nodeAt u v i) (symAt u v (i+4)) = true := by
  unfold allowed nodeAt
  have hd := digits (symAt u v i) (symAt u v (i+1)) (symAt u v (i+2)) (symAt u v (i+3))
  rw [hd.1,hd.2.1,hd.2.2.1,hd.2.2.2]
  simp only [symAt,low_symbol,high_symbol,beq_iff_eq,k5]
  have he := congrFun h (Fin.ofNat 16 i)
  have h0 : Fin.ofNat 16 (Fin.ofNat 16 i).val = Fin.ofNat 16 i := by
    apply Fin.ext
    simp [Fin.val_ofNat]
  simpa only [kappa,wrap_add,Nat.add_zero,h0] using he

theorem node_period (u v : Fin 16 → Bool) (i : Nat) :
    nodeAt u v (i+16) = nodeAt u v i := by
  have hp (k : Nat) : symAt u v (i+16+k) = symAt u v (i+k) := by
    unfold symAt
    have he : Fin.ofNat 16 (i+16+k) = Fin.ofNat 16 (i+k) := by
      apply Fin.ext
      simp [Fin.val_ofNat]
      omega
    rw [he]
  unfold nodeAt
  rw [show symAt u v (i+16) = symAt u v i from hp 0,hp 1,hp 2,hp 3]

theorem kappa16_injective (u v : Fin 16 → Bool) (h : kappa u = kappa v) : u = v := by
  funext j
  let n := fun k => nodeAt u v (j.val+k)
  have step (k : Nat) := edge_certificate (n k) (symAt u v (j.val+k+4))
    (allowed_node u v h (j.val+k))
  have hn : ∀ k, next (n k) (symAt u v (j.val+k+4)) = n (k+1) := by
    intro k
    exact next_node u v (j.val+k)
  have mono : ∀ k, rank (n k) ≤ rank (n (k+1)) := by
    intro k
    simpa only [hn] using (step k).1
  have interval : ∀ a b : Nat, a ≤ b → rank (n a) ≤ rank (n b) := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero hab
      subst a
      exact Nat.le_refl _
    | succ b ih =>
      by_cases e : a = b+1
      · simp [e]
      · exact Nat.le_trans (ih (by omega)) (mono b)
  have closed : n 16 = n 0 := node_period u v j.val
  have same (k : Nat) (hk : k < 16) : rank (n k) = rank (n (k+1)) := by
    have a := interval 0 k (by omega)
    have b := interval (k+1) 16 (by omega)
    rw [closed] at b
    exact Nat.le_antisymm (mono k) (Nat.le_trans b a)
  have hdiag (k : Nat) (hk : k < 16) : diagonal (n k) = diagonal (n (k+1)) := by
    have e := step k
    rw [hn] at e
    exact (e.2 (same k hk)).1
  have diag_eq (k : Nat) (hk : k ≤ 16) : diagonal (n k) = diagonal (n 0) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hdiag k (by omega)).symm.trans (ih (by omega))
  have hd : diagonal (n 0) = true := by
    cases e : diagonal (n 0)
    · have ph (k : Nat) (hk : k ≤ 16) : phase (n k) = (phase (n 0)+k)%6 := by
        induction k with
        | zero =>
          -- The closed walk's last edge implies that the initial phase lies in 0..5.
          have ee := step 15
          rw [hn,closed] at ee
          have hm := (ee.2 (by simpa only [closed] using same 15 (by decide))).2
            ((diag_eq 15 (by decide)).trans e)
          omega
        | succ k ih =>
          have ee := step k
          rw [hn] at ee
          rw [(ee.2 (same k (by omega))).2 ((diag_eq k (by omega)).trans e),ih (by omega)]
          omega
      have eh := ph 16 (by decide)
      rw [closed] at eh
      omega
    · rfl
  unfold n nodeAt diagonal at hd
  have hh := digits (symAt u v (j.val+0)) (symAt u v (j.val+0+1))
    (symAt u v (j.val+0+2)) (symAt u v (j.val+0+3))
  rw [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2] at hd
  simp only [Bool.and_eq_true,beq_iff_eq,symAt,low_symbol,high_symbol,Nat.add_zero] at hd
  simpa using hd.1.1.1

end PheroHash.General.KappaGraph
