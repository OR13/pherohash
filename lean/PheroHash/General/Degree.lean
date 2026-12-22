import PheroHash.General.Invertible

/-!
# PheroHash at any size: an upper bound on the degree

The degree rules of `PheroHash.Degree`, for any side `n`, any number of
chemicals `c` and any design. Degree is defined by derivatives, as
there: `DegLe d F` says every derivative of `F` in `d + 1` directions is
zero, so `F` sums to zero over any `d + 1` directions (`zero_sum`).

`rows_round` is the rule: if the rows of `F` have degrees at most `ds`,
the rows of one round after `F` have degrees at most `roundDeg D ds`.
The rule is the same for every size; the numbers it gives depend on the
design (which rows the hunts and the leak combine), so they are computed
for each design (`PheroHash.General.PH32` for PH-32.unconfirmed).
-/

namespace PheroHash.General

variable {n c : Nat}

/-- Equalities of rows that hold bit by bit. -/
macro "rowcases" : tactic => `(tactic| (funext p; simp only [xr, an, nt, zr]; bv_decide))

/-! ## Degree, by derivatives -/

def xorS (S A : GState n c) : GState n c := fun i => xr (S i) (A i)

/-- The derivative of `F` in direction `a`. -/
def der (a : GState n c) (F : GState n c → Row n) (x : GState n c) : Row n :=
  xr (F x) (F (xorS x a))

def DegLe : Nat → (GState n c → Row n) → Prop
  | 0, F => ∀ x y, F x = F y
  | d + 1, F => ∀ a, DegLe d (der a F)

theorem der_const (F : GState n c → Row n) (h : DegLe 0 F) (a : GState n c) :
    der a F = fun _ => zr := by
  funext x
  simp only [der]
  rw [h (xorS x a) x, xr_self]

theorem zero_deg : ∀ d, DegLe d (fun _ : GState n c => (zr : Row n)) := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
    intro a
    have z : der a (fun _ : GState n c => (zr : Row n)) = fun _ => zr := by
      funext x; simp only [der]; rw [xr_self]
    rw [z]; exact ih

theorem const (k : Row n) : ∀ d, DegLe d (fun _ : GState n c => k) := by
  intro d
  cases d with
  | zero => intro _ _; rfl
  | succ d =>
    intro a
    have z : der a (fun _ : GState n c => k) = fun _ => zr := by
      funext x; simp only [der]; rw [xr_self]
    rw [z]; exact zero_deg d

theorem succ : ∀ (d : Nat) (F : GState n c → Row n), DegLe d F → DegLe (d + 1) F := by
  intro d
  induction d with
  | zero =>
    intro F h a
    rw [der_const F h a]
    intro _ _; rfl
  | succ d ih =>
    intro F h a
    exact ih _ (h a)

theorem mono (d m : Nat) (F : GState n c → Row n) (h : DegLe d F) (hm : d ≤ m) : DegLe m F := by
  induction m with
  | zero =>
    have e : d = 0 := by omega
    subst e; exact h
  | succ m ih =>
    by_cases q : d = m + 1
    · subst q; exact h
    · exact succ _ _ (ih (by omega))

theorem xor : ∀ (d : Nat) (F G : GState n c → Row n), DegLe d F → DegLe d G →
    DegLe d (fun x => xr (F x) (G x)) := by
  intro d
  induction d with
  | zero =>
    intro F G hF hG x y
    simp only
    rw [hF x y, hG x y]
  | succ d ih =>
    intro F G hF hG a
    have e : der a (fun x => xr (F x) (G x)) = fun x => xr (der a F x) (der a G x) := by
      funext x
      simp only [der]
      generalize F x = u; generalize F (xorS x a) = v
      generalize G x = w; generalize G (xorS x a) = z
      rowcases
    rw [e]
    exact ih _ _ (hF a) (hG a)

/-- A map that respects XOR keeps the degree. -/
theorem lin (M : Row n → Row n) (hM : ∀ u v, M (xr u v) = xr (M u) (M v)) :
    ∀ (d : Nat) (F : GState n c → Row n), DegLe d F → DegLe d (fun x => M (F x)) := by
  intro d
  induction d with
  | zero =>
    intro F hF x y
    simp only
    rw [hF x y]
  | succ d ih =>
    intro F hF a
    have e : der a (fun x => M (F x)) = fun x => M (der a F x) := by
      funext x
      simp only [der]
      rw [hM]
    rw [e]
    exact ih _ (hF a)

theorem not : ∀ (d : Nat) (F : GState n c → Row n), DegLe d F → DegLe d (fun x => nt (F x)) := by
  intro d
  cases d with
  | zero =>
    intro F hF x y
    simp only
    rw [hF x y]
  | succ d =>
    intro F hF a
    have e : der a (fun x => nt (F x)) = der a F := by
      funext x
      simp only [der]
      generalize F x = u; generalize F (xorS x a) = v
      rowcases
    rw [e]
    exact hF a

theorem zero_fun (F : GState n c → Row n) (h : ∀ x, F x = zr) (m : Nat) : DegLe m F := by
  have e : F = fun _ => zr := funext h
  rw [e]
  exact zero_deg m

/-- **The degree of a product is at most the sum of the degrees.** -/
theorem and : ∀ (m d e : Nat) (F G : GState n c → Row n), DegLe d F → DegLe e G → d + e ≤ m →
    DegLe m (fun x => an (F x) (G x)) := by
  intro m
  induction m with
  | zero =>
    intro d e F G hF hG hm
    have e1 : d = 0 := by omega
    have e2 : e = 0 := by omega
    subst e1; subst e2
    intro x y
    simp only
    rw [hF x y, hG x y]
  | succ m ih =>
    intro d e F G hF hG hm a
    have id : der a (fun x => an (F x) (G x)) = fun x =>
        xr (xr (an (der a F x) (G x)) (an (F x) (der a G x))) (an (der a F x) (der a G x)) := by
      funext x
      simp only [der]
      generalize F x = u; generalize F (xorS x a) = v
      generalize G x = w; generalize G (xorS x a) = z
      rowcases
    rw [id]
    have zl : ∀ u : Row n, an zr u = zr := fun u => by rowcases
    have zr' : ∀ u : Row n, an u zr = zr := fun u => by rowcases
    have t1 : DegLe m (fun x => an (der a F x) (G x)) := by
      cases d with
      | zero => apply zero_fun; intro x; rw [der_const F hF a]; exact zl _
      | succ d' => exact ih d' e _ _ (hF a) hG (by omega)
    have t2 : DegLe m (fun x => an (F x) (der a G x)) := by
      cases e with
      | zero => apply zero_fun; intro x; rw [der_const G hG a]; exact zr' _
      | succ e' => exact ih d e' _ _ hF (hG a) (by omega)
    have t3 : DegLe m (fun x => an (der a F x) (der a G x)) := by
      cases d with
      | zero => apply zero_fun; intro x; rw [der_const F hF a]; exact zl _
      | succ d' =>
        cases e with
        | zero => apply zero_fun; intro x; rw [der_const G hG a]; exact zr' _
        | succ e' => exact ih d' e' _ _ (hF a) (hG a) (by omega)
    exact xor m _ _ (xor m _ _ t1 t2) t3

/-! ## Zero sums -/

/-- The points `x ⊕ (a sum of some of the directions)`. -/
def span : List (GState n c) → GState n c → List (GState n c)
  | [], x => [x]
  | a :: as, x => span as x ++ span as (xorS x a)

/-- The XOR of `F` over a list of points. -/
def psum (F : GState n c → Row n) : List (GState n c) → Row n
  | [] => zr
  | p :: l => xr (F p) (psum F l)

theorem psum_append (F : GState n c → Row n) (l m : List (GState n c)) :
    psum F (l ++ m) = xr (psum F l) (psum F m) := by
  induction l with
  | nil => simp only [List.nil_append, psum]; rowcases
  | cons p l ih =>
    simp only [List.cons_append, psum, ih]
    generalize F p = u; generalize psum F l = v; generalize psum F m = w
    rowcases

theorem xor_swap (x a b : GState n c) : xorS (xorS x b) a = xorS (xorS x a) b := by
  funext i; simp only [xorS]
  generalize x i = u; generalize a i = v; generalize b i = w
  rowcases

theorem span_shift (as : List (GState n c)) : ∀ (x a : GState n c),
    span as (xorS x a) = (span as x).map (fun p => xorS p a) := by
  induction as with
  | nil => intro x a; rfl
  | cons b as ih =>
    intro x a
    simp only [span, List.map_append]
    rw [ih x a, ← xor_swap x a b, ih (xorS x b) a]

theorem psum_map (F : GState n c → Row n) (a : GState n c) (l : List (GState n c)) :
    psum F (l.map fun p => xorS p a) = psum (fun p => F (xorS p a)) l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, psum, ih]

theorem psum_der (F : GState n c → Row n) (a : GState n c) (l : List (GState n c)) :
    xr (psum F l) (psum (fun p => F (xorS p a)) l) = psum (der a F) l := by
  induction l with
  | nil => simp only [psum]; rowcases
  | cons p l ih =>
    simp only [psum, der, ← ih]
    generalize F p = u; generalize F (xorS p a) = v
    generalize psum F l = w; generalize psum (fun p => F (xorS p a)) l = z
    rowcases

/-- **A function of degree at most `d` sums to zero over any `d + 1`
directions**, from any starting point. -/
theorem zero_sum : ∀ (d : Nat) (F : GState n c → Row n) (as : List (GState n c)) (x : GState n c),
    DegLe d F → as.length = d + 1 → psum F (span as x) = zr := by
  intro d
  induction d with
  | zero =>
    intro F as x h hl
    match as, hl with
    | [a], _ =>
      simp only [span, List.cons_append, List.nil_append, psum]
      rw [h (xorS x a) x]
      generalize F x = u
      rowcases
  | succ d ih =>
    intro F as x h hl
    match as, hl with
    | a :: as, hl =>
      simp only [span]
      rw [psum_append, span_shift, psum_map, psum_der]
      exact ih _ as x (h a) (by simpa using hl)

/-! ## The degrees of the rows through a round -/

variable [NeZero c]

/-- Row `i` of `F` has degree at most the `i`-th entry of `ds`. -/
def Rows (ds : List Nat) (F : GState n c → GState n c) : Prop :=
  ∀ i, i < c → DegLe (ds.getD i 0) (fun x => row (F x) i)

/-- The list `ds` with entry `k` replaced by `v`. -/
def upd (ds : List Nat) (k v : Nat) : List Nat :=
  (List.range c).map fun i => if i = k then v else ds.getD i 0

omit [NeZero c] in
theorem getD_tab (f : Nat → Nat) (i : Nat) (hi : i < c) :
    ((List.range c).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem ofNat_mod (i : Nat) : Fin.ofNat c (i % c) = Fin.ofNat c i :=
  Fin.ext (by simp only [Fin.val_ofNat, Nat.mod_mod])

theorem row_mod (S : GState n c) (i : Nat) : row S i = row S (i % c) := by
  simp only [row, ofNat_mod]

theorem ofNat_eq_iff (i k : Nat) (hi : i < c) : Fin.ofNat c i = Fin.ofNat c k ↔ i = k % c := by
  constructor
  · intro e
    have v := congrArg Fin.val e
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hi] at v
    exact v
  · intro e; rw [e, ofNat_mod]

/-- The inputs themselves: every row has degree at most 1. -/
theorem rows_id : Rows ((List.range c).map fun _ => 1) (fun x : GState n c => x) := by
  intro i hi
  rw [getD_tab _ i hi]
  intro a x y
  simp only [der, row, xorS]
  generalize x (Fin.ofNat c i) = u; generalize y (Fin.ofNat c i) = v
  generalize a (Fin.ofNat c i) = w
  rowcases

theorem getD_lt (ds : List Nat) (F : GState n c → GState n c) (h : Rows ds F) (j : Nat) :
    DegLe (ds.getD (j % c) 0) (fun x => row (F x) j) := by
  have e : (fun x => row (F x) j) = fun x => row (F x) (j % c) := by
    funext x; exact row_mod _ _
  rw [e]
  exact h _ (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne c)))

theorem rows_set (ds : List Nat) (F : GState n c → GState n c) (G : GState n c → Row n) (k v : Nat)
    (h : Rows ds F) (hG : DegLe v G) :
    Rows (upd (c := c) ds (k % c) v) (fun x => setRow (F x) k (G x)) := by
  intro i hi
  simp only [upd, getD_tab _ i hi]
  by_cases q : i = k % c
  · rw [ite_eq_left q]
    have e : (fun x => row (setRow (F x) k (G x)) i) = G := by
      funext x
      rw [row_setRow, ite_eq_left ((ofNat_eq_iff i k hi).mpr q)]
    rw [e]; exact hG
  · rw [ite_eq_right q]
    have e : (fun x => row (setRow (F x) k (G x)) i) = fun x => row (F x) i := by
      funext x
      rw [row_setRow, ite_eq_right (fun c' => q ((ofNat_eq_iff i k hi).mp c'))]
    rw [e]; exact h i hi

omit [NeZero c] in
theorem rows_fold {β : Type} (step : β → GState n c → GState n c) (dstep : List Nat → β → List Nat)
    (Rs : List Nat → (GState n c → GState n c) → Prop)
    (h1 : ∀ b ds F, Rs ds F → Rs (dstep ds b) (fun x => step b (F x))) :
    ∀ (l : List β) (ds : List Nat) (F : GState n c → GState n c), Rs ds F →
      Rs (l.foldl dstep ds) (fun x => l.foldl (fun s b => step b s) (F x)) := by
  intro l
  induction l with
  | nil => intro ds F h; exact h
  | cons b l ih =>
    intro ds F h
    simp only [List.foldl_cons]
    exact ih _ _ (h1 b ds F h)

/-! ### React -/

/-- Degrees after React. -/
def reactDeg (ds : List Nat) : List Nat :=
  (List.range c).map fun i =>
    max (ds.getD i 0) (max (ds.getD ((i + 1) % c) 0 + ds.getD ((i + 2) % c) 0)
      (ds.getD ((i + 1) % c) 0 + ds.getD ((i + 3) % c) 0 + ds.getD ((i + 4) % c) 0))

theorem ofNat_val_add (i k : Nat) :
    Fin.ofNat c ((Fin.ofNat c i).val + k) = Fin.ofNat c (i + k) :=
  Fin.ext (by simp only [Fin.val_ofNat, Nat.mod_add_mod])

theorem ofNat_val (i : Nat) : Fin.ofNat c (Fin.ofNat c i).val = Fin.ofNat c i :=
  Fin.ext (by simp only [Fin.val_ofNat, Nat.mod_mod])

theorem row_react (S : GState n c) (i : Nat) :
    row (react S) i = xr (xr (row S i) (an (nt (row S (i + 1))) (row S (i + 2))))
      (an (an (nt (row S (i + 1))) (nt (row S (i + 3)))) (row S (i + 4))) := by
  funext p
  simp only [row, react, kappa, cellOf, ofNat_val_add, Nat.add_zero, ofNat_val, xr, an, nt]

theorem rows_react (ds : List Nat) (F : GState n c → GState n c) (h : Rows ds F) :
    Rows (reactDeg (c := c) ds) (fun x => react (F x)) := by
  intro i hi
  simp only [reactDeg, getD_tab _ i hi]
  have e : (fun x => row (react (F x)) i) = fun x =>
      xr (xr (row (F x) i) (an (nt (row (F x) (i + 1))) (row (F x) (i + 2))))
        (an (an (nt (row (F x) (i + 1))) (nt (row (F x) (i + 3)))) (row (F x) (i + 4))) := by
    funext x; exact row_react _ i
  rw [e]
  have h0 := h i hi
  have h1 := getD_lt ds F h (i + 1)
  have h2 := getD_lt ds F h (i + 2)
  have h3 := getD_lt ds F h (i + 3)
  have h4 := getD_lt ds F h (i + 4)
  generalize ds.getD i 0 = A at *
  generalize ds.getD ((i + 1) % c) 0 = B at *
  generalize ds.getD ((i + 2) % c) 0 = C at *
  generalize ds.getD ((i + 3) % c) 0 = D at *
  generalize ds.getD ((i + 4) % c) 0 = E at *
  apply xor
  · apply xor
    · exact mono _ _ _ h0 (by omega)
    · exact and _ B C _ _ (not _ _ h1) h2 (by omega)
  · apply and _ (B + D) E _ _ _ h4 (by omega)
    exact and _ B D _ _ (not _ _ h1) (not _ _ h3) (Nat.le_refl _)

/-! ### Hunt, leak, spread, constants -/

/-- Degrees after one hunt. -/
def huntDeg (ds : List Nat) (h : Hunt n) : List Nat :=
  upd (c := c) ds (h.prey % c)
    (max (ds.getD (h.prey % c) 0) (ds.getD (h.pred % c) 0 + ds.getD (h.other % c) 0))

theorem rows_hunt1 (b : Hunt n) (ds : List Nat) (F : GState n c → GState n c) (h : Rows ds F) :
    Rows (huntDeg (c := c) ds b) (fun x => huntStep (F x) b) := by
  simp only [huntDeg, huntStep]
  apply rows_set _ _ _ _ _ h
  apply xor
  · exact mono _ _ _ (getD_lt ds F h b.prey) (Nat.le_max_left _ _)
  · apply and _ (ds.getD (b.pred % c) 0) (ds.getD (b.other % c) 0) _ _ _ _ (Nat.le_max_right _ _)
    · exact lin (shift b.pm) (fun u v => shift_xr _ _ _) _ _ (getD_lt ds F h b.pred)
    · exact not _ _ (lin (shift b.om) (fun u v => shift_xr _ _ _) _ _ (getD_lt ds F h b.other))

def huntsDeg (D : Design n c) (ds : List Nat) : List Nat := D.hunts.foldl (huntDeg (c := c)) ds

theorem rows_hunt (D : Design n c) (ds : List Nat) (F : GState n c → GState n c) (h : Rows ds F) :
    Rows (huntsDeg D ds) (fun x => hunt D (F x)) :=
  rows_fold (fun b s => huntStep s b) (huntDeg (c := c)) Rows rows_hunt1 D.hunts ds F h

theorem moved_xr (ms : List (Cell n)) (u v : Row n) :
    moved ms (xr u v) = xr (moved ms u) (moved ms v) := by
  simp only [moved, shift_xr]; exact xsum_xr _ _ _

/-- Degrees after one step of Leak: row `k` leaks into row `k + jump`. -/
def leakDeg (D : Design n c) (ds : List Nat) (k : Nat) : List Nat :=
  upd (c := c) ds ((k + D.jump) % c) (max (ds.getD ((k + D.jump) % c) 0) (ds.getD (k % c) 0))

def leaksDeg (D : Design n c) (ds : List Nat) : List Nat := (List.range c).foldl (leakDeg D) ds

theorem rows_leak (D : Design n c) (r : Nat) (ds : List Nat) (F : GState n c → GState n c)
    (h : Rows ds F) : Rows (leaksDeg D ds) (fun x => leakStep D r (F x)) := by
  apply rows_fold (fun k S => setRow S (k + D.jump)
      (xr (row S (k + D.jump)) (moved (D.leak r k) (row S k)))) (leakDeg D) Rows _ (List.range c) ds F h
  intro k ds F h
  simp only [leakDeg]
  apply rows_set _ _ _ _ _ h
  apply xor
  · exact mono _ _ _ (getD_lt ds F h (k + D.jump)) (Nat.le_max_left _ _)
  · exact mono _ _ _ (lin (moved (D.leak r k)) (moved_xr _) _ _ (getD_lt ds F h k))
      (Nat.le_max_right _ _)

/-- Spread XORs a row with shifted copies of itself: the degree stays. -/
def spreadDeg (ds : List Nat) (i : Nat) : List Nat := upd (c := c) ds (i % c) (ds.getD (i % c) 0)

def spreadsDeg (ds : List Nat) : List Nat := (List.range c).foldl (spreadDeg (c := c)) ds

theorem rows_spread (D : Design n c) (r : Nat) (ds : List Nat) (F : GState n c → GState n c)
    (h : Rows ds F) : Rows (spreadsDeg (c := c) ds) (fun x => spreadStep D r (F x)) := by
  apply rows_fold (fun i S => setRow S i (spreadRow (D.spread r i) (row S i)))
    (spreadDeg (c := c)) Rows _ (List.range c) ds F h
  intro i ds F h
  simp only [spreadDeg]
  apply rows_set _ _ _ _ _ h
  exact lin (spreadRow (D.spread r i))
    (fun u v => by simp only [spreadRow, moved_xr]; generalize moved _ u = a; generalize moved _ v = b; rowcases)
    _ _ (getD_lt ds F h i)

theorem rows_const (D : Design n c) (r : Nat) (ds : List Nat) (F : GState n c → GState n c)
    (h : Rows ds F) : Rows ds (fun x => addConstant D r (F x)) := by
  intro i hi
  have e : (fun x => row (addConstant D r (F x)) i) = fun x =>
      xr ((fun _ => D.rc r (Fin.ofNat c i).val) x) (row (F x) i) := by
    funext x; simp only [row, addConstant]; exact xr_comm _ _
  rw [e]
  exact xor _ _ _ (const _ _) (h i hi)

/-- Degrees after one round. -/
def roundDeg (D : Design n c) (ds : List Nat) : List Nat :=
  spreadsDeg (c := c) (leaksDeg D (huntsDeg D (reactDeg (c := c) ds)))

/-- **One round multiplies the degrees by rule**, for any size, any
design and every round `r`. -/
theorem rows_round (D : Design n c) (r : Nat) (ds : List Nat) (F : GState n c → GState n c)
    (h : Rows ds F) : Rows (roundDeg D ds) (fun x => round D r (F x)) :=
  rows_const D r _ _ (rows_spread D r _ _ (rows_leak D r _ _ (rows_hunt D _ _ (rows_react _ _ h))))

end PheroHash.General
