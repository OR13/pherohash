import PheroHash.General.Grid

/-!
# PheroHash at any size: every step is invertible

For any side `n`, any number of chemicals `c` and any design:

* Hunt is injective when no hunt's prey is its own predator or other
  row (`hunt_injective`);
* Leak is injective when the jump is not a multiple of `c`
  (`leakStep_injective`);
* Spread is injective when `n` is a power of two and every row has an
  even number of moves: applying a row of spread `n` times gives the row
  back (`spreadRow_iter`), so `n - 1` applications undo it;
* adding a constant is injective;
* React is injective when κ is injective on the `c` chemicals of one
  cell (`react_injective`). This one fact is not proven for every `c`
  here: it is checked for each `c` that is used.

So under these conditions every round, and the permutation, is
injective (`permute_injective`), hence a bijection of the finite state.

The spread argument: on a row, spread is `f ↦ f + Σ shift(g, f)`. Shifts
commute and XOR is addition modulo 2, so squaring this map doubles every
move and the cross terms cancel in pairs (`spreadRow_twice`). After
`log₂ n` squarings every move is a multiple of `n`, which is no move at
all, and the sum of an even number of copies of `f` is zero.
-/

namespace PheroHash.General

variable {n c : Nat}

/-! ## Algebra of rows -/

theorem xr_assoc (f g h : Row n) : xr (xr f g) h = xr f (xr g h) := by
  funext p; simp only [xr]; cases f p <;> cases g p <;> cases h p <;> rfl

theorem xr_comm (f g : Row n) : xr f g = xr g f := by
  funext p; simp only [xr]; cases f p <;> cases g p <;> rfl

theorem xr_self (f : Row n) : xr f f = zr := by
  funext p; simp only [xr, zr]; cases f p <;> rfl

theorem xr_zr (f : Row n) : xr f zr = f := by
  funext p; simp only [xr, zr]; cases f p <;> rfl

theorem xr_cancel (f g : Row n) : xr (xr f g) g = f := by
  rw [xr_assoc, xr_self, xr_zr]

theorem fin_add_comm (a b : Fin n) : a + b = b + a :=
  Fin.ext (by simp only [Fin.val_add, Nat.add_comm])

theorem fin_add_assoc (a b d : Fin n) : a + b + d = a + (b + d) := by
  apply Fin.ext
  simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem cadd_comm (p g : Cell n) : cadd p g = cadd g p := by
  simp only [cadd, fin_add_comm p.1, fin_add_comm p.2]

theorem cadd_assoc (p g h : Cell n) : cadd (cadd p g) h = cadd p (cadd g h) := by
  simp only [cadd, fin_add_assoc]

theorem shift_shift (g h : Cell n) (f : Row n) : shift g (shift h f) = shift (cadd g h) f := by
  funext p; simp only [shift, cadd_assoc]

theorem shift_xr (g : Cell n) (f f' : Row n) : shift g (xr f f') = xr (shift g f) (shift g f') :=
  rfl

/-- A move by a multiple of `n` in both directions is no move. -/
theorem shift_of_zero (z : Cell n) (h1 : z.1.val = 0) (h2 : z.2.val = 0) (f : Row n) :
    shift z f = f := by
  funext p
  have e : cadd p z = p := by
    apply Prod.ext <;> apply Fin.ext <;> simp only [cadd, Fin.val_add, h1, h2, Nat.add_zero]
    · exact Nat.mod_eq_of_lt p.1.isLt
    · exact Nat.mod_eq_of_lt p.2.isLt
  simp only [shift, e]

theorem xsum_xr {α : Type} (l : List α) (A B : α → Row n) :
    xsum l (fun x => xr (A x) (B x)) = xr (xsum l A) (xsum l B) := by
  induction l with
  | nil => funext p; rfl
  | cons a t ih =>
    show xr (xr (A a) (B a)) (xsum t fun x => xr (A x) (B x)) =
      xr (xr (A a) (xsum t A)) (xr (B a) (xsum t B))
    rw [ih]
    generalize A a = u; generalize B a = v
    generalize xsum t A = X; generalize xsum t B = Y
    funext p; simp only [xr]; cases u p <;> cases v p <;> cases X p <;> cases Y p <;> rfl

theorem shift_xsum {α : Type} (g : Cell n) (l : List α) (F : α → Row n) :
    shift g (xsum l F) = xsum l (fun x => shift g (F x)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show shift g (xr (F a) (xsum t F)) = xr (shift g (F a)) (xsum t fun x => shift g (F x))
    rw [shift_xr, ih]

theorem xsum_map {α β : Type} (l : List α) (φ : α → β) (F : β → Row n) :
    xsum (l.map φ) F = xsum l (fun x => F (φ x)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show xr (F (φ a)) (xsum (t.map φ) F) = xr (F (φ a)) (xsum t fun x => F (φ x))
    rw [ih]

theorem xsum_congr {α : Type} (l : List α) (F G : α → Row n) (h : ∀ x, F x = G x) :
    xsum l F = xsum l G := by
  have e : F = G := funext h
  rw [e]

/-- An even number of copies of `f` sums to zero, an odd number to `f`. -/
theorem xsum_const {α : Type} (l : List α) (f : Row n) :
    xsum l (fun _ => f) = if l.length % 2 = 0 then zr else f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show xr f (xsum t fun _ => f) = _
    rw [ih]
    simp only [List.length_cons]
    by_cases h : t.length % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (by omega), xr_zr]
    · rw [ite_eq_right h, ite_eq_left (by omega), xr_self]

/-- The cross terms of a square cancel in pairs. -/
theorem diag (F : Cell n → Row n) : ∀ M : List (Cell n),
    xsum M (fun g => xsum M (fun h => F (cadd g h))) = xsum M (fun g => F (cadd g g)) := by
  intro M
  induction M with
  | nil => rfl
  | cons a t ih =>
    have e1 : xsum (a :: t) (fun g => xsum (a :: t) (fun h => F (cadd g h)))
        = xr (xr (F (cadd a a)) (xsum t (fun h => F (cadd a h))))
             (xr (xsum t (fun g => F (cadd g a)))
                 (xsum t (fun g => xsum t (fun h => F (cadd g h))))) := by
      show xr (xr (F (cadd a a)) (xsum t (fun h => F (cadd a h))))
              (xsum t (fun g => xr (F (cadd g a)) (xsum t (fun h => F (cadd g h))))) = _
      rw [xsum_xr]
    have e2 : xsum t (fun g => F (cadd g a)) = xsum t (fun h => F (cadd a h)) :=
      xsum_congr _ _ _ (fun g => by rw [cadd_comm])
    rw [e1, e2, ih]
    show _ = xr (F (cadd a a)) (xsum t (fun g => F (cadd g g)))
    generalize xsum t (fun h => F (cadd a h)) = X
    generalize xsum t (fun g => F (cadd g g)) = Y
    generalize F (cadd a a) = Z
    funext p; simp only [xr]; cases Z p <;> cases X p <;> cases Y p <;> rfl

/-! ## Spread: `n` applications give the row back -/

/-- `f` applied `m` times. -/
def iter {α : Type} : Nat → (α → α) → α → α
  | 0, _, x => x
  | m + 1, f, x => f (iter m f x)

theorem iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iter (a + b) f x = iter a f (iter b f x) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; show f (iter (a + b) f x) = f (iter a f (iter b f x)); rw [ih]

def dbl (g : Cell n) : Cell n := cadd g g

/-- A move doubled `j` times. -/
def dblN : Nat → Cell n → Cell n
  | 0, g => g
  | j + 1, g => dbl (dblN j g)

theorem double_mod (j v : Nat) : (2 ^ j * v % n + 2 ^ j * v % n) % n = 2 ^ (j + 1) * v % n := by
  rw [← Nat.add_mod, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_two]

theorem dblN_val (g : Cell n) : ∀ j, (dblN j g).1.val = 2 ^ j * g.1.val % n ∧
    (dblN j g).2.val = 2 ^ j * g.2.val % n := by
  intro j
  induction j with
  | zero => simp only [dblN, Nat.pow_zero, Nat.one_mul]; exact ⟨(Nat.mod_eq_of_lt g.1.isLt).symm, (Nat.mod_eq_of_lt g.2.isLt).symm⟩
  | succ j ih =>
    simp only [dblN, dbl, cadd, Fin.val_add, ih.1, ih.2]
    exact ⟨double_mod j _, double_mod j _⟩

theorem spreadRow_eq (ms : List (Cell n)) (f : Row n) :
    spreadRow ms f = xr f (xsum ms (fun g => shift g f)) := rfl

/-- **Squaring a row of spread doubles its moves.** -/
theorem spreadRow_twice (ms : List (Cell n)) (f : Row n) :
    spreadRow ms (spreadRow ms f) = spreadRow (ms.map dbl) f := by
  simp only [spreadRow_eq]
  rw [xsum_congr ms (fun g => shift g (xr f (xsum ms fun g => shift g f)))
      (fun g => xr (shift g f) (shift g (xsum ms fun g => shift g f))) (fun g => shift_xr _ _ _),
    xsum_xr]
  rw [xsum_congr ms (fun g => shift g (xsum ms fun g => shift g f))
      (fun g => xsum ms (fun h => shift (cadd g h) f))
      (fun g => by rw [shift_xsum]; exact xsum_congr _ _ _ (fun h => shift_shift _ _ _)),
    diag (fun g => shift g f), xsum_map]
  generalize xsum ms (fun g => shift g f) = A
  show xr (xr f A) (xr A (xsum ms fun g => shift (dbl g) f)) = xr f (xsum ms fun g => shift (dbl g) f)
  rw [← xr_assoc, xr_cancel]

theorem map_dblN_zero (ms : List (Cell n)) : ms.map (dblN 0) = ms := by
  induction ms with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, ih]; rfl

theorem spreadRow_pow (ms : List (Cell n)) : ∀ (j : Nat) (f : Row n),
    iter (2 ^ j) (spreadRow ms) f = spreadRow (ms.map (dblN j)) f := by
  intro j
  induction j with
  | zero => intro f; rw [map_dblN_zero]; rfl
  | succ j ih =>
    intro f
    rw [Nat.pow_succ, Nat.mul_two, iter_add, ih, ih, spreadRow_twice, List.map_map]
    rfl

/-- **On an `n` by `n` torus with `n = 2^k`, a row of spread with an even
number of moves, applied `n` times, gives the row back.** -/
theorem spreadRow_iter (k : Nat) (hn : n = 2 ^ k) (ms : List (Cell n)) (hm : ms.length % 2 = 0)
    (f : Row n) : iter n (spreadRow ms) f = f := by
  subst hn
  rw [spreadRow_pow, spreadRow_eq, xsum_map]
  rw [xsum_congr ms (fun g => shift (dblN k g) f) (fun _ => f)]
  · rw [xsum_const, ite_eq_left hm, xr_zr]
  · intro g
    apply shift_of_zero
    · rw [(dblN_val g k).1, Nat.mul_mod_right]
    · rw [(dblN_val g k).2, Nat.mul_mod_right]

/-- The inverse of a row of spread: `n - 1` more applications. -/
def spreadRowInv (ms : List (Cell n)) (f : Row n) : Row n := iter (n - 1) (spreadRow ms) f

theorem spreadRowInv_left (k : Nat) (hn : n = 2 ^ k) (ms : List (Cell n))
    (hm : ms.length % 2 = 0) (f : Row n) : spreadRowInv ms (spreadRow ms f) = f := by
  have p : n - 1 + 1 = n := by rw [hn]; have := Nat.one_le_two_pow (n := k); omega
  have e2 : iter (n - 1) (spreadRow ms) (iter 1 (spreadRow ms) f) = iter n (spreadRow ms) f := by
    rw [← iter_add, p]
  exact e2.trans (spreadRow_iter k hn ms hm f)

theorem spreadRowInv_right (k : Nat) (hn : n = 2 ^ k) (ms : List (Cell n))
    (hm : ms.length % 2 = 0) (f : Row n) : spreadRow ms (spreadRowInv ms f) = f := by
  have p : 1 + (n - 1) = n := by rw [hn]; have := Nat.one_le_two_pow (n := k); omega
  have e2 : iter 1 (spreadRow ms) (iter (n - 1) (spreadRow ms) f) = iter n (spreadRow ms) f := by
    rw [← iter_add, p]
  exact e2.trans (spreadRow_iter k hn ms hm f)

theorem spreadRow_injective (k : Nat) (hn : n = 2 ^ k) (ms : List (Cell n))
    (hm : ms.length % 2 = 0) (f f' : Row n) (h : spreadRow ms f = spreadRow ms f') : f = f' := by
  rw [← spreadRowInv_left k hn ms hm f, h, spreadRowInv_left k hn ms hm f']

/-! ## Rows of the state -/

variable [NeZero c]

theorem row_setRow (S : GState n c) (i j : Nat) (f : Row n) :
    row (setRow S i f) j = if Fin.ofNat c j = Fin.ofNat c i then f else row S j := rfl

theorem setRow_setRow (S : GState n c) (i : Nat) (f f' : Row n) :
    setRow (setRow S i f) i f' = setRow S i f' := by
  funext j; simp only [setRow]; by_cases h : j = Fin.ofNat c i <;> simp [h]

theorem setRow_row (S : GState n c) (i : Nat) : setRow S i (row S i) = S := by
  funext j; simp only [setRow, row]; by_cases h : j = Fin.ofNat c i <;> simp [h]

omit [NeZero c] in
theorem foldl_injective {α : Type} (f : GState n c → α → GState n c) (l : List α)
    (h : ∀ a, a ∈ l → ∀ s t, f s a = f t a → s = t) :
    ∀ s t, l.foldl f s = l.foldl f t → s = t := by
  induction l with
  | nil => intro s t e; exact e
  | cons a l ih =>
    intro s t e
    simp only [List.foldl_cons] at e
    exact h a List.mem_cons_self _ _
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ _ e)

/-- A step `S[p] ^= G(S)`, where `G` does not read row `p`, is its own
inverse. -/
theorem xorStep_involution (p : Nat) (G : GState n c → Row n)
    (hG : ∀ S w, G (setRow S p w) = G S) (S : GState n c) :
    setRow (setRow S p (xr (row S p) (G S))) p
      (xr (row (setRow S p (xr (row S p) (G S))) p) (G (setRow S p (xr (row S p) (G S))))) = S := by
  rw [hG, row_setRow, ite_eq_left rfl, xr_cancel, setRow_setRow, setRow_row]

theorem xorStep_injective (p : Nat) (G : GState n c → Row n)
    (hG : ∀ S w, G (setRow S p w) = G S) (S T : GState n c)
    (h : setRow S p (xr (row S p) (G S)) = setRow T p (xr (row T p) (G T))) : S = T := by
  rw [← xorStep_involution p G hG S, ← xorStep_involution p G hG T, h]

theorem mapRow_injective (i : Nat) (L : Row n → Row n) (hL : ∀ f g, L f = L g → f = g)
    (S T : GState n c) (h : setRow S i (L (row S i)) = setRow T i (L (row T i))) : S = T := by
  have hi : row S i = row T i := by
    apply hL
    have k := congrFun h (Fin.ofNat c i)
    simpa [setRow] using k
  funext j
  by_cases q : j = Fin.ofNat c i
  · subst q; exact hi
  · have k := congrFun h j
    simpa [setRow, q] using k

/-! ## Each step is injective -/

/-- **React is injective** if κ is injective on one cell. -/
theorem react_injective (hk : ∀ u v : Fin c → Bool, kappa u = kappa v → u = v)
    (S T : GState n c) (h : react S = react T) : S = T := by
  funext i p
  have e : kappa (cellOf S p) = kappa (cellOf T p) := by
    funext j; exact congrFun (congrFun h j) p
  exact congrFun (hk _ _ e) i

/-- No hunt's prey is its own predator or other row. -/
def HuntsOK (D : Design n c) : Prop :=
  ∀ h, h ∈ D.hunts → Fin.ofNat c h.pred ≠ Fin.ofNat c h.prey ∧ Fin.ofNat c h.other ≠ Fin.ofNat c h.prey

theorem hunt_injective (D : Design n c) (hD : HuntsOK D) (S T : GState n c)
    (e : hunt D S = hunt D T) : S = T := by
  apply foldl_injective huntStep D.hunts _ S T e
  intro h hm s t q
  have k := hD h hm
  exact xorStep_injective h.prey
    (fun S => an (shift h.pm (row S h.pred)) (nt (shift h.om (row S h.other))))
    (by intro S w; simp only [row_setRow, ite_eq_right k.1, ite_eq_right k.2]) s t q

theorem ofNat_add_ne (k j : Nat) (hk : k < c) (hj : j % c ≠ 0) :
    Fin.ofNat c (k + j) ≠ Fin.ofNat c k := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  intro e
  have v := congrArg Fin.val e
  simp only [Fin.val_ofNat] at v
  rw [Nat.add_mod, Nat.mod_eq_of_lt hk] at v
  have hm : j % c < c := Nat.mod_lt _ hc
  by_cases q : k + j % c < c
  · rw [Nat.mod_eq_of_lt q] at v; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at v; omega

/-- **Leak is injective** if the jump is not a multiple of `c`. -/
theorem leakStep_injective (D : Design n c) (hj : D.jump % c ≠ 0) (r : Nat) (S T : GState n c)
    (e : leakStep D r S = leakStep D r T) : S = T := by
  unfold leakStep at e
  apply foldl_injective _ (List.range c) _ S T e
  intro k hk s t q
  have hk : k < c := List.mem_range.mp hk
  exact xorStep_injective (k + D.jump) (fun S => moved (D.leak r k) (row S k))
    (by intro S w; simp only [row_setRow, ite_eq_right (ofNat_add_ne k D.jump hk hj).symm]) s t q

/-- Every row of spread has an even number of moves. -/
def SpreadOK (D : Design n c) : Prop := ∀ r i, (D.spread r i).length % 2 = 0

/-- **Spread is injective** on an `n` by `n` torus with `n = 2^k`. -/
theorem spreadStep_injective (D : Design n c) (k : Nat) (hn : n = 2 ^ k) (hD : SpreadOK D)
    (r : Nat) (S T : GState n c) (e : spreadStep D r S = spreadStep D r T) : S = T := by
  unfold spreadStep at e
  apply foldl_injective _ (List.range c) _ S T e
  intro i _ s t q
  exact mapRow_injective i (spreadRow (D.spread r i))
    (spreadRow_injective k hn _ (hD r i)) s t q

omit [NeZero c] in
theorem addConstant_injective (D : Design n c) (r : Nat) (S T : GState n c)
    (e : addConstant D r S = addConstant D r T) : S = T := by
  funext i
  have k := congrFun e i
  simp only [addConstant] at k
  rw [← xr_cancel (S i) (D.rc r i.val), k, xr_cancel]

/-- The conditions under which every step is invertible. -/
structure Valid (D : Design n c) (k : Nat) : Prop where
  side : n = 2 ^ k
  kappa : ∀ u v : Fin c → Bool, kappa u = kappa v → u = v
  hunts : HuntsOK D
  jump : D.jump % c ≠ 0
  spread : SpreadOK D

theorem round_injective (D : Design n c) (k : Nat) (hD : Valid D k) (r : Nat) (S T : GState n c)
    (e : round D r S = round D r T) : S = T :=
  react_injective hD.kappa _ _ (hunt_injective D hD.hunts _ _
    (leakStep_injective D hD.jump r _ _ (spreadStep_injective D k hD.side hD.spread r _ _
      (addConstant_injective D r _ _ e))))

/-- **The permutation is injective**, for any number of rounds, on any
torus of side `2^k` with any number of chemicals, for every valid design. -/
theorem permute_injective (D : Design n c) (k : Nat) (hD : Valid D k) (rounds : Nat)
    (S T : GState n c) (e : permute D rounds S = permute D rounds T) : S = T := by
  unfold permute at e
  exact foldl_injective _ _ (fun r _ => round_injective D k hD r) S T e

end PheroHash.General
