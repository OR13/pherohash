import PheroHash.General.Degree
import PheroHash.General.Sponge
import PheroHash.Dependence
import PheroHash.Sponge

/-!
# PH-32.unconfirmed is an instance of PheroHash at any size

`enc` reads PH-32.unconfirmed's state (`PheroHash.Spec`: eight 16-bit
rows, bit `x + 4 y` of row `i` is chemical `i` of cell `(x, y)`) as a
state of the size-independent model with `n = 4` and `c = 8`, and
`design` is PH-32.unconfirmed's design in that model. Proven here:

* `enc_permute`: `enc (permute s) = permute design 44 (enc s)`, round by
  round and step by step (`enc_round`). The size-independent model with
  this design *is* PH-32.unconfirmed.
* `valid`: the design meets the conditions under which every step is
  invertible (side `4 = 2^2`; κ injective on 8 chemicals, by `bv_decide`;
  no hunt's prey is its own predator or other row; jump 6 not a multiple
  of 8; two moves in every row of spread). So `permute_injective`
  follows from the size-independent theorem.
* `one_round`, `two_rounds`: the size-independent degree rules give 12
  and 108, the numbers `PheroHash.Degree` proves directly.
* `parts`, `message_collision`: the size-independent sponge theorem,
  applied to PH-32.unconfirmed's own sponge (rate 8 bytes, capacity rows
  4 to 7, domain byte `0x1F`).

Nothing in `PheroHash.Spec` or the existing proofs is changed; this file
only reads them.
-/

namespace PheroHash.General.PH32

open PheroHash.General

/-! ## Moves -/

/-- The body of `PheroHash.move`, with the two amounts as numbers. -/
def moveAB (w : PheroHash.Word) (a b : Nat) : PheroHash.Word :=
  let lo : PheroHash.Word := BitVec.ofNat 16 (0x1111 * (2 ^ (4 - a) - 1))
  let w := if a = 0 then w else ((w &&& lo) <<< a) ||| ((w &&& ~~~ lo) >>> (4 - a))
  w.rotateLeft (4 * b)

theorem move_eq (w : PheroHash.Word) (m : PheroHash.Move) :
    PheroHash.move w m = moveAB w (m.1 % 4).toNat (m.2 % 4).toNat := rfl

theorem lt4 (z : Int) : (z % 4).toNat < 4 := by omega

/-- `MOVE(w, (a, b))` puts at cell `(x, y)` what `w` holds at
`(x - a, y - b)`: checked for all 16 moves and 16 cells. -/
theorem moveAB_bit : ∀ a b x y : Nat, a < 4 → b < 4 → x < 4 → y < 4 → ∀ w : PheroHash.Word,
    (moveAB w a b).getLsbD (x + 4 * y) = w.getLsbD ((x + (4 - a)) % 4 + 4 * ((y + (4 - b)) % 4)) := by
  intro a b x y ha hb hx hy w
  have qa : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have qb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have qx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  have qy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
  rcases qa with rfl | rfl | rfl | rfl <;> rcases qb with rfl | rfl | rfl | rfl <;>
    rcases qx with rfl | rfl | rfl | rfl <;> rcases qy with rfl | rfl | rfl | rfl <;>
    (simp only [moveAB]; bv_decide)

/-- A move of the reference model as a shift: cell `p` reads `p - m`. -/
def toCell (m : PheroHash.Move) : Cell 4 :=
  (Fin.ofNat 4 (4 - (m.1 % 4).toNat), Fin.ofNat 4 (4 - (m.2 % 4).toNat))

/-! ## Reading a PH-32 state as a state of the model -/

def encW (w : PheroHash.Word) : Row 4 := fun p => w.getLsbD (p.1.val + 4 * p.2.val)

def enc (s : PheroHash.State) : GState 4 8 := fun i => encW (s.get i)

theorem idx_lt (p : Cell 4) : p.1.val + 4 * p.2.val < 16 := by
  have := p.1.isLt; have := p.2.isLt; omega

theorem encW_move (w : PheroHash.Word) (m : PheroHash.Move) :
    encW (PheroHash.move w m) = shift (toCell m) (encW w) := by
  funext p
  simp only [encW, shift, cadd, toCell, move_eq, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
  exact moveAB_bit _ _ _ _ (lt4 _) (lt4 _) p.1.isLt p.2.isLt w

theorem encW_xor (a b : PheroHash.Word) : encW (a ^^^ b) = xr (encW a) (encW b) := by
  funext p; simp [encW, xr]

theorem encW_and (a b : PheroHash.Word) : encW (a &&& b) = an (encW a) (encW b) := by
  funext p; simp [encW, an]

theorem encW_not (a : PheroHash.Word) : encW (~~~ a) = nt (encW a) := by
  funext p; simp [encW, nt, idx_lt p]

theorem encW_zero : encW 0 = zr := by
  funext p; simp [encW, zr]

theorem encW_injective (a b : PheroHash.Word) (h : encW a = encW b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have k := congrFun h (Fin.ofNat 4 (i % 4), Fin.ofNat 4 (i / 4))
  simp only [encW, Fin.val_ofNat] at k
  have e1 : i / 4 % 4 = i / 4 := Nat.mod_eq_of_lt (by omega)
  have e2 : i % 4 % 4 + 4 * (i / 4) = i := by rw [Nat.mod_mod]; omega
  rw [e1, e2] at k
  exact k

theorem enc_injective (s t : PheroHash.State) (h : enc s = enc t) : s = t :=
  PheroHash.ext_get s t (fun i => encW_injective _ _ (congrFun h i))

theorem get_ofNat (s : PheroHash.State) (i : Nat) : s.getD (i % 8) 0 = s.get (Fin.ofNat 8 i) := by
  simp [Vector.getD, Vector.get, Fin.ofNat, Nat.mod_lt]

theorem row_enc (s : PheroHash.State) (i : Nat) : row (enc s) i = encW (PheroHash.row s i) := by
  simp only [row, enc, PheroHash.row, get_ofNat]

theorem enc_get (s : PheroHash.State) (j : Fin 8) : enc s j = encW (PheroHash.row s j.val) := by
  have e : Fin.ofNat 8 j.val = j := Fin.ext (by simp)
  rw [← row_enc, row, e]

theorem enc_setRow (s : PheroHash.State) (i : Nat) (w : PheroHash.Word) :
    enc (PheroHash.setRow s i w) = setRow (enc s) i (encW w) := by
  funext j
  rw [enc_get, PheroHash.row_setRow]
  simp only [setRow]
  by_cases q : j = Fin.ofNat 8 i
  · subst q; simp [Fin.val_ofNat]
  · have q' : ¬ i % 8 = j.val % 8 := by
      intro e; apply q; apply Fin.ext
      simp only [Fin.val_ofNat]; rw [e, Nat.mod_eq_of_lt j.isLt]
    rw [ite_eq_right q', ite_eq_right q, enc_get]

/-! ## The design -/

def toHunt (h : PheroHash.Hunt) : Hunt 4 := ⟨h.prey, h.pred, toCell h.pm, h.other, toCell h.om⟩

/-- PH-32.unconfirmed's design in the size-independent model. -/
def design : Design 4 8 where
  hunts := PheroHash.hunts.map toHunt
  jump := PheroHash.jump
  leak := fun r k => (PheroHash.leak.getD k []).map fun m =>
    toCell (PheroHash.drifted m (PheroHash.leakDrift.getD k (0, 0)) r)
  spread := fun r i => (PheroHash.spread.getD i []).map fun m =>
    toCell (PheroHash.drifted m (PheroHash.spreadDrift.getD i (0, 0)) r)
  rc := fun r i => encW (PheroHash.rc r (Fin.ofNat 8 i))

/-! ## Step by step, the model with this design is PH-32.unconfirmed -/

theorem fold_enc {α β : Type} (f : PheroHash.State → α → PheroHash.State)
    (g : GState 4 8 → β → GState 4 8) (φ : α → β) (h : ∀ s a, enc (f s a) = g (enc s) (φ a)) :
    ∀ (l : List α) (s : PheroHash.State), enc (l.foldl f s) = (l.map φ).foldl g (enc s) := by
  intro l
  induction l with
  | nil => intro s; rfl
  | cons a t ih => intro s; simp only [List.foldl_cons, List.map_cons]; rw [ih, h]

theorem enc_react (s : PheroHash.State) : enc (PheroHash.react s) = react (enc s) := by
  funext i p
  rcases i with ⟨i, hi⟩
  have q : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [enc, PheroHash.react, PheroHash.get_ofFn, encW_xor, encW_and, encW_not, react,
        kappa, cellOf, xr, an, nt]
     rfl)

theorem encW_moved (w : PheroHash.Word) (ms : List PheroHash.Move) (d : PheroHash.Move) (r : Nat) :
    encW (PheroHash.moved w ms d r) =
      moved (ms.map fun m => toCell (PheroHash.drifted m d r)) (encW w) := by
  have gen : ∀ (l : List PheroHash.Move) (acc : PheroHash.Word),
      encW (l.foldl (fun acc m => acc ^^^ PheroHash.move w (PheroHash.drifted m d r)) acc) =
        xr (encW acc) (xsum l (fun m => shift (toCell (PheroHash.drifted m d r)) (encW w))) := by
    intro l
    induction l with
    | nil => intro acc; exact (xr_zr _).symm
    | cons a t ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih, encW_xor, encW_move, xr_assoc]
      rfl
  simp only [PheroHash.moved, moved]
  rw [gen, encW_zero, xsum_map]
  funext p; simp [xr, zr]

theorem enc_huntStep (s : PheroHash.State) (h : PheroHash.Hunt) :
    enc (PheroHash.setRow s h.prey (PheroHash.row s h.prey ^^^
      (PheroHash.move (PheroHash.row s h.pred) h.pm &&& ~~~ PheroHash.move (PheroHash.row s h.other) h.om)))
      = huntStep (enc s) (toHunt h) := by
  rw [enc_setRow, encW_xor, encW_and, encW_not, encW_move, encW_move]
  simp only [huntStep, toHunt, row_enc]

theorem enc_hunt (s : PheroHash.State) : enc (PheroHash.hunt s) = hunt design (enc s) :=
  fold_enc _ _ toHunt (fun s h => enc_huntStep s h) PheroHash.hunts s

theorem enc_leak (r : Nat) (s : PheroHash.State) :
    enc (PheroHash.leakStep r s) = leakStep design r (enc s) := by
  have k := fold_enc (fun s k => PheroHash.setRow s (k + PheroHash.jump)
      (PheroHash.row s (k + PheroHash.jump) ^^^ PheroHash.moved (PheroHash.row s k)
        (PheroHash.leak.getD k []) (PheroHash.leakDrift.getD k (0, 0)) r))
    (fun S k => setRow S (k + design.jump) (xr (row S (k + design.jump)) (moved (design.leak r k) (row S k))))
    id (fun s k => by rw [enc_setRow, encW_xor, encW_moved, row_enc, row_enc]; rfl) (List.range 8) s
  simpa [PheroHash.leakStep, leakStep] using k

theorem enc_spread (r : Nat) (s : PheroHash.State) :
    enc (PheroHash.spreadStep r s) = spreadStep design r (enc s) := by
  have k := fold_enc (fun s i => PheroHash.setRow s i
      (PheroHash.row s i ^^^ PheroHash.moved (PheroHash.row s i)
        (PheroHash.spread.getD i []) (PheroHash.spreadDrift.getD i (0, 0)) r))
    (fun S i => setRow S i (spreadRow (design.spread r i) (row S i)))
    id (fun s i => by rw [enc_setRow, encW_xor, encW_moved, row_enc]; rfl) (List.range 8) s
  simpa [PheroHash.spreadStep, spreadStep] using k

theorem enc_addConstant (r : Nat) (s : PheroHash.State) :
    enc (PheroHash.addConstant r s) = addConstant design r (enc s) := by
  funext i
  have e : Fin.ofNat 8 i.val = i := Fin.ext (by simp)
  simp only [enc, PheroHash.addConstant, PheroHash.get_ofFn, encW_xor, addConstant, design, e]

theorem enc_round (r : Nat) (s : PheroHash.State) :
    enc (PheroHash.round r s) = round design r (enc s) := by
  simp only [PheroHash.round, round, enc_addConstant, enc_spread, enc_leak, enc_hunt, enc_react]

/-- **The size-independent model with PH-32.unconfirmed's design is
PH-32.unconfirmed.** -/
theorem enc_permute (s : PheroHash.State) :
    enc (PheroHash.permute s) = permute design PheroHash.rounds (enc s) := by
  have k := fold_enc (fun s r => PheroHash.round r s) (fun S r => round design r S) id
    (fun s r => enc_round r s) (List.range PheroHash.rounds) s
  simpa [PheroHash.permute, permute] using k

/-! ## Invertibility, from the size-independent theorem -/

/-- κ is injective on 8 chemicals. -/
theorem kappa8_injective : ∀ u v : Fin 8 → Bool, kappa u = kappa v → u = v := by
  intro u v h
  have e : ∀ i : Fin 8, kappa u i = kappa v i := fun i => congrFun h i
  have e0 := e ⟨0, by decide⟩; have e1 := e ⟨1, by decide⟩; have e2 := e ⟨2, by decide⟩
  have e3 := e ⟨3, by decide⟩; have e4 := e ⟨4, by decide⟩; have e5 := e ⟨5, by decide⟩
  have e6 := e ⟨6, by decide⟩; have e7 := e ⟨7, by decide⟩
  simp [kappa, Fin.ofNat] at e0 e1 e2 e3 e4 e5 e6 e7
  have all : u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 ∧ u 4 = v 4 ∧ u 5 = v 5 ∧
      u 6 = v 6 ∧ u 7 = v 7 := by
    generalize u 0 = a0 at *; generalize u 1 = a1 at *; generalize u 2 = a2 at *
    generalize u 3 = a3 at *; generalize u 4 = a4 at *; generalize u 5 = a5 at *
    generalize u 6 = a6 at *; generalize u 7 = a7 at *
    generalize v 0 = b0 at *; generalize v 1 = b1 at *; generalize v 2 = b2 at *
    generalize v 3 = b3 at *; generalize v 4 = b4 at *; generalize v 5 = b5 at *
    generalize v 6 = b6 at *; generalize v 7 = b7 at *
    bv_decide
  funext i
  rcases i with ⟨i, hi⟩
  have q : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact all.1
  · exact all.2.1
  · exact all.2.2.1
  · exact all.2.2.2.1
  · exact all.2.2.2.2.1
  · exact all.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.1
  · exact all.2.2.2.2.2.2.2

theorem spread_lengths (i : Nat) : (PheroHash.spread.getD i []).length % 2 = 0 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | _ + 8 => simp [PheroHash.spread]

/-- PH-32.unconfirmed's design meets the conditions of the
size-independent invertibility theorem, with side `2^2`. -/
theorem valid : Valid design 2 where
  side := rfl
  kappa := kappa8_injective
  hunts := by
    intro h hm
    simp only [design, PheroHash.hunts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  jump := by decide
  spread := fun r i => by simp only [design, List.length_map]; exact spread_lengths i

/-- **PH-32.unconfirmed's permutation is injective**, as an instance of
the size-independent theorem. -/
theorem permute_injective (s t : PheroHash.State) (h : PheroHash.permute s = PheroHash.permute t) :
    s = t := by
  apply enc_injective
  apply General.permute_injective design 2 valid PheroHash.rounds
  rw [← enc_permute, ← enc_permute, h]

/-- A row of PH-32.unconfirmed's spread, applied 4 times, gives the row
back. -/
theorem spreadRow_four (r i : Nat) (f : Row 4) : iter 4 (spreadRow (design.spread r i)) f = f :=
  spreadRow_iter 2 rfl _ (valid.spread r i) f

/-! ## Degree, from the size-independent rules -/

theorem deg1 : roundDeg design ((List.range 8).map fun _ => 1) = [3, 6, 12, 9, 12, 9, 3, 6] := by
  decide

theorem deg2 : roundDeg design [3, 6, 12, 9, 12, 9, 3, 6] = [27, 42, 108, 84, 108, 84, 27, 60] := by
  decide

/-- **One round of PH-32.unconfirmed has degree at most 12**, from the
size-independent rules. -/
theorem one_round (r : Nat) (i : Nat) (hi : i < 8) :
    DegLe 12 (fun x => row (round design r x) i) := by
  have k := rows_round design r _ _ rows_id i hi
  rw [deg1] at k
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mono _ _ _ k (by decide)

/-- **Two rounds of PH-32.unconfirmed have degree at most 108.** -/
theorem two_rounds (r : Nat) (i : Nat) (hi : i < 8) :
    DegLe 108 (fun x => row (round design (r + 1) (round design r x)) i) := by
  have k := rows_round design (r + 1) _ _ (rows_round design r _ _ rows_id) i hi
  rw [deg1, deg2] at k
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mono _ _ _ k (by decide)

/-! ## The sponge, from the size-independent theorem -/

def cap (s : PheroHash.State) : PheroHash.Word × PheroHash.Word × PheroHash.Word × PheroHash.Word :=
  (s.get 4, s.get 5, s.get 6, s.get 7)

theorem xorBlock_block (s : PheroHash.State) (b b' : List UInt8) (hb : b.length = 8)
    (hb' : b'.length = 8) (e : PheroHash.xorBlock s b = PheroHash.xorBlock s b') : b = b' := by
  have g : ∀ i : Fin 8, (PheroHash.xorBlock s b).get i = (PheroHash.xorBlock s b').get i :=
    fun i => by rw [e]
  simp only [PheroHash.xorBlock, PheroHash.get_ofFn] at g
  rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, t⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hb
  rcases b' with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | ⟨c8, t'⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hb'
  have q0 := g 0
  rw [ite_eq_left (by decide), ite_eq_left (by decide)] at q0
  have w0 := PheroHash.Sponge.word_inj _ _ _ _ (PheroHash.Sponge.xor_cancel _ _ _ q0)
  have q1 := g 1
  rw [ite_eq_left (by decide), ite_eq_left (by decide)] at q1
  have w1 := PheroHash.Sponge.word_inj _ _ _ _ (PheroHash.Sponge.xor_cancel _ _ _ q1)
  have q2 := g 2
  rw [ite_eq_left (by decide), ite_eq_left (by decide)] at q2
  have w2 := PheroHash.Sponge.word_inj _ _ _ _ (PheroHash.Sponge.xor_cancel _ _ _ q2)
  have q3 := g 3
  rw [ite_eq_left (by decide), ite_eq_left (by decide)] at q3
  have w3 := PheroHash.Sponge.word_inj _ _ _ _ (PheroHash.Sponge.xor_cancel _ _ _ q3)
  simp [w0.1, w0.2, w1.1, w1.2, w2.1, w2.2, w3.1, w3.2]

/-- PH-32.unconfirmed's sponge meets the conditions of the
size-independent sponge theorem. -/
theorem parts : Sponge.Parts PheroHash.permute PheroHash.xorBlock cap 8 where
  perm := permute_injective
  cap := fun s b _ => by simp (config := { decide := true }) [cap, PheroHash.xorBlock, PheroHash.get_ofFn]
  block := xorBlock_block

theorem absorb_eq : ∀ (fuel : Nat) (s : PheroHash.State) (l : List UInt8),
    PheroHash.absorb fuel s l = Sponge.absorb PheroHash.permute PheroHash.xorBlock 8 fuel s l := by
  intro fuel
  induction fuel with
  | zero => intro s l; rfl
  | succ f ih =>
    intro s l
    cases l with
    | nil => rfl
    | cons x t => simp only [PheroHash.absorb, Sponge.absorb]; exact ih _ _

theorem pad_eq (m : List UInt8) : PheroHash.pad PheroHash.domainXof m = Sponge.pad 8 PheroHash.domainXof m :=
  rfl

/-- The state of PH-32.unconfirmed's sponge after absorbing `m`, as the
hash computes it, is the size-independent `absorbed`. -/
theorem absorbed_eq (m : List UInt8) :
    PheroHash.absorb (PheroHash.pad PheroHash.domainXof m).length (Vector.replicate 8 0#16)
      (PheroHash.pad PheroHash.domainXof m)
    = Sponge.absorbed PheroHash.permute PheroHash.xorBlock 8 PheroHash.domainXof
        (Vector.replicate 8 0#16) m := by
  rw [absorb_eq, pad_eq]; rfl

/-- **Two different messages that leave PH-32.unconfirmed's sponge in the
same state** had an inner collision or a return to the start, as an
instance of the size-independent theorem. -/
theorem message_collision (m m' : List UInt8) (hne : m ≠ m')
    (h : Sponge.absorbed PheroHash.permute PheroHash.xorBlock 8 PheroHash.domainXof
        (Vector.replicate 8 0#16) m =
      Sponge.absorbed PheroHash.permute PheroHash.xorBlock 8 PheroHash.domainXof
        (Vector.replicate 8 0#16) m') :
    ∃ Q T Q' T',
      Sponge.chunks 8 (PheroHash.pad PheroHash.domainXof m).length (PheroHash.pad PheroHash.domainXof m)
        = Q ++ T ∧
      Sponge.chunks 8 (PheroHash.pad PheroHash.domainXof m').length (PheroHash.pad PheroHash.domainXof m')
        = Q' ++ T' ∧ Q ≠ Q' ∧
      ((Sponge.absorbB PheroHash.permute PheroHash.xorBlock (Vector.replicate 8 0#16) Q ≠
          Sponge.absorbB PheroHash.permute PheroHash.xorBlock (Vector.replicate 8 0#16) Q' ∧
        cap (Sponge.absorbB PheroHash.permute PheroHash.xorBlock (Vector.replicate 8 0#16) Q) =
          cap (Sponge.absorbB PheroHash.permute PheroHash.xorBlock (Vector.replicate 8 0#16) Q')) ∨
       (Sponge.absorbB PheroHash.permute PheroHash.xorBlock (Vector.replicate 8 0#16) Q =
          Vector.replicate 8 0#16 ∧ Q ≠ [] ∧ Q' = []) ∨
       (Sponge.absorbB PheroHash.permute PheroHash.xorBlock (Vector.replicate 8 0#16) Q' =
          Vector.replicate 8 0#16 ∧ Q' ≠ [] ∧ Q = [])) :=
  Sponge.message_collision parts (by decide) PheroHash.domainXof (by decide) _ m m' hne h

end PheroHash.General.PH32
