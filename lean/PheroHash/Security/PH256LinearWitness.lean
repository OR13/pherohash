import PheroHash.Security.PH256CnfWitness
import PheroHash.Security.PH256Hull

/-!
# Witnesses for the actual PH-256 linear tail encoder

Each row update reads its whole pre-update source row (including the
self-source spread case), then installs all new values together.
-/
namespace PheroHash.Security.PH256LinearWitness
open PheroHash.Encoder
open PheroHash.General
open PheroHash.Security.PH256React
open PheroHash.Security.CnfWitness
open PheroHash.Security.PH256CnfWitness
open PheroHash.Security.PH256Encoder

theorem srcCell_lt (c : Nat) (m : Cell 8) : srcCell c m < 64 := by
  unfold srcCell
  omega

theorem srcCell_index (p m : Cell 8) :
    srcCell (cellIndex p).val m = (cellIndex (cadd p m)).val := by
  simp [srcCell,cellIndex,cadd,Fin.val_add]
  omega

theorem literal_index_valid (f : Cnf) (s : Sym) (hs : s.size = 1024)
    (hb : symBounded f s) (j c : Nat) (hj : j < 16) (hc : c < 64) :
    validLit f.vars s[j*64+c]! := by
  have hi : j*64+c < s.size := by omega
  rw [getElem!_pos s _ hi]
  exact hb _ (Array.getElem_mem_toList hi)

theorem rowSpecs_valid (f : Cnf) (s : Sym) (hs : s.size = 1024)
    (hb : symBounded f s) (dst src : Nat) (hd : dst < 16) (hr : src < 16)
    (ms : List (Cell 8)) :
    ∀ sp ∈ rowSpecs s dst src ms, validLit f.vars sp.1 ∧
      ∀ l ∈ sp.2, validLit f.vars l := by
  intro sp h
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  refine ⟨literal_index_valid _ _ hs hb dst c hd (List.mem_range.mp hc),?_⟩
  intro l hl
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hl
  exact literal_index_valid _ _ hs hb src _ hr (srcCell_lt c m)

theorem xor_foldl_eq (xs : List Bool) (a : Bool) :
    xs.foldl (fun a b => a ^^ b) a = (a ^^ xs.foldr (fun b c => b ^^ c) false) := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    simp only [List.foldl_cons,List.foldr_cons,ih,Bool.xor_assoc]

def rowOp (d : S) (dst src : Nat) (ms : List (Cell 8)) : S :=
  PheroHash.General.setRow d dst
    (PheroHash.General.xr (PheroHash.General.row d dst)
       (PheroHash.General.moved ms (PheroHash.General.row d src)))

theorem rowSpec_value (v : Assignment) (s : Sym) (d : S) (h : represents v s d)
    (dst src : Nat) (hd : dst < 16) (hr : src < 16)
    (ms : List (Cell 8)) (p : Cell 8) :
    chainValue v (s[dst*64+(cellIndex p).val]!,
      ms.map fun m => s[src*64+srcCell (cellIndex p).val m]!) =
      PheroHash.General.row (rowOp d dst src ms) dst p := by
  unfold chainValue xorValue rowOp PheroHash.General.row PheroHash.General.setRow
  simp only [↓reduceIte]
  change _ = (d (Fin.ofNat 16 dst) p ^^ PheroHash.General.moved ms (d (Fin.ofNat 16 src)) p)
  have hd' : (Fin.ofNat 16 dst).val = dst := by simp [Fin.val_ofNat,Nat.mod_eq_of_lt hd]
  have hr' : (Fin.ofNat 16 src).val = src := by simp [Fin.val_ofNat,Nat.mod_eq_of_lt hr]
  have ha := h.2 (Fin.ofNat 16 dst) p
  rw [hd'] at ha
  rw [ha]
  have hms : (ms.map fun m => s[src*64+srcCell (cellIndex p).val m]!).map (litValue v) =
      ms.map (fun m => d (Fin.ofNat 16 src) (cadd p m)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro m hm
    simp only [Function.comp_apply,srcCell_index]
    have e := h.2 (Fin.ofNat 16 src) (cadd p m)
    rwa [hr'] at e
  rw [← List.foldl_map,hms,xor_foldl_eq,List.foldr_map]
  unfold PheroHash.General.moved PheroHash.General.xsum
  -- Apply the row fold at p; it equals the Boolean fold of shifted bits.
  congr 1
  clear hms

  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.foldr_cons,PheroHash.General.xr,PheroHash.General.shift]
    rw [ih]


theorem replace_size (s ys : Sym) (dst : Nat) : (replaceRow s dst ys).size = s.size := by
  simp [replaceRow]

theorem replace_get (s ys : Sym) (dst i : Nat) (hi : i < s.size) :
    (replaceRow s dst ys)[i]! = if i/64 = dst then ys[i%64]! else s[i]! := by
  unfold replaceRow
  have h : i < ((Array.range s.size).map fun i =>
      if i/64 = dst then ys[i%64]! else s[i]!).size := by simpa using hi
  rw [getElem!_pos _ i h]
  simp

structure SymWitness (f : Cnf) (v : Assignment) (r : Sym × Cnf) (d : S) where
  w : Assignment
  agreement : agreeThrough f.vars v w
  monotone : f.vars ≤ r.2.vars
  bounds : bounded r.2
  sat : satisfied r.2 w
  symBound : symBounded r.2 r.1
  repr : represents w r.1 d

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in

noncomputable def linearRow_witness (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (dst src : Nat) (hd : dst < 16) (hr : src < 16) (ms : List (Cell 8))
    (hb : bounded f) (hs : satisfied f v) (hbound : symBounded f s)
    (hrep : represents v s d) :
    SymWitness f v ((linearRow s dst src ms).run f) (rowOp d dst src ms) := by
  let specs := rowSpecs s dst src ms
  let p := xorMany_witness f v specs hb hs (rowSpecs_valid f s hrep.1 hbound dst src hd hr ms)
  let r := (xorMany specs).run f
  let ys := r.1.toArray
  let t := replaceRow s dst ys
  have hshape : (linearRow s dst src ms).run f = (t,r.2) := rfl
  rw [hshape]
  have hl : r.1.length = 64 := by
    have e := congrArg List.length p.values_agree
    simpa [specs,rowSpecs,r] using e
  have hys : ys.size = 64 := by simpa [ys] using hl
  have hts : t.size = 1024 := (replace_size s ys dst).trans hrep.1
  have yval (c : Nat) (hc : c < 64) :
      litValue p.w ys[c]! = chainValue v (s[dst*64+c]!,ms.map fun m => s[src*64+srcCell c m]!) := by
    have hci : c < (r.1.map (litValue p.w)).length := by simpa [hl] using hc
    have e := List.getElem_of_eq p.values_agree hci
    simp only [List.getElem_map] at e
    have hsp : c < (rowSpecs s dst src ms).length := by simpa [rowSpecs] using hc
    have he : (rowSpecs s dst src ms)[c] = (s[dst*64+c]!, ms.map fun m => s[src*64+srcCell c m]!) := by
      unfold rowSpecs at hsp ⊢
      simp
    have hy : c < ys.size := by rwa [hys]
    rw [getElem!_pos ys c hy]
    exact e.trans (congrArg (chainValue v) he)
  have hvalid (l : Lit) (hl' : l ∈ t.toList) : validLit r.2.vars l := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hl'
    have hi' : i < s.size := by simpa [t,replace_size] using hi
    have he' : t[i]! = l := by
      rw [getElem!_pos t i (by simpa using hi)]
      exact he
    change (replaceRow s dst ys)[i]! = l at he'
    rw [replace_get s ys dst i hi'] at he'
    by_cases hh : i/64 = dst
    · rw [ite_eq_left hh] at he'
      have hiy : i%64 < ys.size := by rw [hys]; omega
      rw [← he', getElem!_pos ys _ hiy]
      apply p.results_valid
      exact Array.getElem_mem_toList hiy
    · rw [ite_eq_right hh] at he'
      rw [← he',getElem!_pos s i hi']
      exact valid_mono _ _ p.monotone _ (hbound _ (Array.getElem_mem_toList hi'))
  refine ⟨p.w,p.agreement,p.monotone,p.bounds,p.sat,hvalid,hts,?_⟩
  intro j q
  let c := (cellIndex q).val
  have hc : c < 64 := (cellIndex q).isLt
  have hi : j.val*64+c < s.size := by rw [hrep.1]; omega
  have hdiv : (j.val*64+c)/64 = j.val := by
    rw [Nat.mul_comm j.val 64,Nat.mul_add_div (by decide),Nat.div_eq_of_lt hc,Nat.add_zero]
  have hmod : (j.val*64+c)%64 = c := by
    rw [Nat.mul_comm j.val 64,Nat.mul_add_mod,Nat.mod_eq_of_lt hc]
  change litValue p.w t[j.val*64+c]! = _
  change litValue p.w (replaceRow s dst ys)[j.val*64+c]! = _
  rw [replace_get s ys dst _ hi,hdiv,hmod]
  by_cases hj : j.val = dst
  · rw [ite_eq_left hj,yval _ hc, rowSpec_value v s d hrep dst src hd hr ms q]
    have hje : j = Fin.ofNat 16 dst := by
      apply Fin.eq_of_val_eq
      simp [Fin.val_ofNat,hj,Nat.mod_eq_of_lt hd]
    rw [hje]
    rfl
  · rw [ite_eq_right hj]
    rw [lit_agreeThrough _ _ _ _ p.agreement
      (literal_index_valid f s hrep.1 hbound j.val c j.isLt hc)]
    have he := hrep.2 j q
    rw [he]
    unfold rowOp PheroHash.General.setRow
    have hje : j ≠ Fin.ofNat 16 dst := by
      intro h
      have e := congrArg Fin.val h
      simp [Fin.val_ofNat,Nat.mod_eq_of_lt hd] at e
      exact hj e
    rw [ite_eq_right hje]



def runProgram (d : S) (ps : List (Nat × Nat × List (Cell 8))) : S :=
  ps.foldl (fun x p => rowOp x p.1 p.2.1 p.2.2) d

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
noncomputable def linearProgram_witness (f : Cnf) (v : Assignment) (s : Sym) (d : S)
    (ps : List (Nat × Nat × List (Cell 8)))
    (hp : ∀ p ∈ ps, p.1 < 16 ∧ p.2.1 < 16)
    (hb : bounded f) (hs : satisfied f v) (hbound : symBounded f s)
    (hrep : represents v s d) :
    SymWitness f v ((linearProgram s ps).run f) (runProgram d ps) := by
  induction ps generalizing f v s d with
  | nil => exact ⟨v,agree_refl _ _,Nat.le_refl _,hb,hs,hbound,hrep⟩
  | cons p ps ih =>
    let q := linearRow_witness f v s d p.1 p.2.1 (hp p (by simp)).1
      (hp p (by simp)).2 p.2.2 hb hs hbound hrep
    let r := (linearRow s p.1 p.2.1 p.2.2).run f
    let t := ih r.2 q.w r.1 (rowOp d p.1 p.2.1 p.2.2)
      (fun p hp' => hp p (by simp [hp'])) q.bounds q.sat q.symBound q.repr
    have shape : (linearProgram s (p::ps)).run f = (linearProgram r.1 ps).run r.2 := by
      rcases p with ⟨a,b,ms⟩
      rfl
    rw [shape]
    exact ⟨t.w,agree_trans _ _ _ _ _ q.monotone q.agreement t.agreement,
      Nat.le_trans q.monotone t.monotone,t.bounds,t.sat,t.symBound,t.repr⟩

theorem rowOp_empty (d : S) (dst src : Nat) :
    rowOp d dst src [] = d := by
  funext j p
  unfold rowOp PheroHash.General.setRow PheroHash.General.moved PheroHash.General.xsum
  by_cases h : j = Fin.ofNat 16 dst
  · subst j
    simp [PheroHash.General.xr,PheroHash.General.row,PheroHash.General.zr]
  · simp [h]

theorem rowOp_mod (d : S) (dst src : Nat) (ms : List (Cell 8)) :
    rowOp d (dst%16) src ms = rowOp d dst src ms := by
  unfold rowOp PheroHash.General.setRow PheroHash.General.row
  have he : Fin.ofNat 16 (dst%16) = Fin.ofNat 16 dst := by
    apply Fin.eq_of_val_eq
    simp [Fin.val_ofNat]
  rw [he]

theorem runLeak_eq (d : S) (r : Nat) :
    runProgram d (leakProgram r) = PheroHash.General.leakStep D r d := by
  unfold runProgram leakProgram PheroHash.General.leakStep
  rw [List.foldl_map]
  change ((List.range 16).filter _).foldl
      (fun x i => rowOp x ((i+D.jump)%16) i (D.leak r i)) d =
      (List.range 16).foldl (fun x i => rowOp x (i+D.jump) i (D.leak r i)) d
  generalize List.range 16 = ls
  induction ls generalizing d with
  | nil => rfl
  | cons i ls ih =>
    simp only [List.foldl_cons,List.filter_cons]
    cases e : D.leak r i with
    | nil =>
      simp only [List.isEmpty_nil,Bool.not_true,ite_eq_right (by decide : ¬ false = true),rowOp_empty]
      exact ih d
    | cons a as =>
      simp only [List.isEmpty_cons,Bool.not_false,↓reduceIte,List.foldl_cons,e]
      rw [rowOp_mod]
      exact ih _

theorem runSpread_eq (d : S) (r : Nat) :
    runProgram d (spreadProgram r) = PheroHash.General.spreadStep D r d := by
  unfold runProgram spreadProgram PheroHash.General.spreadStep
  rw [List.foldl_map]
  rfl

theorem programs_bounds (r : Nat) :
    ∀ p ∈ leakProgram r ++ spreadProgram r, p.1 < 16 ∧ p.2.1 < 16 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · unfold leakProgram at hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨by omega,List.mem_range.mp (List.mem_filter.mp hi).1⟩
  · unfold spreadProgram at hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨List.mem_range.mp hi,List.mem_range.mp hi⟩

/-- The whole generated linear tail is universally satisfiable with
the actual propagated leak/spread difference (constants cancel). -/
noncomputable def linearTail_witness (f : Cnf) (v : Assignment) (s : Sym) (d : S) (r : Nat)
    (hb : bounded f) (hs : satisfied f v) (hbound : symBounded f s)
    (hrep : represents v s d) :
    SymWitness f v ((linearTail s r).run f) (PH256Hull.lin r d) := by
  unfold linearTail PH256Hull.lin
  have e : runProgram d (leakProgram r ++ spreadProgram r) =
      PheroHash.General.spreadStep D r (PheroHash.General.leakStep D r d) := by
    unfold runProgram
    rw [List.foldl_append]
    change runProgram (runProgram d (leakProgram r)) (spreadProgram r) = _
    rw [runLeak_eq,runSpread_eq]
  rw [← e]
  exact linearProgram_witness _ _ _ _ _ (programs_bounds r) hb hs hbound hrep


end PheroHash.Security.PH256LinearWitness
