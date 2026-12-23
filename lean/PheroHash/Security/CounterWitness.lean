import PheroHash.Security.CnfWitness

/-!
# Witness construction for the complete sequential cardinality counter

The assignment makes every counter variable true precisely when its
input prefix contains enough true literals. This covers repeated and
signed input literals and the zero/oversized-bound branches. It is a
proof about the actual Encoder.atMost builder, not a sampled counter.
-/
namespace PheroHash.Security.CounterWitness
open PheroHash.Encoder
open PheroHash.Security.CnfWitness

def prefixWeight (v : Assignment) (xs : Array Lit) (n : Nat) : Nat :=
  (xs.toList.take n).countP (litValue v)

theorem prefix_step (v : Assignment) (xs : Array Lit) (i : Nat) (hi : i < xs.size) :
    prefixWeight v xs (i+1) =
      prefixWeight v xs i + (if litValue v xs[i]! then 1 else 0) := by
  unfold prefixWeight
  rw [List.take_succ_eq_append_getElem (by simpa using hi), List.countP_append,
    List.countP_singleton, Array.getElem_toList, getElem!_pos xs i hi]

theorem prefix_zero (v : Assignment) (xs : Array Lit) :
    prefixWeight v xs 0 = 0 := rfl

theorem prefix_le (v : Assignment) (xs : Array Lit) (i : Nat) :
    prefixWeight v xs i ≤ xs.toList.countP (litValue v) :=
  (List.take_sublist i xs.toList).countP_le

def counterAssign (v : Assignment) (xs : Array Lit) (base k : Nat) : Assignment :=
  fun i => if i ≤ base then v i else
    decide ((i-base-1)%k < prefixWeight v xs ((i-base-1)/k+1))

theorem counter_agree (v : Assignment) (xs : Array Lit) (base k : Nat) :
    agreeThrough base v (counterAssign v xs base k) := by
  intro i hi
  simp [counterAssign,hi]

theorem counter_var_bound (base n k i j : Nat) (hi : i < n) (hj : j < k) :
    validLit (base+n*k) (counterVar base k i j) := by
  change 0 < base+i*k+j+1 ∧ base+i*k+j+1 ≤ base+n*k
  have h : (i+1)*k ≤ n*k := Nat.mul_le_mul_right k (by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

theorem counter_eval (v : Assignment) (xs : Array Lit) (base k i j : Nat)
    (hj : j < k) :
    litValue (counterAssign v xs base k) (counterVar base k i j) =
      decide (j < prefixWeight v xs (i+1)) := by
  have hk : 0 < k := by omega
  have hp : (0 : Int) < Int.ofNat (base+i*k+j+1) := Int.natCast_pos.mpr (by omega)
  change (counterAssign v xs base k (base+i*k+j+1) == decide ((0:Int) < Int.ofNat (base+i*k+j+1))) = _
  rw [show decide ((0:Int) < Int.ofNat (base+i*k+j+1)) = true from decide_eq_true hp]
  simp only [beq_true, counterAssign, show ¬ base+i*k+j+1 ≤ base by omega,
    ↓reduceIte, show base+i*k+j+1-base-1 = i*k+j by omega]
  rw [Nat.mul_comm i k,Nat.mul_add_mod,Nat.mod_eq_of_lt hj,Nat.mul_add_div hk,
      Nat.div_eq_of_lt hj,Nat.add_zero]

theorem old_valid (f : Cnf) (xs : Array Lit) (k i : Nat) (hi : i < xs.size)
    (hx : ∀ l ∈ xs.toList, validLit f.vars l) :
    validLit (f.vars+xs.size*k) xs[i]! := by
  rw [getElem!_pos xs i hi]
  exact valid_mono _ _ (by omega) _ (hx _ (Array.getElem_mem_toList hi))

theorem old_eval (f : Cnf) (v : Assignment) (xs : Array Lit) (k i : Nat)
    (hi : i < xs.size) (hx : ∀ l ∈ xs.toList, validLit f.vars l) :
    litValue (counterAssign v xs f.vars k) xs[i]! = litValue v xs[i]! := by
  apply lit_agreeThrough _ _ _ _ (counter_agree _ _ _ _)
  rw [getElem!_pos xs i hi]
  exact hx _ (Array.getElem_mem_toList hi)


theorem unit_sat (v : Assignment) (a : Lit) (h : litValue v a = true) :
    clauseSat v #[a] := ⟨a, by simp, h⟩

theorem triple_sat (v : Assignment) (a b c : Lit)
    (h : (litValue v a || litValue v b || litValue v c) = true) :
    clauseSat v #[a,b,c] := by
  rw [clauseSat_list]
  simp only [List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false]
  rwa [← Bool.or_assoc]

-- Explicit allocation first row, then every subsequent row.
theorem counterFirst_bound (f : Cnf) (xs : Array Lit) (k : Nat)
    (hn : 0 < xs.size) (hk : 0 < k)
    (hx : ∀ l ∈ xs.toList, validLit f.vars l) :
    ∀ c ∈ counterFirst xs f.vars k, ∀ l ∈ c.toList,
       validLit (f.vars+xs.size*k) l := by
  intro c hc l hl
  unfold counterFirst at hc
  simp only [List.mem_append,List.mem_singleton] at hc
  rcases hc with rfl | hc
  · change l ∈ [-xs[0]!,counterVar f.vars k 0 0] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact (valid_neg _ _).mpr (old_valid f xs k 0 hn hx)
    · exact counter_var_bound _ _ _ _ _ hn hk
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    have hj' : j+1 < k := by have h := List.mem_range.mp hj; omega
    change l ∈ [-counterVar f.vars k 0 (j+1)] at hl
    rw [List.mem_singleton] at hl
    rw [hl]
    exact (valid_neg _ _).mpr (counter_var_bound _ _ _ _ _ hn hj')

theorem counterFirst_sat (f : Cnf) (v : Assignment) (xs : Array Lit) (k : Nat)
    (hn : 0 < xs.size) (hk : 0 < k)
    (hx : ∀ l ∈ xs.toList, validLit f.vars l) :
    ∀ c ∈ counterFirst xs f.vars k, clauseSat (counterAssign v xs f.vars k) c := by
  let w := counterAssign v xs f.vars k
  have hw : prefixWeight v xs 1 = (if litValue v xs[0]! then 1 else 0) := by
    rw [show 1 = 0+1 by rfl, prefix_step v xs 0 hn, prefix_zero]
    simp
  intro c hc
  unfold counterFirst at hc
  simp only [List.mem_append,List.mem_singleton] at hc
  rcases hc with rfl | hc
  · apply pairClause_sat
    rw [lit_neg _ _ (valid_nonzero _ _ (old_valid f xs k 0 hn hx)),
      old_eval f v xs k 0 hn hx, counter_eval v xs f.vars k 0 0 hk, hw]
    cases litValue v xs[0]! <;> decide
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    have hj' : j+1 < k := by have h := List.mem_range.mp hj; omega
    apply unit_sat
    rw [lit_neg _ _ (valid_nonzero _ _ (counter_var_bound f.vars xs.size k 0 (j+1) hn hj')),
      counter_eval v xs f.vars k 0 (j+1) hj', hw]
    cases litValue v xs[0]! <;> simp



theorem counterStep_bound (f : Cnf) (xs : Array Lit) (k i : Nat)
    (hi0 : 0 < i) (hi : i < xs.size) (hk : 0 < k)
    (hx : ∀ l ∈ xs.toList, validLit f.vars l) :
    ∀ c ∈ counterStep xs f.vars k i, ∀ l ∈ c.toList,
      validLit (f.vars+xs.size*k) l := by
  have hp : i-1 < xs.size := by omega
  have hx' := old_valid f xs k i hi hx
  have hnx := (valid_neg _ _).mpr hx'
  have cv (r j : Nat) (hr : r < xs.size) (hj : j < k) :=
    counter_var_bound f.vars xs.size k r j hr hj
  intro c hc l hl
  unfold counterStep at hc
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with ((rfl | rfl) | hc) | rfl
  · change l ∈ [-xs[i]!,counterVar f.vars k i 0] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact hnx
    · exact cv _ _ hi hk
  · change l ∈ [-counterVar f.vars k (i-1) 0,counterVar f.vars k i 0] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact (valid_neg _ _).mpr (cv _ _ hp hk)
    · exact cv _ _ hi hk
  · obtain ⟨j,hj,hc'⟩ := List.mem_flatMap.mp hc
    have hj' : j+1 < k := by have h := List.mem_range.mp hj; omega
    have hj0 : j < k := by omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc'
    rcases hc' with rfl | rfl
    · change l ∈ [-xs[i]!,-counterVar f.vars k (i-1) j,counterVar f.vars k i (j+1)] at hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact hnx
      · exact (valid_neg _ _).mpr (cv _ _ hp hj0)
      · exact cv _ _ hi hj'
    · change l ∈ [-counterVar f.vars k (i-1) (j+1),counterVar f.vars k i (j+1)] at hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · exact (valid_neg _ _).mpr (cv _ _ hp hj')
      · exact cv _ _ hi hj'
  · change l ∈ [-xs[i]!,-counterVar f.vars k (i-1) (k-1)] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact hnx
    · exact (valid_neg _ _).mpr (cv _ _ hp (by omega))

theorem counterStep_sat (f : Cnf) (v : Assignment) (xs : Array Lit) (k i : Nat)
    (hi0 : 0 < i) (hi : i < xs.size) (hk : 0 < k)
    (hx : ∀ l ∈ xs.toList, validLit f.vars l)
    (hweight : xs.toList.countP (litValue v) ≤ k) :
    ∀ c ∈ counterStep xs f.vars k i, clauseSat (counterAssign v xs f.vars k) c := by
  let w := counterAssign v xs f.vars k
  let x := litValue v xs[i]!
  let p := prefixWeight v xs i
  let q := prefixWeight v xs (i+1)
  have hstep : q = p + if x then 1 else 0 := prefix_step _ _ _ hi
  have hmax : q ≤ k := Nat.le_trans (prefix_le _ _ _) hweight
  have hp : i-1 < xs.size := by omega
  have hx' : litValue w (-xs[i]!) = !x := by
    rw [lit_neg _ _ (valid_nonzero _ _ (old_valid f xs k i hi hx)),old_eval f v xs k i hi hx]
  have cur (j : Nat) (hj : j < k) :
      litValue w (counterVar f.vars k i j) = decide (j < q) := counter_eval _ _ _ _ _ _ hj
  have prev (j : Nat) (hj : j < k) :
      litValue w (counterVar f.vars k (i-1) j) = decide (j < p) := by
    rw [counter_eval _ _ _ _ _ _ hj,show i-1+1 = i by omega]
  have negprev (j : Nat) (hj : j < k) :
      litValue w (-counterVar f.vars k (i-1) j) = !(decide (j < p)) := by
    rw [lit_neg _ _ (valid_nonzero _ _ (counter_var_bound f.vars xs.size k (i-1) j hp hj)),
      prev j hj]
  intro c hc
  unfold counterStep at hc
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with ((rfl | rfl) | hc) | rfl
  · apply pairClause_sat
    rw [hx',cur 0 hk]
    cases h : x <;> simp [h] at hstep ⊢ <;> omega
  · apply pairClause_sat
    rw [negprev 0 hk,cur 0 hk]
    cases h : x <;> simp [h] at hstep ⊢ <;> omega
  · obtain ⟨j,hj,hc'⟩ := List.mem_flatMap.mp hc
    have hj' : j+1 < k := by have h := List.mem_range.mp hj; omega
    have hj0 : j < k := by omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc'
    rcases hc' with rfl | rfl
    · apply triple_sat
      rw [hx',negprev j hj0,cur (j+1) hj']
      cases h : x <;> simp [h] at hstep ⊢ <;> omega
    · apply pairClause_sat
      rw [negprev (j+1) hj',cur (j+1) hj']
      cases h : x <;> simp [h] at hstep ⊢ <;> omega
  · apply pairClause_sat
    rw [hx',negprev (k-1) (by omega)]
    cases h : x <;> simp [h] at hstep ⊢ <;> omega



theorem allCounter_bound (f : Cnf) (xs : Array Lit) (k : Nat)
    (hn : 0 < xs.size) (hk : 0 < k)
    (hx : ∀ l ∈ xs.toList, validLit f.vars l) :
    ∀ c ∈ (counterClauses xs f.vars k).toArray.toList, ∀ l ∈ c.toList,
      validLit (f.vars+xs.size*k) l := by
  intro c hc
  change c ∈ counterClauses xs f.vars k at hc
  unfold counterClauses at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact counterFirst_bound _ _ _ hn hk hx _ hc
  · obtain ⟨i,hi,hc⟩ := List.mem_flatMap.mp hc
    have hi' : i+1 < xs.size := by have h := List.mem_range.mp hi; omega
    exact counterStep_bound _ _ _ _ (by omega) hi' hk hx _ hc

theorem allCounter_sat (f : Cnf) (v : Assignment) (xs : Array Lit) (k : Nat)
    (hn : 0 < xs.size) (hk : 0 < k)
    (hx : ∀ l ∈ xs.toList, validLit f.vars l)
    (hweight : xs.toList.countP (litValue v) ≤ k) :
    ∀ c ∈ (counterClauses xs f.vars k).toArray.toList,
      clauseSat (counterAssign v xs f.vars k) c := by
  intro c hc
  change c ∈ counterClauses xs f.vars k at hc
  unfold counterClauses at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact counterFirst_sat _ _ _ _ hn hk hx _ hc
  · obtain ⟨i,hi,hc⟩ := List.mem_flatMap.mp hc
    have hi' : i+1 < xs.size := by have h := List.mem_range.mp hi; omega
    exact counterStep_sat _ _ _ _ _ (by omega) hi' hk hx hweight _ hc

theorem atMost_shape (f : Cnf) (xs : Array Lit) (k : Nat) :
    (atMost xs k).run f =
    if k ≥ xs.size then (#[],f)
    else if k = 0 then (#[],{f with clauses := f.clauses ++ xs.map (fun x => #[-x])})
    else (counterTable f.vars xs.size k,
      {vars := f.vars+xs.size*k, clauses := f.clauses ++ (counterClauses xs f.vars k).toArray}) := rfl

/-- Universal extension of an existing satisfying assignment through
the actual atMost encoder whenever its signed-literal count is at most k.
Repeated literals are counted with multiplicity. -/
theorem atMost_witness (f : Cnf) (v : Assignment) (xs : Array Lit) (k : Nat)
    (hb : bounded f) (hs : satisfied f v)
    (hx : ∀ l ∈ xs.toList, validLit f.vars l)
    (hweight : xs.toList.countP (litValue v) ≤ k) :
    let res := (atMost xs k).run f
    ∃ w, agreeThrough f.vars v w ∧ f.vars ≤ res.2.vars ∧
      bounded res.2 ∧ satisfied res.2 w := by
  rw [atMost_shape]
  by_cases hbig : k ≥ xs.size
  · rw [ite_eq_left hbig]
    exact ⟨v,agree_refl _ _,Nat.le_refl _,hb,hs⟩
  rw [ite_eq_right hbig]
  by_cases hzero : k = 0
  · rw [ite_eq_left hzero]
    let cs := xs.map (fun x => #[-x])
    have hbound : ∀ c ∈ cs.toList, ∀ l ∈ c.toList, validLit f.vars l := by
      intro c hc l hl
      rw [Array.toList_map] at hc
      obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hc
      change l ∈ [-x] at hl
      rw [List.mem_singleton] at hl
      rw [hl]
      exact (valid_neg _ _).mpr (hx _ hx')
    have hsat : ∀ c ∈ cs.toList, clauseSat v c := by
      intro c hc
      rw [Array.toList_map] at hc
      obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hc
      apply unit_sat
      rw [lit_neg _ _ (valid_nonzero _ _ (hx _ hx'))]
      have hcount : xs.toList.countP (litValue v) = 0 := by omega
      have hfalse := List.countP_eq_zero.mp hcount x hx'
      simpa using hfalse
    have h := append_bounded_sat f v v f.vars cs (Nat.le_refl _) hb hs
      (agree_refl _ _) hbound hsat
    exact ⟨v,agree_refl _ _,Nat.le_refl _,h.1,h.2⟩
  · rw [ite_eq_right hzero]
    have hn : 0 < xs.size := by omega
    have hk : 0 < k := by omega
    let w := counterAssign v xs f.vars k
    have he := counter_agree v xs f.vars k
    have h := append_bounded_sat f v w (f.vars+xs.size*k)
      (counterClauses xs f.vars k).toArray (by omega) hb hs he
      (allCounter_bound _ _ _ hn hk hx)
      (allCounter_sat _ _ _ _ hn hk hx hweight)
    exact ⟨w,he,(show f.vars ≤ f.vars+xs.size*k by omega),h.1,h.2⟩

theorem atMost_toCNF (f : Cnf) (v : Assignment) (xs : Array Lit) (k : Nat)
    (hb : bounded f) (hs : satisfied f v)
    (hx : ∀ l ∈ xs.toList, validLit f.vars l)
    (hweight : xs.toList.countP (litValue v) ≤ k) :
    ¬ (toCNF ((atMost xs k).run f).2).Unsat := by
  obtain ⟨w,_,_,hbound,hvalid⟩ := atMost_witness f v xs k hb hs hx hweight
  intro hu
  exact Bool.noConfusion ((witness_toCNF _ _ hbound hvalid).symm.trans
    (hu (satAssignment w)))



theorem unit_value (v : Assignment) (a : Lit) (h : clauseSat v #[a]) :
    litValue v a = true := by
  rw [clauseSat_list] at h
  simpa only [List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false] using h

theorem pair_value (v : Assignment) (a b : Lit) (h : clauseSat v #[a,b]) :
    (litValue v a || litValue v b) = true := by
  rw [clauseSat_list] at h
  simpa only [List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false] using h

theorem triple_value (v : Assignment) (a b c : Lit) (h : clauseSat v #[a,b,c]) :
    (litValue v a || litValue v b || litValue v c) = true := by
  rw [clauseSat_list] at h
  simpa only [List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false,Bool.or_assoc] using h

theorem counterFirst_member (xs : Array Lit) (base k : Nat) (c : Clause)
    (h : c ∈ counterFirst xs base k) : c ∈ counterClauses xs base k :=
  List.mem_append_left _ h

theorem counterStep_member (xs : Array Lit) (base k i : Nat) (c : Clause)
    (hi0 : 0 < i) (hi : i < xs.size) (h : c ∈ counterStep xs base k i) :
    c ∈ counterClauses xs base k := by
  unfold counterClauses
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨i-1,List.mem_range.mpr (by omega),by rwa [show i-1+1 = i by omega]⟩

/-- EVERY satisfying counter assignment is forced true where a prefix
actually has more than j true counted literals. Extra true bits are
allowed; they do not undermine the upper-bound constraint. -/
theorem counter_forced (f : Cnf) (v : Assignment) (xs : Array Lit) (k : Nat)
    (hk : 0 < k) (hx : ∀ l ∈ xs.toList, validLit f.vars l)
    (hs : ∀ c ∈ counterClauses xs f.vars k, clauseSat v c) :
    ∀ (i j : Nat), i < xs.size → j < k → j < prefixWeight v xs (i+1) →
      litValue v (counterVar f.vars k i j) = true := by
  intro i
  induction i with
  | zero =>
    intro j hi hj hweight
    rw [prefix_step v xs 0 hi,prefix_zero,Nat.zero_add] at hweight
    have htrue : litValue v xs[0]! = true := by
      cases h : litValue v xs[0]! <;> simp [h] at hweight ⊢
    have zj : j = 0 := by simp [htrue] at hweight; omega
    subst j
    have hc : (#[-xs[0]!,counterVar f.vars k 0 0] : Clause) ∈ counterFirst xs f.vars k := by
      unfold counterFirst
      simp
    have h := pair_value _ _ _ (hs _ (counterFirst_member _ _ _ _ hc))
    rw [lit_neg _ _ (valid_nonzero _ _ (old_valid f xs k 0 hi hx)),htrue] at h
    exact h
  | succ i ih =>
    intro j hi hj hweight
    have hp : i < xs.size := by omega
    let p := prefixWeight v xs (i+1)
    let x := litValue v xs[i+1]!
    have hstep : prefixWeight v xs (i+1+1) = p + if x then 1 else 0 :=
      prefix_step _ _ _ hi
    rw [hstep] at hweight
    have step_mem (c : Clause) (hc : c ∈ counterStep xs f.vars k (i+1)) :
        clauseSat v c := hs _ (counterStep_member _ _ _ _ _ (by omega) hi hc)
    by_cases hprev : j < p
    · have forced := ih j hp hj hprev
      have hcl : (#[-counterVar f.vars k i j,counterVar f.vars k (i+1) j] : Clause)
          ∈ counterStep xs f.vars k (i+1) := by
        unfold counterStep
        rw [Nat.add_sub_cancel]
        by_cases h0 : j = 0
        · subst j; simp
        · apply List.mem_append_left
          apply List.mem_append_right
          apply List.mem_flatMap.mpr
          exact ⟨j-1,List.mem_range.mpr (by omega),by rw [show j-1+1=j by omega]; simp⟩
      have h := pair_value _ _ _ (step_mem _ hcl)
      rw [lit_neg _ _ (valid_nonzero _ _ (counter_var_bound f.vars xs.size k i j hp hj)),forced] at h
      exact h
    · have htrue : x = true := by cases h : x <;> simp [h] at hweight ⊢ <;> omega
      have hxt : litValue v xs[i+1]! = true := htrue
      by_cases h0 : j = 0
      · subst j
        have hcl : (#[-xs[i+1]!,counterVar f.vars k (i+1) 0] : Clause)
            ∈ counterStep xs f.vars k (i+1) := by unfold counterStep; simp
        have h := pair_value _ _ _ (step_mem _ hcl)
        rw [lit_neg _ _ (valid_nonzero _ _ (old_valid f xs k (i+1) hi hx)),hxt] at h
        exact h
      · have hjp : j-1 < p := by simp [htrue] at hweight; omega
        have hforced := ih (j-1) hp (by omega) hjp
        have hcl : (#[-xs[i+1]!, -counterVar f.vars k i (j-1),counterVar f.vars k (i+1) j] : Clause)
            ∈ counterStep xs f.vars k (i+1) := by
          unfold counterStep
          rw [Nat.add_sub_cancel]
          apply List.mem_append_left
          apply List.mem_append_right
          apply List.mem_flatMap.mpr
          exact ⟨j-1,List.mem_range.mpr (by omega),by rw [show j-1+1=j by omega]; simp⟩
        have h := triple_value _ _ _ _ (step_mem _ hcl)
        rw [lit_neg _ _ (valid_nonzero _ _ (old_valid f xs k (i+1) hi hx)),hxt,
            lit_neg _ _ (valid_nonzero _ _ (counter_var_bound f.vars xs.size k i (j-1) hp (by omega))),
            hforced] at h
        exact h



theorem counter_prefix_bound (f : Cnf) (v : Assignment) (xs : Array Lit) (k : Nat)
    (hk : 0 < k) (hx : ∀ l ∈ xs.toList, validLit f.vars l)
    (hs : ∀ c ∈ counterClauses xs f.vars k, clauseSat v c) :
    ∀ i, i ≤ xs.size → prefixWeight v xs i ≤ k := by
  intro i
  induction i with
  | zero => intro _; rw [prefix_zero]; omega
  | succ i ih =>
    intro hi
    have hi' : i < xs.size := by omega
    have hprev := ih (by omega)
    rw [prefix_step v xs i hi']
    by_cases iz : i = 0
    · subst i
      rw [prefix_zero]
      cases litValue v xs[0]! <;> simp <;> omega
    · cases hbit : litValue v xs[i]!
      · simpa [hbit] using hprev
      · simp only [↓reduceIte]
        apply Classical.byContradiction
        intro hbad
        have hfull : prefixWeight v xs i = k := by omega
        have hp : i-1 < xs.size := by omega
        have hforced := counter_forced f v xs k hk hx hs (i-1) (k-1) hp (by omega)
          (by rw [show i-1+1=i by omega,hfull]; omega)
        have hcl : (#[-xs[i]!, -counterVar f.vars k (i-1) (k-1)] : Clause)
            ∈ counterStep xs f.vars k i := by
          unfold counterStep
          simp
        have hh := pair_value _ _ _ (hs _ (counterStep_member _ _ _ _ _ (by omega) hi' hcl))
        rw [lit_neg _ _ (valid_nonzero _ _ (old_valid f xs k i hi' hx)),hbit,
            lit_neg _ _ (valid_nonzero _ _ (counter_var_bound f.vars xs.size k (i-1) (k-1) hp (by omega))),
            hforced] at hh
        contradiction

/-- Converse of the witness result: the actual appended counter clauses
cannot be satisfied with more than k true input literals. -/
theorem atMost_sound (f : Cnf) (v : Assignment) (xs : Array Lit) (k : Nat)
    (hx : ∀ l ∈ xs.toList, validLit f.vars l)
    (hs : satisfied ((atMost xs k).run f).2 v) :
    xs.toList.countP (litValue v) ≤ k := by
  rw [atMost_shape] at hs
  by_cases hbig : k ≥ xs.size
  · exact Nat.le_trans List.countP_le_length (by simpa using hbig)
  rw [ite_eq_right hbig] at hs
  by_cases hzero : k = 0
  · rw [ite_eq_left hzero] at hs
    have hfalse : xs.toList.countP (litValue v) = 0 := by
      apply List.countP_eq_zero.mpr
      intro l hl
      have hc : (#[ -l ] : Clause) ∈ (f.clauses ++ xs.map (fun x => #[-x])).toList := by
        rw [Array.toList_append,Array.toList_map]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨l,hl,rfl⟩)
      have h := unit_value _ _ (hs _ hc)
      rw [lit_neg _ _ (valid_nonzero _ _ (hx _ hl))] at h
      cases hbit : litValue v l <;> simp [hbit] at h ⊢
    omega
  · rw [ite_eq_right hzero] at hs
    have hall : ∀ c ∈ counterClauses xs f.vars k, clauseSat v c := by
      intro c hc
      apply hs
      change c ∈ (f.clauses ++ (counterClauses xs f.vars k).toArray).toList
      rw [Array.toList_append,List.toList_toArray]
      exact List.mem_append_right _ hc
    have h := counter_prefix_bound f v xs k (by omega) hx hall xs.size (Nat.le_refl _)
    unfold prefixWeight at h
    rw [← Array.length_toList,List.take_length] at h
    exact h

/-- Exact existential satisfiability meaning of the weight constraint
relative to a previously satisfying bounded assignment. -/
theorem atMost_exact (f : Cnf) (v : Assignment) (xs : Array Lit) (k : Nat)
    (hb : bounded f) (hs : satisfied f v)
    (hx : ∀ l ∈ xs.toList, validLit f.vars l) :
    (∃ w, agreeThrough f.vars v w ∧ bounded ((atMost xs k).run f).2 ∧
      satisfied ((atMost xs k).run f).2 w) ↔
      xs.toList.countP (litValue v) ≤ k := by
  constructor
  · rintro ⟨w,he,_,hw⟩
    have h := atMost_sound f w xs k hx hw
    have eq : xs.toList.countP (litValue v) = xs.toList.countP (litValue w) := by
      apply List.countP_congr
      intro l hl
      rw [lit_agreeThrough _ _ _ _ he (hx _ hl)]
    rwa [eq]
  · intro h
    obtain ⟨w,he,_,hb',hs'⟩ := atMost_witness f v xs k hb hs hx h
    exact ⟨w,he,hb',hs'⟩


end PheroHash.Security.CounterWitness
