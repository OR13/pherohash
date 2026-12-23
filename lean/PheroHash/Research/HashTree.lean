import PheroHash.Research.ParameterizedSIS

/-! Generic domain-separated hash-tree reduction. Tree encodings must
be injective within each node type and have disjoint tags. This
separates arbitrary-length hashing from the compression assumption.
All constructions are research-only. -/
namespace PheroHash.Research.HashTree

inductive Tree (α : Type) where
  | leaf : α → Tree α
  | branch : Tree α → Tree α → Tree α

structure Encoding (α D Block : Type) where
  leaf : α → Block
  branch : D → D → Block
  leaf_inj : ∀ a b, leaf a = leaf b → a = b
  branch_inj : ∀ a b c d, branch a b = branch c d → a = c ∧ b = d
  disjoint : ∀ a l r, leaf a ≠ branch l r

def root (enc : Encoding α D Block) (C : Block → D) : Tree α → D
  | .leaf x => C (enc.leaf x)
  | .branch a b => C (enc.branch (root enc C a) (root enc C b))

def top (enc : Encoding α D Block) (C : Block → D) : Tree α → Block
  | .leaf x => enc.leaf x
  | .branch a b => enc.branch (root enc C a) (root enc C b)

theorem root_top (enc : Encoding α D Block) (C : Block → D) (t : Tree α) :
    root enc C t = C (top enc C t) := by cases t <;> rfl

/-- Any unequal tree pair with equal root contains a compression
collision. The proof uses no idealization, tree balancing, or
assumption about the collision-finder's behavior. -/
theorem root_collision (enc : Encoding α D Block) (C : Block → D)
    (t u : Tree α) (hne : t ≠ u) (he : root enc C t = root enc C u) :
    ∃ x y, x ≠ y ∧ C x = C y := by
  classical
  induction t generalizing u with
  | leaf a =>
    cases u with
    | leaf b =>
      refine ⟨enc.leaf a,enc.leaf b,?_,he⟩
      intro e
      exact hne (congrArg Tree.leaf (enc.leaf_inj a b e))
    | branch b c =>
      exact ⟨enc.leaf a,enc.branch (root enc C b) (root enc C c),
        enc.disjoint a _ _,he⟩
  | branch l r ihl ihr =>
    cases u with
    | leaf a =>
      exact ⟨enc.branch (root enc C l) (root enc C r),enc.leaf a,
        (enc.disjoint a _ _).symm,he⟩
    | branch u v =>
      by_cases htop : enc.branch (root enc C l) (root enc C r) =
          enc.branch (root enc C u) (root enc C v)
      · obtain ⟨hl,hr⟩ := enc.branch_inj _ _ _ _ htop
        by_cases hn : l = u
        · subst u
          apply ihr v (fun e => hne (congrArg (Tree.branch l) e)) hr
        · exact ihl u hn hl
      · exact ⟨enc.branch (root enc C l) (root enc C r),
          enc.branch (root enc C u) (root enc C v),htop,he⟩

/-- A constructive, purely structural witness transformer: given two
trees, compare their top compression inputs and descend through any
equal node encodings. It is not a collision search. Recomputing roots
here is at most quadratic in the explicit tree size; a cached
implementation can be proved equivalent separately. -/
def extract [DecidableEq Block] (enc : Encoding α D Block) (C : Block → D) :
    Tree α → Tree α → Option (Block × Block)
  | .leaf a,u =>
    let x := enc.leaf a
    let y := top enc C u
    if x = y then none else some (x,y)
  | .branch l r,.leaf a =>
    let x := enc.branch (root enc C l) (root enc C r)
    let y := enc.leaf a
    if x = y then none else some (x,y)
  | .branch l r,.branch u v =>
    let x := enc.branch (root enc C l) (root enc C r)
    let y := enc.branch (root enc C u) (root enc C v)
    if x = y then
      match extract enc C l u with
      | some pair => some pair
      | none => extract enc C r v
    else some (x,y)

theorem extract_equal [DecidableEq Block] (enc : Encoding α D Block) (C : Block → D)
    (t : Tree α) : extract enc C t t = none := by
  induction t with
  | leaf a => simp [extract,top]
  | branch l r ihl ihr => simp [extract,ihl,ihr]

/-- If the message-level collision exists, its witness transformer
returns a valid fixed-input compression collision. -/
theorem extract_complete [DecidableEq Block] (enc : Encoding α D Block) (C : Block → D)
    (t u : Tree α) (hne : t ≠ u) (he : root enc C t = root enc C u) :
    ∃ x y, extract enc C t u = some (x,y) ∧ x ≠ y ∧ C x = C y := by
  classical
  induction t generalizing u with
  | leaf a =>
    cases u with
    | leaf b =>
      have hn : enc.leaf a ≠ enc.leaf b := fun e => hne (congrArg Tree.leaf (enc.leaf_inj a b e))
      exact ⟨_,_,by simp [extract,top,hn],hn,he⟩
    | branch l r =>
      have hn := enc.disjoint a (root enc C l) (root enc C r)
      exact ⟨_,_,by simp [extract,top,hn],hn,he⟩
  | branch l r ihl ihr =>
    cases u with
    | leaf a =>
      have hn := (enc.disjoint a (root enc C l) (root enc C r)).symm
      exact ⟨_,_,by simp [extract,hn],hn,he⟩
    | branch u v =>
      by_cases htop : enc.branch (root enc C l) (root enc C r) =
          enc.branch (root enc C u) (root enc C v)
      · obtain ⟨hl,hr⟩ := enc.branch_inj _ _ _ _ htop
        by_cases hn : l = u
        · subst u
          have hne' : r ≠ v := fun e => hne (congrArg (Tree.branch l) e)
          obtain ⟨x,y,hxy,hne'',hc⟩ := ihr v hne' hr
          exact ⟨x,y,by simp [extract,htop,extract_equal,hxy],hne'',hc⟩
        · obtain ⟨x,y,hxy,hne',hc⟩ := ihl u hn hl
          exact ⟨x,y,by simp [extract,htop,hxy],hne',hc⟩
      · exact ⟨_,_,by simp [extract,htop],htop,he⟩

/-- A canonical list encoding with a dedicated empty leaf. This simple
right-spine tree is a correctness scaffold; a balanced tree with
efficient chunk framing can replace it after an injectivity proof. -/
def listTree : List α → Tree (Option α)
  | [] => .leaf none
  | a::as => .branch (.leaf (some a)) (listTree as)

theorem listTree_inj (a b : List α) (h : listTree a = listTree b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b bs => simp [listTree] at h
  | cons a as ih =>
    cases b with
    | nil => simp [listTree] at h
    | cons b bs =>
      simp only [listTree,Tree.branch.injEq,Tree.leaf.injEq,Option.some.injEq] at h
      obtain ⟨rfl,ht⟩ := h
      rw [ih bs ht]

def hashList (enc : Encoding (Option α) D Block) (C : Block → D) (m : List α) : D :=
  root enc C (listTree m)

theorem list_collision (enc : Encoding (Option α) D Block) (C : Block → D)
    (a b : List α) (hne : a ≠ b) (h : hashList enc C a = hashList enc C b) :
    ∃ x y, x ≠ y ∧ C x = C y :=
  root_collision enc C (listTree a) (listTree b) (fun e => hne (listTree_inj a b e)) h

end PheroHash.Research.HashTree
