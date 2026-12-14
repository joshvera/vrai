import Pipeline.Surface.Tr.FragmentBranchTree

/-! # Experimental F0019 / #248, variant returns under mixed lexical bindings -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Branch
open _root_.Surface Variant

/-- A shared traversal. Indexing the terminal expression separately lets
an integer block use the same recursion at its initializers and tail. -/
inductive Walk {α : Type} (A : SortTy → SExpr → TraceEnd) (K : α → TraceEnd) :
    α → Env → List SStmt → List Mark → List Mark → Nat → Prop where
  | done {e ρ n ps ws} (tail : K e ρ ps ws n) : Walk A K e ρ [] ps ws n
  | step (b : Sequential.Binding) {e ρ n σ xs us ps ws ss a}
      (name : one ⟨[b.binder],b.lhs⟩ = some b.binder.text)
      (init : A σ b.value ρ xs us a)
      (rest : Walk A K e ((b.binder.text,σ) :: ρ) ss ps ws n) :
      Walk A K e ρ (b.stmt :: ss) (xs ++ ps) (us ++ ws) (max a n + 1)

/-- The flag permits integer reads. Old tag-only traversals need no
integer lookup invariant on their incoming environment. A copy costs
two units for translation through trPath, but writes one mark. -/
inductive Entry (copies : Bool) (I : Init) : SortTy → SExpr → TraceEnd where
  | variant {o e ρ ps ws n} (value : I o e ρ ps ws n) : Entry copies I (.tag o) e ρ ps ws n
  | literal (v : Int) (sp : Span) {ρ} :
      Entry copies I .int (.mk (.int v) sp) ρ [.number sp] [.number sp] 1
  | copy (r : LocalRef) {ρ} (enabled : copies = true) (hit : ρ.lookup r.use.text = some .int) :
      Entry copies I .int r.name ρ [.copy r] [.copy r] 2
  | block {ss e p sp ρ ps ws n}
      (body : Walk (Entry copies I) (Entry copies I .int) e ρ ss ps ws n) :
      Entry copies I .int (.mk (.block (.mk ss e p)) sp) ρ
        (.number sp :: ps) (ws ++ [.number sp]) (n+2)

/-- A fixed continuation needs only a unit index. The recursive block
constructor instead indexes its continuation by the actual tail. -/
abbrev Line (copies : Bool) (I : Init) (K : TraceEnd) :=
  Walk (Entry copies I) (fun _ : Unit => K) ()

/-- Only a variant can reach the terminal. Numeric steps extend the
environment of the suffix without changing the enclosing result sort. -/
def Tree (copies : Bool) (s : Schema) : Nat → Bool → Init
  | 0 => fun _ _ _ _ _ _ _ => False
  | d+1 => fun sel o e ρ ps ws n =>
      (∃ m, Atom s ρ sel e o m ∧ ps = [m] ∧ ws = [m] ∧ n = 1) ∨
      ∃ ss t p sp qs us a, e = .mk (.block (.mk ss t p)) sp ∧
        Line copies (Tree copies s d false) (Tree copies s d sel o t) ρ ss qs us a ∧
        ps = .root o sp :: qs ∧ ws = us ++ [.root o sp] ∧ n = a+1

variable {s : Schema} {ρ : Env} {ss : List SStmt} {ps ws : List Mark}
  {n d : Nat} {e : SExpr} {sel copies : Bool} {o : String}

theorem Walk.line {I K}
    (c : Walk (Entry copies I) K e ρ ss ps ws n) :
    Line copies I (K e) ρ ss ps ws n := by
  induction c with
  | done t => exact .done t
  | step b name value _ ih => exact .step b name value ih

theorem Line.atTail {I K}
    (c : Line copies I (K e) ρ ss ps ws n) :
    Walk (Entry copies I) K e ρ ss ps ws n := by
  unfold Line at c
  generalize eq : () = z at c
  clear eq
  induction c with
  | done t => exact .done t
  | step b name value _ ih => exact .step b name value ih

theorem Spine.line {I J K L} (c : Spine I K ρ ss ps ws n)
    (init : ∀ {o e ρ ps ws n}, I o e ρ ps ws n → J o e ρ ps ws n)
    (tail : ∀ {ρ ps ws n}, K ρ ps ws n → L ρ ps ws n) :
    Line false J L ρ ss ps ws n := by
  induction c with
  | done t => exact .done (tail t)
  | step b name value _ ih => exact .step b name (.variant (init value)) ih

theorem Value.tree (v : Value s d sel o e ρ ps ws n) : Tree false s d sel o e ρ ps ws n := by
  induction d generalizing sel o e ρ ps ws n with
  | zero => contradiction
  | succ d ih =>
    rcases v with atom | ⟨_,_,_,_,_,_,_,rfl,c,rfl,rfl,rfl⟩
    · exact Or.inl atom
    exact Or.inr ⟨_,_,_,_,_,_,_,rfl,c.line (fun t => ih t) (fun t => ih t),rfl,rfl,rfl⟩

theorem Entry.perm {I σ} (v : Entry copies I σ e ρ ps ws n)
    (init : ∀ {o e ρ xs us i}, I o e ρ xs us i → xs.Perm us) : ps.Perm ws := by
  induction v using Entry.rec (motive_2 := fun _ _ _ xs us _ _ => xs.Perm us) with
  | variant v => exact init v
  | literal | copy => exact .refl _
  | block _ ih => exact (ih.cons _).trans (List.perm_append_comm (l₁ := [_]))
  | done _ ih => exact ih
  | step _ _ _ _ x y => exact x.append y

theorem Line.perm {I K} (c : Line copies I K ρ ss ps ws n)
    (init : ∀ {o e ρ xs us i}, I o e ρ xs us i → xs.Perm us)
    (tail : ∀ {ρ xs us i}, K ρ xs us i → xs.Perm us) : ps.Perm ws := by
  unfold Line at c
  generalize eq : () = z at c
  clear eq
  induction c with
  | done t => exact tail t
  | step b _ value _ ih => exact (value.perm init).append ih

theorem Tree.perm (v : Tree copies s d sel o e ρ ps ws n) : ps.Perm ws := by
  induction d generalizing sel o e ρ ps ws n with
  | zero => contradiction
  | succ d ih =>
    rcases v with ⟨_,_,rfl,rfl,_⟩ | ⟨_,_,_,sp,_,_,_,_,c,rfl,rfl,_⟩
    · exact .refl _
    have sub := c.perm (fun t => ih t) (fun t => ih t)
    exact (sub.cons _).trans (List.perm_append_comm (l₁ := [Mark.root o sp]))

end Pipeline.Surface.Tr.Fragment.TypedChain.Branch
