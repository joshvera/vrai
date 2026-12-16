import Pipeline.Surface.Tr.Expr

/-! Experimental F0019 / #248. The four remaining comparison operators.
The rules accept translations of the immediate children in any function
and variable environment. The checker selects the overloaded branch. -/
namespace Pipeline.Surface.Tr.Fragment.Families.Comparisons
open _root_.Surface TypedTLA

variable {Φ : FnTyEnv} {Δ : TyEnv} {cx : Cx} {k : Nat} {l r : SExpr} {sp : Span}

structure Ordinary (cx : Cx) (sp : Span) (l r : SExpr) : Prop where
  plain : cx.wantAtRec cx.unit sp = none
  left : bvAt cx l.sp = none
  right : bvAt cx r.sp = none

/-- For disequality, the left operand determines the expected type
of the right. In particular this includes non-integer expressions. -/
theorem different {τ} {a b : Tm Φ Δ τ} (site : Ordinary cx sp l r)
    (left : tr k Φ Δ cx l = .ok ⟨τ,a⟩) (right : trAt k Φ Δ cx τ r = .ok b) :
    tr (k+2) Φ Δ cx (.mk (.binary .ne l r) sp) = .ok ⟨.bool,Tm.not (Tm.eq a b)⟩ := by
  rw [tr,site.plain]
  simp only [trBinary,site.left,site.right,left,Bind.bind,Except.bind,right]
  rfl

variable {a b : Tm Φ Δ .int}

theorem atMost (site : Ordinary cx sp l r) (number : cx.tyAt l.sp = .ok .int)
    (left : trAt k Φ Δ cx .int l = .ok a) (right : trAt k Φ Δ cx .int r = .ok b) :
    tr (k+2) Φ Δ cx (.mk (.binary .le l r) sp) = .ok ⟨.bool,Tm.le a b⟩ := by
  rw [tr,site.plain]
  simp only [trBinary,site.left,site.right,number,left,right]
  rfl

theorem greater (site : Ordinary cx sp l r)
    (left : trAt k Φ Δ cx .int l = .ok a) (right : trAt k Φ Δ cx .int r = .ok b) :
    tr (k+2) Φ Δ cx (.mk (.binary .gt l r) sp) = .ok ⟨.bool,Tm.lt b a⟩ := by
  rw [tr,site.plain]
  simp only [trBinary,site.left,site.right,left,right]
  rfl

theorem atLeast (site : Ordinary cx sp l r)
    (left : trAt k Φ Δ cx .int l = .ok a) (right : trAt k Φ Δ cx .int r = .ok b) :
    tr (k+2) Φ Δ cx (.mk (.binary .ge l r) sp) = .ok ⟨.bool,Tm.le b a⟩ := by
  rw [tr,site.plain]
  simp only [trBinary,site.left,site.right,left,right]
  rfl

/-- Either operand can select the fixed-width overload, including a
literal on the left whose width comes from the right. -/
theorem fixed {s w} {x y : Tm Φ Δ (.bv s w)}
    (plain : cx.wantAtRec cx.unit sp = none)
    (width : (bvAt cx l.sp <|> bvAt cx r.sp) = some (s,w))
    (left : trAt k Φ Δ cx (.bv s w) l = .ok x) (right : trAt k Φ Δ cx (.bv s w) r = .ok y) :
    tr (k+2) Φ Δ cx (.mk (.binary .ne l r) sp) = .ok ⟨.bool,Tm.not (Tm.eq x y)⟩ ∧
    tr (k+2) Φ Δ cx (.mk (.binary .le l r) sp) = .ok ⟨.bool,Tm.bvCmp false x y⟩ ∧
    tr (k+2) Φ Δ cx (.mk (.binary .gt l r) sp) = .ok ⟨.bool,Tm.bvCmp true y x⟩ ∧
    tr (k+2) Φ Δ cx (.mk (.binary .ge l r) sp) = .ok ⟨.bool,Tm.bvCmp false y x⟩ := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [tr,plain] <;> simp only [trBinary,width,left,right] <;> rfl

private theorem variableAt {x : Var} {τ : Ty} (h : Δ x = some τ) :
    varAt (Φ := Φ) (Γ := Δ) x τ = .ok ⟨.var x,.var h⟩ := by
  have hit : Tm.var (Φ := Φ) (Γ := Δ) x = .ok ⟨τ,⟨.var x,.var h⟩⟩ := by
    unfold Tm.var
    split
    · rename_i t ht
      rw [h] at ht
      cases ht
      rfl
    · rename_i ht
      exact False.elim (by simp [h] at ht)
  rw [varAt,hit]
  simp [STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

/-- Set inclusion binds the right set once. The left set must translate
under that binding. Both generated names are in scope in the membership test. -/
theorem subset {τ} {y : Tm Φ Δ (.set τ)}
    {x : Tm Φ (Δ.extend (cx.name "__s") (.set τ)) (.set τ)}
    (site : Ordinary cx sp l r) (set : cx.tyAt l.sp = .ok (.set τ))
    (right : trAt k Φ Δ cx (.set τ) r = .ok y)
    (left : trAt k Φ (Δ.extend (cx.name "__s") (.set τ)) cx (.set τ) l = .ok x) :
    tr (k+2) Φ Δ cx (.mk (.binary .le l r) sp) =
      .ok ⟨.bool,Tm.letIn (cx.name "__s") y (Tm.forallIn (cx.name "__x") x
        (Tm.mem (τ := τ) ⟨.var (cx.name "__x"),.var (by simp [TyEnv.extend])⟩
          ⟨.var (cx.name "__s"),.var (by simp [TyEnv.extend,Cx.name])⟩))⟩ := by
  let env := (Δ.extend (cx.name "__s") (.set τ)).extend (cx.name "__x") τ
  have xx : env (cx.name "__x") = some τ := by simp [env,TyEnv.extend]
  have ss : env (cx.name "__s") = some (.set τ) := by simp [env,TyEnv.extend,Cx.name]
  rw [tr,site.plain]
  simp only [trBinary,site.left,site.right,set,right,left,Bind.bind,Except.bind]
  erw [variableAt xx,variableAt ss]
  rfl

end Pipeline.Surface.Tr.Fragment.Families.Comparisons
