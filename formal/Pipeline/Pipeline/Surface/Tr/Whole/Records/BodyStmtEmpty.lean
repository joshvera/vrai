import Pipeline.Surface.Tr.Whole.Records.BodyStmtLeaves
import Pipeline.Surface.Tr.Whole.Records.BodyCollection

/-! F0019, #440. Empty initializer lists pay for their terminator.
Set syntax may also denote a map. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned)
open BodyLimits.Failure (visit charge)
open BodyLayout (CollectionLiteral valueBudget)
open Front (lay layDepth)

variable {st z u : St} {Γ : TyEnv} {c : Cx} {d n : Nat} {e : SExpr}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s : Span}

inductive EmptyRhs : ExprKind → Prop where
  | tuple : EmptyRhs (.tuple [])
  | set : EmptyRhs (.set [])
  | seq : EmptyRhs (.seq [])
  | map : EmptyRhs (.map [])

private theorem literalScan {depth : Nat} {a : CollectionLiteral}
    (read : BodyExpr.NumericRead c s σ)
    {b : BodyLimits.ScanCx} (eq : b.toCx = scanCx c)
    (ok : visit (depth+1) b n (.value (.mk a.kind s)) = .ok ()) :
    a.count < n - charge c s - 1 ∧
      ∀ seq, a.requiresType = some seq →
       (match seq, some σ with
        | true, some (.seq _) | false, some (.set _) | false, some (.map ..) => true
        | _, _ => false) = true := by
  constructor
  · have enough : a.count < valueBudget b n s :=
      Nat.lt_of_not_ge fun h => (CollectionLiteral.Issue.spent (a := a) h).rejects (d := depth) ok
    unfold valueBudget at enough
    rw [eq] at enough
    exact enough
  intro seq requires
  unfold BodyExpr.NumericRead at read
  cases h : c.tyAtRec c.unit s with
  | none => rw [h] at read; contradiction
  | some t =>
    rw [h] at read
    change lay c.st layDepth t = some σ at read
    have typed : BodyLimits.typed b s = some t := by rw [eq]; exact h
    have fits : CollectionLiteral.fits seq b t = true := by
      cases test : CollectionLiteral.fits seq b t with
      | true => rfl
      | false =>
        exact False.elim ((CollectionLiteral.Issue.wrongType (a := a)
          requires typed test).rejects (d := depth) ok)
    have same : b.st = c.st := by rw [eq]; rfl
    unfold CollectionLiteral.fits at fits
    rw [same,read] at fits
    exact fits

private theorem mapShape
    (run : (Check.exprBodyAt (d+1) (.mk (.map []) s) w).run z = .ok (v,u))
    (layout : lay st layDepth v.ty = some σ) : ∃ κ υ, σ = .map κ υ := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k,List.forIn_nil,pure_bind,List.head?_nil] at run
  split at run
  · cases run
    change lay st layDepth (.map _ _) = some σ at layout
    rw [show layDepth = (layDepth-1)+1 from rfl,lay] at layout
    simp only [Bind.bind,Option.bind] at layout
    split at layout
    · contradiction
    simp only [] at layout
    split at layout
    · contradiction
    cases layout
    exact ⟨_,_,rfl⟩
  · contradiction

private def EmptyLayout (σ : Ty) : ExprKind → Prop
  | .tuple [] => σ = Front.tupTy []
  | .map [] => ∃ κ υ, σ = .map κ υ
  | .seq [] => ∃ τ, σ = .seq τ
  | .set [] => (∃ τ, σ = .set τ) ∨ ∃ κ υ, σ = .map κ υ
  | _ => False

private theorem emptyLayout {depth : Nat} {k : ExprKind} (empty : EmptyRhs k)
    (read : BodyExpr.NumericRead c s σ)
    {q : BodyLimits.ScanCx} (eq : q.toCx = scanCx c)
    (seen : visit (depth+1) q n (.value (.mk k s)) = .ok ())
    (run : (Check.exprBodyAt (d+1) (.mk k s) w).run z = .ok (v,u))
    (layout : lay st layDepth v.ty = some σ) :
    1 < n - charge c s ∧ EmptyLayout σ k := by
  have room {a : CollectionLiteral} (ok : visit (depth+1) q n (.value (.mk a.kind s)) = .ok ()) :
      1 < n - charge c s := by
    have := (literalScan (a := a) read eq ok).1
    omega
  cases empty with
  | tuple =>
    refine ⟨room (a := .values .tuple []) seen,?_⟩
    rw [Check.exprBodyAt.eq_def] at run
    simp only [_root_.Surface.Expr.k] at run
    change Except.ok (ε := Check.Diag)
      (({ ty := .tuple [], plain := .pack [] } : V),z) = .ok (v,u) at run
    cases run
    cases layout
    rfl
  | map => exact ⟨room (a := .pairs []) seen,mapShape run layout⟩
  | seq =>
    refine ⟨room (a := .values .seq []) seen,?_⟩
    have fits := (literalScan (a := .values .seq []) read eq seen).2 true rfl
    cases σ <;> try contradiction
    exact ⟨_,rfl⟩
  | set =>
    refine ⟨room (a := .values .set []) seen,?_⟩
    have fits := (literalScan (a := .values .set []) read eq seen).2 false rfl
    cases σ <;> try contradiction
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,_,rfl⟩

private theorem emptyTerm {k : ExprKind} (empty : EmptyRhs k)
    (skip : c.wantAtRec c.unit s = none ∨ c.met = some (c.unit,s.lo,s.hi))
    (read : BodyExpr.NumericRead c s σ) (shape : EmptyLayout σ k) :
    ∃ t, tr (n+2) .empty Γ c (.mk k s) = .ok ⟨σ,t⟩ := by
  have typed : c.tyAt s = .ok σ := by
    unfold BodyExpr.NumericRead at read
    cases h : c.tyAtRec c.unit s with
    | none => rw [h] at read; contradiction
    | some t =>
      rw [h] at read
      change lay c.st layDepth t = some σ at read
      simp [Cx.tyAt,Cx.checkTy,Cx.lay,h,read,pure,Except.pure,Bind.bind,Except.bind]
  have bypass : c.wantAtRec c.unit s = none ∨
      (∃ dst, c.wantAtRec c.unit s = some dst ∧ (c.met != some (c.unit,s.lo,s.hi)) = false) := by
    cases h : c.wantAtRec c.unit s with
    | none => exact .inl rfl
    | some dst => exact .inr ⟨dst,rfl,by simp [skip.resolve_left (by simp [h])]⟩
  cases empty <;> simp only [EmptyLayout] at shape
  case' tuple => subst σ
  case' map => obtain ⟨_,_,rfl⟩ := shape
  case' seq => obtain ⟨_,rfl⟩ := shape
  case' set => rcases shape with ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  all_goals
    rcases bypass with eq | ⟨_,eq,off⟩ <;>
      simp only [tr, *, Bool.false_eq_true,↓reduceIte,trList,trEntries,trListAt,
        Bind.bind,Except.bind] <;> exact ⟨_,rfl⟩

/-- The same literal works unmarked or as the recursive call under
a recorded destination. The scan has already charged that conversion. -/
theorem visitedEmpty {depth j : Nat} {m : Option (Nat × Nat × Nat)}
    (empty : EmptyRhs e.k)
    (skip : c.wantAtRec c.unit e.sp = none ∨ m = some (c.unit,e.sp.lo,e.sp.hi))
    (run : (Check.exprAt d e w).run z = .ok (v,u))
    (read : BodyExpr.NumericRead c e.sp σ)
    {q : BodyLimits.ScanCx} (eq : q.toCx = scanCx c)
    (seen : visit (depth+1) q n (.value e) = .ok ()) (layout : lay st layDepth v.ty = some σ)
    (enough : n - charge c e.sp ≤ j) :
    ∃ t, tr j .empty Γ { c with met := m } e = .ok ⟨σ,t⟩ := by
  obtain ⟨k,s⟩ := e
  obtain ⟨i,raw,mid,_,trace⟩ := BodyExpr.traceExpr run
  cases i with
  | zero =>
    have bad := trace.body
    rw [Check.exprBodyAt] at bad
    contradiction
  | succ i =>
    obtain ⟨room,shape⟩ := emptyLayout (c := c) (n := n) (s := s) empty read eq seen
      trace.body (trace.intrinsicLayout.trans layout)
    change n - charge c s ≤ j at enough
    rw [show j = j - 2 + 2 by omega]
    exact emptyTerm empty skip read shape

theorem rhsEmpty {depth : Nat} {m : Option (Nat × Nat × Nat)}
    (empty : EmptyRhs e.k)
    (skip : c.wantAtRec c.unit e.sp = none ∨ m = some (c.unit,e.sp.lo,e.sp.hi))
    (run : (Check.exprAt d e w).run z = .ok (v,u))
    (frame : BodyExpr.Frame st z Γ c) (slot : TypeWrite.Survives c u e.sp)
    (seen : Scanned (depth+1) (scanCx c) n (.value e)) (layout : lay st layDepth v.ty = some σ) :
    ∃ t, tr (n - charge c e.sp) .empty Γ { c with met := m } e = .ok ⟨σ,t⟩ := by
  have scan : ∃ q : BodyLimits.ScanCx, q.toCx = scanCx c ∧
      visit (depth+1) q n (.value e) = .ok () := by
    unfold Scanned at seen
    exact ⟨_,rfl,seen⟩
  obtain ⟨_,eq,ok⟩ := scan
  exact visitedEmpty empty skip run (rhsNumericRead run frame slot layout) eq ok layout (Nat.le_refl _)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
