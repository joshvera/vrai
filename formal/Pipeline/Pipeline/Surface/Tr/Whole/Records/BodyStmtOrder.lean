import Pipeline.Surface.Tr.Whole.Records.BodyStmtEquality

/-! F0019, #440. Ordering compares integers and bit-vectors or tests
set inclusion under the translator's generated binder. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands
open BodyExpr (NumericRead)
open BodyHistory (bindRun)
open Front (lay layDepth)

variable {st b z u : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {depth d n i : Nat}
  {v y p h : V} {σ τ : Ty} {w : Option Check.Ty} {s : Span}
  {x l r : SExpr} {op : BinaryOp} {mark : Option (Nat × Nat × Nat)}

def Ordered (σ : Ty) := σ = .int ∨ (∃ t, σ = .set t) ∨ ∃ s w, σ = .bv s w

private theorem orderedResult
    (run : (Check.binaryValuesAt (d+1) .le p h s).run b = .ok (v,z)) :
    z = b ∧ v.ty = .bool ∧ ∀ {st σ}, lay st layDepth p.ty = some σ → Ordered σ := by
  rw [Check.binaryValuesAt.eq_def] at run
  cases ty : p.ty <;> rw [ty] at run
  all_goals
    simp only [Check.isBv,Check.isDecimal,Check.isInt,Bool.false_or,Bool.true_or,
      Bool.false_eq_true,↓reduceIte] at run
  all_goals first
    | solve
      | obtain ⟨_,_,fail,_⟩ := bindRun run
        obtain ⟨_,_,_,bad⟩ := bindRun fail
        contradiction
    | cases run
      refine ⟨rfl,rfl,?_⟩
      intro st σ layout
      first
        | obtain ⟨_,eq,_⟩ := BodyExpr.setLayout layout; exact .inr (.inl ⟨_,eq⟩)
        | exact .inr (.inr (BodyExpr.bitsLayout layout rfl))
        | cases layout <;> exact .inl rfl

theorem orderRun (run : (Check.exprBodyAt (d+1) (.mk (.binary .le l r) s) w).run b = .ok (v,z)) :
    ∃ i p h, d = i+3 ∧ v.ty = .bool ∧ (Check.pairAt (i+1) l r).run b = .ok ((p,h),z) ∧
      ∀ {st σ}, lay st layDepth p.ty = some σ → Ordered σ := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  cases d with
  | zero => rw [Check.binaryAt] at run; contradiction
  | succ d =>
    rw [Check.binaryAt.eq_def] at run
    have direct : (Check.defaultBinaryAt d .le l r w s).run b = .ok (v,z) := run
    cases d with
    | zero => rw [Check.defaultBinaryAt] at direct; contradiction
    | succ d =>
      rw [Check.defaultBinaryAt.eq_def] at direct
      have pair : (Check.pairAt d l r >>= fun pq =>
          Check.binaryValuesAt d .le pq.1 pq.2 s).run b = .ok (v,z) := direct
      obtain ⟨⟨p,h⟩,a,first,last⟩ := bindRun pair
      cases d with
      | zero => rw [Check.pairAt] at first; contradiction
      | succ i =>
        obtain ⟨rfl,out,form⟩ := orderedResult (p := p) (h := h) last
        exact ⟨_,_,_,rfl,out,first,form⟩

private theorem tyAtRead (read : NumericRead c s σ) : c.tyAt s = .ok σ := by
  unfold NumericRead at read
  unfold Cx.tyAt Cx.checkTy
  cases hit : c.tyAtRec c.unit s <;> rw [hit] at read
  · contradiction
  · rename_i t
    simp only [pure_bind,Cx.lay]
    change lay c.st layDepth t = some σ at read
    rw [read]
    rfl

theorem orderTerms (kind : Ordered σ) (rl : NumericRead c l.sp σ) (rr : NumericRead c r.sp σ)
    (left : Side.ordered.term q c Γ n l σ) (right : ∃ a, trAt n .empty Γ c σ r = .ok a) :
    ∃ a, trBinary (n+1) .empty Γ c .le l r = .ok ⟨.bool,a⟩ := by
  obtain ⟨y,rhs⟩ := right
  have read := tyAtRead rl
  unfold NumericRead at rl rr
  rw [trBinary,bvAt,bvAt,rl,rr]
  rcases kind with rfl | ⟨t,rfl⟩ | ⟨sign,width,rfl⟩
  · obtain ⟨x,lhs⟩ := left
    simp only [lhs,rhs,read,Bind.bind,Except.bind]
    exact ⟨_,rfl⟩
  · obtain ⟨x,lhs⟩ := left
    have distinct : c.temp "subsetS" ≠ c.temp "subsetX" := by
      intro eq
      have letter := congrArg (fun v : String => v.toList[7]?) eq
      simp only [Cx.temp,generated,String.toList_append] at letter
      cases letter
    let Δ := (Γ.extend (c.temp "subsetS") (.set t)).extend (c.temp "subsetX") t
    obtain ⟨a,first⟩ := Guard.variableRead (Φ := .empty) (Γ := Δ)
      (x := c.temp "subsetX") (ξ := t) (by simp [Δ,TyEnv.extend])
    obtain ⟨b,second⟩ := Guard.variableRead (Φ := .empty) (Γ := Δ)
      (x := c.temp "subsetS") (ξ := .set t) (by simp [Δ,TyEnv.extend,distinct])
    simp only [lhs,rhs,read,Bind.bind,Except.bind,first,second]
    exact ⟨_,rfl⟩
  · obtain ⟨x,lhs⟩ := left
    rw [show (some (sign,width) <|> some (sign,width)) = some (sign,width) from rfl]
    simp only [lhs,rhs]
    exact ⟨_,rfl⟩

def OrderChildren (depth : Nat) (a : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (l r : SExpr) : Prop :=
  ∀ {z p h}, (Check.pairAt (d+1) l r).run b = .ok ((p,h),z) →
    SiblingChildren .ordered a Γ depth n d b l r z

theorem rhsOrder (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.binary .le l r) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.binary .le l r) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : OrderChildren depth { c with met := mark } Γ (n - charge c s - 2) (d-6) b l r) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.binary .le l r) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,_,q,scanner,_,ok⟩ := operandScan mark fresh frame seen
  have left : expected depth q (n - charge q s - 2) l = .ok () :=
    Edge.passes (d := depth) (child := .expected q (n - charge q s - 2) l)
      (k := .binary .le l r) (.binary (by decide)) (.left (atType := true)) ok
  have right : expected depth q (n - charge q s - 2) r = .ok () :=
    Edge.passes (d := depth) (child := .expected q (n - charge q s - 2) r)
      (k := .binary .le l r) (.binary (by decide)) (.right (atType := true)) ok
  have room := expectedRoom left
  have cost : charge q s = charge c s := by rw [scanner]; rfl
  rw [cost] at room left right
  apply wrap (c := a) skip room
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨j,p,h,rfl,ty,pair,ordered⟩ := orderRun body
    rw [ty] at intrinsic
    cases intrinsic
    obtain ⟨_,layout,rl,rr,lhs,rhs⟩ := siblingTerms (side := .ordered) (i := depth)
      (n := n - charge c s - 2) (siblings pair) caller scanner left right (children pair)
    exact orderTerms (ordered layout) rl rr lhs rhs

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
