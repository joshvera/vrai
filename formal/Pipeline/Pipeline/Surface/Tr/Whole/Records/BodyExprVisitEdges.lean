import Pipeline.Surface.Tr.Whole.Records.BodyExprVisitScan
import Pipeline.Surface.Tr.Whole.Records.BodyExprReplay

/-! F0019, #440. Recover child scans using the recorded checker input
at each expression visit and the allowance inherited from its parent. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface BodyLimits BodyStmt

namespace VisitScan
variable {st b a z : Check.St} {rs : RequestRoots st} {c : Cx} {x e : SExpr}
  {w : Option Check.Ty} {i d n m : Nat} {s : Span} {y : Check.V} {τ : TypedTLA.Ty}

/-- The extra allowance of direct set translation is harmless even
when the element itself contains calls, matches or nested blocks. -/
theorem argument {kind t} (selected : roots st = .ok rs)
    (parent : ValuePath rs c i b (.mk kind s) w (n+1))
    (seen : VisitScan c (n+1) (.mk kind s)) (plain : c.wantAtRec c.unit s = none)
    (pos : Slot c s i b kind w n d a x t m)
    (run : (Check.exprAt d x t).run a = .ok (y,z))
    (layout : Front.lay st Front.layDepth y.ty = some τ) (visit : ¬ BVLiteral τ x) :
    VisitScan c (m-1) x := by
  obtain ⟨_,scan⟩ := seen.composite pos.nonliteral
  obtain ⟨_,ok,le,_⟩ := pos.scanBudget plain scan
  exact checkedChild (n := m) selected (.argument parent plain pos run layout visit)
    (pos.enclosed parent run) run layout visit (Growth.expectedMore le ok)

/-- An unhinted unsuffixed literal has Int layout. The scanner cannot
skip its value walk as an immediate fixed-width literal. -/
theorem unhinted (selected : roots st = .ok rs)
    (path : ValuePath rs c i b x none m) (site : Enclosed rs c i b x none) :
    Failure.immediate c x = false := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨v,u,run⟩ := site.checked
  have exclude (ty : v.ty = .int) {sg width} (hit : typed c x.sp = some (.bv sg width)) : False := by
    have read := site.immediateLayout checked selected (path.facts selected).caller path.owner
      run (τ := .int) (by rw [ty]; rfl)
    unfold typed at hit
    unfold RecordedLayout at read
    obtain ⟨t,slot,layout⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,bad⟩ := bitsLayout layout (Option.some.inj (slot.symm.trans hit))
    contradiction
  obtain ⟨kind,sp⟩ := x
  unfold Failure.immediate
  simp only [_root_.Surface.Expr.k]
  split
  · rename_i hit
    exact False.elim (exclude (ReplayOperand.intSource .free run) hit)
  · rename_i hit
    exact False.elim (exclude (ReplayOperand.negSource .free run) hit)
  · rfl

theorem component {j js} (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.component x j js) s) w (n+1))
    (seen : VisitScan c (n+1) (.mk (.component x j js) s)) (plain : c.wantAtRec c.unit s = none) :
    VisitScan c (n-1) x := by
  obtain ⟨h,scan⟩ := seen.composite (by intro lit; cases lit)
  obtain ⟨_,_,flow⟩ := splitRun scan
  obtain ⟨_,_,arg⟩ := splitRun flow
  change AtTypeScan h c (n+1 - Failure.charge c s - 1) x at arg
  rw [show n+1 - Failure.charge c s - 1 = n by simp [Failure.charge,plain]] at arg
  exact regular arg (unhinted selected (.component path plain)
    (path.anchored.single .component (by simp)))

theorem stored {f} (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.field x f) s) w (n+1))
    (seen : VisitScan c (n+1) (.mk (.field x f) s)) (plain : c.wantAtRec c.unit s = none)
    (field : c.resAtRec c.unit f.span = none) : VisitScan c (n-1) x := by
  obtain ⟨h,scan⟩ := seen.composite (by intro lit; cases lit)
  obtain ⟨_,_,flow⟩ := splitRun scan
  obtain ⟨_,_,children⟩ := splitRun flow
  obtain ⟨_,dispatch,passed⟩ := splitRun children
  obtain ⟨q,read,ret⟩ := splitRun dispatch
  change resolution c f.span = .ok q at read
  have eq : q = none := by
    simp only [resolution,resolved,field,Bind.bind,Except.bind,pure,Except.pure] at read
    repeat' first | contradiction | split at read | (cases read; rfl)
  subst q
  cases ret
  change AtTypeScan h c (n+1 - Failure.charge c s - 1) x at passed
  rw [show n+1 - Failure.charge c s - 1 = n by simp [Failure.charge,plain]] at passed
  exact regular passed (unhinted selected (.stored path plain field) path.anchored.field)

open BodyLayout (valueBudget)
open BodyLayout.ValueOperands (Form)

/-- Keep the scanner context and depth when opening a value plan. -/
theorem operands {kind} (form : Form kind)
    (seen : VisitScan c n (.mk kind s)) (other : ¬ ScanLiteral kind)
    (plain : c.wantAtRec c.unit s = none) :
    ∃ q : ScanCx, q.toCx = c ∧ ∃ j,
      (BodyLayout.ValueOperands.plan q (n-1) kind).run j q s = .ok () ∧
      (∀ k x, Failure.expected j q k x = .ok () → AtTypeScan j c k x) ∧
      (∀ k x, Failure.visit j q k (.value x) = .ok () → Scanned j c k (.value x)) := by
  obtain ⟨j,scan⟩ := seen.composite other
  obtain ⟨q,same,job,atType,_⟩ := BodyRecords.contextOf c
  have ok := (job _ _ _).mpr scan
  obtain ⟨clean,room⟩ := Failure.valueSite ok
  rw [form.run (s := s) clean room,show valueBudget q n s = n-1 by
    simp [valueBudget,Failure.charge,same,plain]] at ok
  exact ⟨q,same,j,ok,fun _ _ => (atType _ _ _).mp,fun _ _ => (job _ _ _).mp⟩

theorem intChild (selected : roots st = .ok rs)
    (path : ValuePath rs c i b e (some .int) (n-1))
    (enclosed : Enclosed rs c i b e (some .int)) (ok : AtTypeScan d c n e) :
    VisitScan c (n-1) e := by
  obtain ⟨_,_,run⟩ := enclosed.checked
  obtain ⟨_,_,_,_,saved⟩ := traceExpr run
  exact checkedChild selected path enclosed run saved.intLayout (by intro lit; cases lit) ok

theorem endpoint {lo hi incl} (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.range lo hi incl) s) w n)
    (seen : VisitScan c n (.mk (.range lo hi incl) s)) (plain : c.wantAtRec c.unit s = none)
    (pos : (e = lo ∧ a = b) ∨
      (e = hi ∧ ∃ v, (Check.exprAt i lo (some .int)).run b = .ok (v,a))) :
    VisitScan c (n-2) e := by
  obtain ⟨q,_,j,ok,expected,_⟩ := operands .range seen (by intro lit; cases lit) plain
  obtain ⟨_,left,right⟩ := splitRun ok
  rw [show n-2 = n-1-1 by omega]
  refine intChild (n := n-1) (d := j) selected (.endpoint path plain pos)
    (path.anchored.endpoint pos) (expected _ _ ?_)
  rcases pos with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact left
  · exact right

theorem negated (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.unary .not x) s) w n)
    (seen : VisitScan c n (.mk (.unary .not x) s)) (plain : c.wantAtRec c.unit s = none) :
    VisitScan c (n-2) x := by
  obtain ⟨q,_,j,ok,expected,_⟩ := operands .unary seen (by intro lit; cases lit) plain
  simp only [BodyLayout.ValueOperands.plan,BodyLayout.ValueOperands.Plan.run] at ok
  split at ok
  · contradiction
  rw [show n-2 = n-1-1 by omega]
  exact regular (expected (n-1) x ok)
    (unhinted selected (.negated path plain) (path.anchored.single .unary (by simp)))

theorem minus (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.unary .neg x) s) w n)
    (seen : VisitScan c n (.mk (.unary .neg x) s)) (plain : c.wantAtRec c.unit s = none)
    (run : (Check.exprAt i x none).run b = .ok (y,a))
    (other : ∀ k, x.k ≠ .int k) : VisitScan c (n - minusCost x) x := by
  have ordinary : ∀ k, ExprKind.unary .neg x ≠ .unary .neg (.mk (.int k) x.sp) := by
    intro k eq
    cases x with | mk kind sp => cases eq; exact other k rfl
  have nonlit : ¬ ScanLiteral (.unary .neg x) := by
    intro h; cases h; exact other _ rfl
  have off := unhinted selected (.minus path plain run other) (path.anchored.single .unary ordinary)
  obtain ⟨q,_,j,ok,expected,value⟩ := operands .unary seen nonlit plain
  simp only [BodyLayout.ValueOperands.plan] at ok
  unfold minusCost
  split at ok <;> rename_i h
  · exact False.elim (other _ h)
  · rw [h]; exact .value (value (n-1) x ok)
  · split
    · exact False.elim (h _ (by assumption))
    rw [show n-2 = n-1-1 by omega]
    exact regular (expected (n-1) x ok) off

end VisitScan
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
