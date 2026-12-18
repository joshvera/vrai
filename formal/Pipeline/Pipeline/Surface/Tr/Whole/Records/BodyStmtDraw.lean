import Pipeline.Surface.Tr.Whole.Records.BodyStmtPicks
import Pipeline.Surface.Tr.Whole.Records.BodyStmtTypes

/-! F0019, #440. Recover both operands of a maps draw from the committed
check. They have no expected type, even for an annotated choice. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Picks
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open BodyLimits (Scanned PicksScan)
open Front (lay layDepth)

variable {d n : Nat} {st b z u : St} {e keys vals : SExpr} {w : Option Check.Ty}
  {a : V} {t : Check.Ty} {c : Cx}

private theorem call {pos path fn x y sp}
    (run : (Check.callExprAt d (.mk (.path ⟨[⟨"maps",pos⟩],path⟩) fn)
      [.mk x keys,.mk y vals] w sp).run b = .ok (a,u)) :
    ∃ i p m q k v, d = i+1 ∧
      (Check.exprAt i keys none).run b = .ok (p,m) ∧
      (Check.exprAt i vals none).run m = .ok (q,u) ∧
      p.ty = .set k ∧ q.ty = .set v ∧ a.ty = .set (.map k v) := by
  cases d with
  | zero => rw [Check.callExprAt.eq_def] at run; contradiction
  | succ i =>
    rw [Check.callExprAt.eq_def] at run
    dsimp -zeta only [Expr.k,Expr.sp] at run
    obtain ⟨_,_,unit,run⟩ := bindRun run
    cases unit
    obtain ⟨_,m,scalar,run⟩ := bindRun run
    have same : m = b := by
      simp only [Check.scalarType?,StateT.run_bind,StateT.run_get,Check.q,Check.unit,
        pure_bind,StateT.run_pure] at scalar
      split at scalar <;> cases scalar <;> rfl
    subst m
    split at run
    · contradiction
    dsimp only [Check.pathText] at run
    obtain ⟨_,_,positional,run⟩ := bindRun run
    cases x <;> cases y <;> try contradiction
    cases positional
    obtain ⟨p,m,left,run⟩ := bindRun run
    obtain ⟨q,u',right,run⟩ := bindRun run
    split at run <;> try contradiction
    cases run
    exact ⟨i,p,m,q,_,_,rfl,left,right,by assumption,by assumption,rfl⟩

/-- Keep the intermediate state. Coercion at the outside of the
call may change the checked map type, but never its layout. -/
theorem inputs (shape : Maps e keys vals)
    (run : (Check.exprAt d e w).run b = .ok (a,u)) (set : a.ty = .set t) :
    ∃ i p m q z k v, d = i+4 ∧
      (Check.exprAt i keys none).run b = .ok (p,m) ∧
      (Check.exprAt i vals none).run m = .ok (q,z) ∧
      p.ty = .set k ∧ q.ty = .set v ∧ Check.compatible (.map k v) t = true ∧
      ∃ raw, BodyExpr.Trace (i+2) b e w raw z a u := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := shape
  obtain ⟨j,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  cases j with
  | zero => rw [Check.exprBodyAt.eq_def] at body; contradiction
  | succ j =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k,Expr.sp] at body
    obtain ⟨i,p,m,q,k,v,rfl,left,right,hk,hv,rawTy⟩ := call body
    refine ⟨i,p,m,q,mid,k,v,rfl,left,right,hk,hv,?_,raw,trace⟩
    have comp : Check.compatible raw.ty a.ty = true := by
      rw [trace.resultEq]
      cases w with
      | none => exact TypeWrite.compatibleSelf _
      | some r => exact TypeWrite.coerced (trace.accepts r rfl)
    rw [set,rawTy,Check.compatible.eq_def] at comp
    split at comp
    · rename_i eq
      cases eq_of_beq eq
      exact TypeWrite.compatibleSelf _
    · exact comp

theorem scans (seen : PicksScan c n keys vals) :
    Scanned 1000 c (n-1) (.value keys) ∧ Scanned 1000 c (n-1) (.value vals) := by
  unfold PicksScan at seen
  obtain ⟨_,left,rest⟩ := BodyLimits.splitRun seen
  obtain ⟨_,right,_⟩ := BodyLimits.splitRun rest
  exact ⟨left,right⟩

theorem setLayout {σ} (layout : lay st layDepth (.set t) = some σ) :
    ∃ τ, σ = .set τ ∧ lay st layDepth t = some τ := by
  rw [show layDepth = (layDepth-1)+1 from rfl,lay] at layout
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at layout
  obtain ⟨τ,hit,rfl⟩ := layout
  exact ⟨τ,rfl,BodyExpr.layoutMore (by omega) hit⟩

theorem mapLayout {k v κ υ} (comp : Check.compatible (.map k v) t = true)
    (left : lay st layDepth (.set k) = some (.set κ))
    (right : lay st layDepth (.set v) = some (.set υ)) :
    lay st layDepth t = some (.map κ υ) := by
  rw [← BodyExpr.compatibleLayout comp]
  rw [show layDepth = (layDepth-1)+1 from rfl] at left right ⊢
  rw [lay.eq_def] at left right ⊢
  dsimp only at left right ⊢
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Ty.set.injEq] at left right
  obtain ⟨_,hk,rfl⟩ := left
  obtain ⟨_,hv,rfl⟩ := right
  rw [hk,hv]
  rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Picks
