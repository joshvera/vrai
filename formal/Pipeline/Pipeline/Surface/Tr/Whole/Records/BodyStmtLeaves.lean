import Pipeline.Surface.Tr.Whole.Records.BodyStmtRhs
import Pipeline.Surface.Tr.Whole.Records.BodyExprCases
import Pipeline.Surface.Tr.Whole.Records.BodyExprDigits
import Pipeline.Surface.Tr.Whole.Records.BodyValueOperands

/-! F0019, #440. A let initializer outside the expression roots still
has its own checked frame, surviving type and value scan. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned)
open BodyLimits.Failure (visit charge valueSite)
open Front (lay layDepth)

variable {st z u : St} {Γ : TyEnv} {c : Cx} {d n : Nat} {e : SExpr}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s : Span}

theorem rhsNumericRead (run : (Check.exprAt d e w).run z = .ok (v,u))
    (frame : BodyExpr.Frame st z Γ c) (slot : TypeWrite.Survives c u e.sp)
    (layout : lay st layDepth v.ty = some σ) : BodyExpr.NumericRead c e.sp σ := by
  obtain ⟨t,read,compat,_⟩ := TypeWrite.agreement run frame.recording slot
  unfold BodyExpr.NumericRead
  rw [read,frame.finalState]
  exact (BodyExpr.compatibleLayout compat).trans layout

/-- The scanner names both successful leaves and leaves stopped by a
specific limit. The suffix guard supplies a separate magnitude check. -/
def RhsLeaf (e : SExpr) : Prop :=
  (∃ tag, BodyLimits.Failure.Leaf e.k tag) ∨ ∃ raw, e.k = .bitVec raw

private theorem allowedLeaf {k : ExprKind}
    (leaf : RhsLeaf (.mk k s))
    (seen : Scanned 1000 (scanCx c) n (.value (.mk k s))) :
    0 < n ∧ (BodyLimits.Failure.Leaf k none ∨ ∃ raw, k = .bitVec raw ∧ ∃ m, bvLitValue raw = some m) := by
  have scan : ∃ a : BodyLimits.ScanCx, visit (999+1) a n (.value (.mk k s)) = .ok () := by
    unfold Scanned at seen
    exact ⟨_,seen⟩
  obtain ⟨a,ok⟩ := scan
  obtain ⟨clean,room⟩ := valueSite (d := 999) ok
  refine ⟨Nat.zero_lt_of_lt room,?_⟩
  rcases leaf with ⟨tag,h⟩ | ⟨raw,eq⟩
  · cases tag with
    | none => exact .inl h
    | some tag =>
      obtain ⟨_,bad⟩ := BodyLimits.Failure.leafRun (d := 999) (e := .mk k s) h clean room
      rw [ok] at bad
      contradiction
  · change k = .bitVec raw at eq
    subst k
    refine .inr ⟨raw,rfl,BodyExpr.parsedMagnitude ?_⟩
    cases bad : BodyExpr.hasMagnitude raw with
    | true => rfl
    | false =>
      exact False.elim (BodyLayout.ValueOperands.Fault.rejects (d := 999) (k := .bitVec raw)
        .digits (.digits (raw := raw) bad) ok)

theorem rhsLeafReady (leaf : RhsLeaf e) (plain : c.wantAtRec c.unit e.sp = none)
    (run : (Check.exprAt d e w).run z = .ok (v,u))
    (frame : BodyExpr.Frame st z Γ c) (slot : TypeWrite.Survives c u e.sp)
    (seen : Scanned 1000 (scanCx c) n (.value e)) (layout : lay st layDepth v.ty = some σ) :
    BodyExpr.Ready n .empty Γ c e σ := by
  obtain ⟨k,sp⟩ := e
  obtain ⟨room,valid⟩ := allowedLeaf leaf seen
  cases n with
  | zero => contradiction
  | succ n =>
    have read := rhsNumericRead run frame slot layout
    obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
    have checked := trace.body
    have intrinsic := trace.intrinsicLayout.trans layout
    cases i with
    | zero => rw [Check.exprBodyAt] at checked; contradiction
    | succ i =>
      apply BodyExpr.readyOfValue
      · rintro ⟨xs,eq⟩
        change k = .set xs at eq
        subst k
        rcases valid with h | ⟨_,h,_⟩ <;> cases h
      change c.wantAtRec c.unit sp = none at plain
      change BodyExpr.NumericRead c sp σ at read
      rcases valid with h | ⟨text,rfl,digits⟩
      · cases h with
        | integer => exact BodyExpr.integerTerm checked intrinsic read plain
        | boolean =>
          obtain ⟨_,ty,term⟩ := BodyExpr.checkedBool (Φ := .empty) (Γ := Γ) (k := n) checked plain
          rw [ty] at intrinsic
          cases intrinsic
          exact ⟨_,term⟩
        | receiver =>
          obtain ⟨present,ty⟩ := BodyExpr.selfRun checked
          obtain ⟨x,τ,name,lay,bound⟩ := frame.scope.receiver present
          rw [frame.finalState,← ty,intrinsic] at lay
          cases lay
          exact ⟨_,BodyExpr.receiver plain name bound⟩
        | negative =>
          obtain ⟨shape,_⟩ := BodyExpr.negativeLayout (BodyExpr.negativeRun checked) intrinsic
          unfold BodyExpr.NumericRead at read
          rcases shape with rfl | ⟨_,_,rfl⟩ <;>
            simp only [tr,plain,bvAt,read] <;> exact ⟨_,rfl⟩
      · exact BodyExpr.suffixTerm checked intrinsic read plain digits

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
