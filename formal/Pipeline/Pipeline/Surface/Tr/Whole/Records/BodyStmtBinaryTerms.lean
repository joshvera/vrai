import Pipeline.Surface.Tr.Whole.Records.BodyStmtMembership

/-! F0019, #440. Dispatch both initializer and field binary expressions
at the scan depth and translation budget of this occurrence. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned)
open BodyLimits.Failure (charge)
open Front (lay layDepth)

open scoped Classical in
def Inputs (depth : Nat) (a : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (op : BinaryOp)
    (l r : SExpr) (s : Span) (w : Option Check.Ty) (σ : Ty) : Prop :=
  if BodyExpr.Paired op l then PairChildren depth a Γ (n-2) (d-6) b l r
  else if BodyExpr.Logical op ∨ BodyExpr.Arithmetic op then
    ChainChildren depth a Γ n (d-4) b op l r s σ
  else if Equality op then EqualityChildren depth a Γ (n-2) (d-6) b l r
  else if op = .le then OrderChildren depth a Γ (n-2) (d-6) b l r
  else if BodyLayout.Operand.Chain.Typed op then
    Fold.TypedChildren depth a Γ n (d-5) op w b l r s
  else Member.Inputs depth a Γ (n-2) (d-4) b l r

theorem rhsBinary {st b z : St} {Γ : TyEnv} {c : Cx} {depth d n : Nat}
    {v : V} {σ : Ty} {w : Option Check.Ty} {s : Span} {l r : SExpr} {op : BinaryOp}
    {mark : Option (Nat × Nat × Nat)} (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.binary op l r) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.binary op l r) s)))
    (layout : lay st layDepth v.ty = some σ)
    (work : Inputs depth { c with met := mark } Γ (n - charge c s) d b op l r s w σ) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.binary op l r) s) = .ok ⟨σ,t⟩ := by
  unfold Inputs at work
  split at work
  · exact rhsPair (by assumption) fresh skip run frame seen layout work
  · split at work
    · exact rhsChain (by assumption) (by assumption) fresh skip run frame seen layout work
    · split at work
      · exact rhsEquality (by assumption) fresh skip run frame seen layout work
      · split at work
        · subst op
          exact rhsOrder fresh skip run frame seen layout work
        · split at work
          · exact Fold.rhsTyped (by assumption) fresh skip run frame seen layout work
          · have member : op = .in_ := Member.onlyRemaining (l := l)
              (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            subst op
            exact Member.rhsMember fresh skip run frame seen layout work

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
