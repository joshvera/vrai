import Pipeline.Surface.Tr.Whole.Records.BodyStmtUnary

/-! F0019, #440. The scanner checks the base at its recorded type.
The checker fixes which component is selected. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands
open Front (lay layDepth)

variable {st b z : St} {Γ : TyEnv} {c : Cx} {d n j : Nat} {x : SExpr}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s js : Span}
  {mark : Option (Nat × Nat × Nat)}

private theorem expectedSite {q : ScanCx} (ok : expected 999 q n x = .ok ()) :
    BodyLimits.site q x.sp = .ok () := by
  cases n with
  | zero =>
    obtain ⟨_,bad⟩ := BodyLimits.Failure.expectedZero (d := 999) (c := q) (e := x)
    rw [bad] at ok
    contradiction
  | succ n =>
    rw [BodyLimits.Failure.expectedSucc] at ok
    split at ok
    · exact ok
    · exact (valueSite (d := 998) ok).1

def ComponentBase (a : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (x : SExpr) : Prop :=
  EntryChild a Γ n d b x none ∧
    ∀ {v u}, (Check.exprAt d x none).run b = .ok (v,u) → TypeWrite.Survives a u x.sp

theorem rhsComponent (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.component x j js) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.component x j js) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : ComponentBase { c with met := mark } Γ (n - charge c s - 1) (d-3) b x) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.component x j js) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,room,q,scanner,budget,ok⟩ := operandScan mark fresh frame seen
  have checked : expected 999 q (valueBudget q n s) x = .ok () :=
    Edge.passes (d := 999) .projection (.one (atType := true)) ok
  rw [budget] at checked
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨base,cs,child,ty,item⟩ := BodyExpr.componentRun body
    obtain ⟨_,read,_,exactType⟩ := TypeWrite.agreement child frame.recording (children.2 child)
    rw [exactType rfl,ty] at read
    have site := expectedSite checked
    rw [scanner] at site
    obtain ⟨ρ,baseLayout⟩ := BodyExpr.siteLayout (c := scanCx { a with met := none }) site read
    change lay a.st layDepth (.tuple cs) = some ρ at baseLayout
    obtain ⟨ts,τ,rfl,mapped,atIndex,field⟩ :=
      BodyExpr.projectionLayout (c := a) baseLayout item
    rw [← frame.finalState] at intrinsic
    cases Option.some.inj (field.symm.trans intrinsic)
    obtain ⟨t,term⟩ := children.1 caller child scanner checked (ty.symm ▸ baseLayout)
    change trAt _ .empty Γ a (Front.tupTy ts) x = .ok t at term
    change a.tyAtRec a.unit x.sp = some (.tuple cs) at read
    change ∃ u, tr _ .empty Γ a _ = .ok ⟨_,u⟩
    rw [show n - charge c s = (n - charge c s - 1)+1 by omega]
    have bypass : a.wantAtRec a.unit s = none ∨
        ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
      skipMeeting skip
    rcases bypass with eq | ⟨_,eq,off⟩
    · exact BodyExpr.componentValue eq read mapped atIndex term
    · rw [tr,eq]
      simp only [off,Bool.false_eq_true,↓reduceIte,Cx.checkTy,read,Bind.bind,Except.bind,
        Pure.pure,Except.pure,mapped,term]
      exact BodyExpr.fieldAt atIndex t

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
