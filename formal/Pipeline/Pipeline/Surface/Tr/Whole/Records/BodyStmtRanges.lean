import Pipeline.Surface.Tr.Whole.Records.BodyStmtMaps

/-! F0019, #440. A range checks its upper endpoint in the state
returned by the lower endpoint, at the same translation budget. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands
open Front (lay layDepth)

variable {st b z : St} {Γ : TyEnv} {c : Cx} {depth d n : Nat} {lo hi : SExpr}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s : Span} {inclusive : Bool}
  {mark : Option (Nat × Nat × Nat)}

theorem operandScan {k : ExprKind} (mark : Option (Nat × Nat × Nat))
    (fresh : c.met = none) (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk k s))) :
    let a := { c with met := mark }
    BodyExpr.Frame a.st b Γ a ∧ charge c s < n ∧
    ∃ q : ScanCx, q.toCx = scanCx { a with met := none } ∧
      valueBudget q n s = n - charge c s - 1 ∧
      visit (depth+1) q n (.value (.mk k s)) = .ok () := by
  have scan : ∃ q : ScanCx, q.toCx = scanCx c ∧
      visit (depth+1) q n (.value (.mk k s)) = .ok () := by
    unfold Scanned at seen
    exact ⟨_,rfl,seen⟩
  obtain ⟨q,eq,ok⟩ := scan
  have room := (valueSite (d := depth) ok).2
  rw [eq] at room
  refine ⟨⟨⟨frame.scope.receiver,frame.scope.visible⟩,rfl,frame.unit,frame.owner,
    frame.recording,frame.ordinary⟩,room,q,?_,?_,ok⟩
  · rw [eq]
    change scanCx c = scanCx { c with met := none }
    rw [← fresh]
  · unfold valueBudget
    rw [eq]
    rfl

def Endpoints (depth : Nat) (a : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (lo hi : SExpr) : Prop :=
  EntryChild a Γ n d b lo (some .int) depth ∧
    ∀ {x u}, (Check.exprAt d lo (some .int)).run b = .ok (x,u) →
      EntryChild a Γ n d u hi (some .int) depth

theorem rhsRange (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.range lo hi inclusive) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.range lo hi inclusive) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : Endpoints depth { c with met := mark } Γ (n - charge c s - 1) (d-3) b lo hi) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.range lo hi inclusive) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,room,q,scanner,budget,ok⟩ := operandScan mark fresh frame seen
  have lower : expected depth q (valueBudget q n s) lo = .ok () :=
    Edge.passes (d := depth) .range (.left (atType := true)) ok
  have upper : expected depth q (valueBudget q n s) hi = .ok () :=
    Edge.passes (d := depth) .range (.right (atType := true)) ok
  rw [budget] at lower upper
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨ty,_,_,_,left,right⟩ := BodyExpr.intervalRun body
    rw [ty] at intrinsic
    cases intrinsic
    obtain ⟨_,_,_,_,l⟩ := BodyExpr.traceExpr left
    obtain ⟨_,_,_,_,r⟩ := BodyExpr.traceExpr right
    obtain ⟨_,lt⟩ := children.1 caller left scanner lower l.intLayout
    obtain ⟨_,rt⟩ := children.2 left (caller.transport (BodyExpr.exprPreserves left))
      right scanner upper r.intLayout
    change trAt _ .empty Γ a .int lo = .ok _ at lt
    change trAt _ .empty Γ a .int hi = .ok _ at rt
    change ∃ t, tr _ .empty Γ a _ = .ok ⟨_,t⟩
    have bypass : a.wantAtRec a.unit s = none ∨
        ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
      skipMeeting skip
    rw [show n - charge c s = (n - charge c s - 1)+1 by omega]
    rcases bypass with eq | ⟨_,eq,off⟩ <;>
      simp only [tr, *, Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind] <;> exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
