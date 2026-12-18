import Pipeline.Surface.Tr.Whole.Records.BodyStmtMemberDomain

/-! F0019, #440. Range membership checks both endpoints before the
probe. The scanner visits them directly, without a range value visit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary.Member
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx splitRun)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands MemberVisit
open BodyQuant (ProbeRun ProbeOrder RangeVisit)
open Front (lay layDepth)

variable {st b z : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {depth d n i : Nat}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s : Span}
  {l r : SExpr} {mark : Option (Nat × Nat × Nat)}

def Children (depth : Nat) (c : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (l r : SExpr) (z : St) : Prop :=
  match r with
  | .mk (.range lo hi inc) pos =>
    ∀ range : RangeVisit d b z l lo hi inc pos,
      TypeWrite.Survives c range.mid pos ∧ TypeWrite.Survives c z l.sp ∧
      EntryChild c Γ n d range.mid l (some .int) depth ∧
      EntryChild c Γ n range.i b lo (some .int) depth ∧
      EntryChild c Γ n range.i range.u hi (some .int) depth
  | _ => DomainChildren depth c Γ n d b l r z

theorem memberTerms (run : ProbeRun d b l r z) (frame : BodyExpr.Frame c.st b Γ c)
    (scanner : q.toCx = scanCx { c with met := none }) (left : expected depth q n l = .ok ())
    (ok : (MemberVisit.right q l r).run depth q n = .ok ())
    (children : Children depth c Γ n d b l r z) :
    ∃ a, trBinary (n+1) .empty Γ c .in_ l r = .ok ⟨.bool,a⟩ := by
  unfold Children at children
  split at children
  · rename_i lo hi inc pos
    obtain ⟨range⟩ := BodyQuant.rangeVisit run
    obtain ⟨domain,probe,lhs,low,high⟩ := children range
    have bits : (bvAt c l.sp <|> bvAt c (.mk (.range lo hi inc) pos : SExpr).sp) = none :=
      range.noBits frame.recording domain probe
    change (Right.range lo hi).run depth q n = .ok () at ok
    rw [Right.run] at ok
    obtain ⟨_,a,b⟩ := splitRun ok
    obtain ⟨_,_,_,_,lt⟩ := BodyExpr.traceExpr range.left
    obtain ⟨_,_,_,_,atLow⟩ := BodyExpr.traceExpr range.lower
    obtain ⟨_,_,_,_,atHigh⟩ := BodyExpr.traceExpr range.upper
    obtain ⟨_,x⟩ := lhs (frame.transport (BodyExpr.exprPreserves range.right))
      range.left scanner left lt.intLayout
    obtain ⟨_,y⟩ := low frame range.lower scanner a atLow.intLayout
    obtain ⟨_,z⟩ := high (frame.transport (BodyExpr.exprPreserves range.lower))
      range.upper scanner b atHigh.intLayout
    rw [trBinary]
    simp only [bits,x,y,z,Bind.bind,Except.bind]
    unfold rangeMem
    simp only [Bind.bind,Except.bind,pure,Except.pure]
    exact ⟨_,rfl⟩
  · rename_i ordinary
    refine domainTerms ?_ run frame scanner left ok children
    obtain ⟨k,pos⟩ := r
    intro lo hi inc eq
    change k = _ at eq
    subst k
    exact ordinary _ _ _ _ rfl

def Inputs (depth : Nat) (c : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (l r : SExpr) : Prop :=
  ∀ {z}, ProbeRun d b l r z → Children depth c Γ n d b l r z

theorem rhsMember (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.binary .in_ l r) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.binary .in_ l r) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : Inputs depth { c with met := mark } Γ (n - charge c s - 2) (d-4) b l r) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.binary .in_ l r) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,_,q,scanner,budget,ok⟩ := operandScan mark fresh frame seen
  obtain ⟨clean,room⟩ := valueSite (d := depth) ok
  simp only [_root_.Surface.Expr.sp] at clean room
  rw [MemberVisit.valueRun (d := depth) clean room,MemberVisit.run,budget] at ok
  obtain ⟨_,left,right⟩ := splitRun ok
  apply wrap (c := a) skip (expectedRoom left)
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    cases i with
    | zero => rw [Check.binaryAt] at body; contradiction
    | succ i =>
      obtain ⟨bool,probes⟩ :=
        BodyQuant.probeRun (d := i) (l := l) (r := r) (sp := s) (want := w) body
      rw [bool] at intrinsic
      cases intrinsic
      exact memberTerms probes caller scanner left right (children probes)

theorem onlyRemaining {op : BinaryOp} (pair : ¬BodyExpr.Paired op l)
    (chain : ¬(BodyExpr.Logical op ∨ BodyExpr.Arithmetic op)) (eq : ¬Equality op)
    (le : op ≠ .le) (typed : ¬Operand.Chain.Typed op) : op = .in_ := by
  cases op <;> first
    | rfl
    | exact (pair (.inl ⟨_,by constructor⟩)).elim
    | exact (chain (.inr (by constructor))).elim
    | exact (chain (.inl (by first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)))).elim
    | exact (eq (by first | exact .inl rfl | exact .inr rfl)).elim
    | exact (le rfl).elim
    | exact (typed (by constructor)).elim

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary.Member
