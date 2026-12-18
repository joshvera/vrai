import Pipeline.Surface.Tr.Whole.Records.BodyStmtRanges

/-! F0019, #440. Unary initializer checks use an unannotated operand.
Only a bit-vector operand of not needs recording survival to rule out
the scanner's bitNot limit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx typed)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands
open Front (lay layDepth)

variable {st b z : St} {Γ : TyEnv} {c : Cx} {d n : Nat} {x : SExpr}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s : Span}
  {mark : Option (Nat × Nat × Nat)}

private theorem unaryScan {op : UnaryOp} (mark : Option (Nat × Nat × Nat))
    (fresh : c.met = none) (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.unary op x) s))) :
    let a := { c with met := mark }
    BodyExpr.Frame a.st b Γ a ∧ charge c s < n ∧
    ∃ q : ScanCx, q.toCx = scanCx { a with met := none } ∧
      valueBudget q n s = n - charge c s - 1 ∧
      visit (999+1) q n (.value (.mk (.unary op x) s)) = .ok () := by
  have scan : ∃ q : ScanCx, q.toCx = scanCx c ∧
      visit (999+1) q n (.value (.mk (.unary op x) s)) = .ok () := by
    unfold Scanned at seen
    exact ⟨_,rfl,seen⟩
  obtain ⟨q,eq,ok⟩ := scan
  have room := (valueSite (d := 999) ok).2
  rw [eq] at room
  refine ⟨⟨⟨frame.scope.receiver,frame.scope.visible⟩,rfl,frame.unit,frame.owner,
    frame.recording,frame.ordinary⟩,room,q,?_,?_,ok⟩
  · rw [eq]
    change scanCx c = scanCx { c with met := none }
    rw [← fresh]
  · unfold valueBudget
    rw [eq]
    rfl

def NotOperand (a : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (x : SExpr) : Prop :=
  EntryChild a Γ n d b x none ∧
    ∀ {v u}, (Check.exprAt d x none).run b = .ok (v,u) → Check.isBv v.ty = true →
      TypeWrite.Survives a u x.sp

theorem rhsNot (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.unary .not x) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.unary .not x) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : NotOperand { c with met := mark } Γ (n - charge c s - 1) (d-3) b x) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.unary .not x) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,room,q,scanner,budget,ok⟩ := unaryScan mark fresh frame seen
  have plain : (typed q x.sp).any Check.isBv = false := by
    apply Bool.eq_false_iff.mpr
    intro bv
    exact Fault.rejects (d := 999) .unary (.invert bv) ok
  have visitChild : expected 999 q (valueBudget q n s) x = .ok () :=
    Edge.passes (d := 999) (child := .expected q (valueBudget q n s) x)
      .unary (.invert plain) ok
  rw [budget] at visitChild
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨arg,u,child,bits | ⟨input,result⟩⟩ := BodyExpr.notRun body
    · obtain ⟨t,read,_,eq⟩ := TypeWrite.agreement child frame.recording (children.2 child bits)
      rw [eq rfl] at read
      rw [scanner] at plain
      change (a.tyAtRec a.unit x.sp).any Check.isBv = false at plain
      rw [read,Option.any_some,bits] at plain
      contradiction
    rw [result] at intrinsic
    cases intrinsic
    obtain ⟨_,term⟩ := children.1 (σ := .bool) caller child scanner visitChild (by rw [input]; rfl)
    change trAt _ .empty Γ a .bool x = .ok _ at term
    change ∃ t, tr _ .empty Γ a _ = .ok ⟨_,t⟩
    have bypass : a.wantAtRec a.unit s = none ∨
        ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
      skipMeeting skip
    rw [show n - charge c s = (n - charge c s - 1)+1 by omega]
    rcases bypass with eq | ⟨_,eq,off⟩ <;>
      simp only [tr, *, Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind] <;> exact ⟨_,rfl⟩

/-- The translator folds integer and suffixed literals directly.
All other operands are visited at the checked numeric layout. -/
def MinusOperand (a : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (x : SExpr) : Prop :=
  (∀ i, x.k ≠ .int i) → (∀ raw, x.k ≠ .bitVec raw) → EntryChild a Γ n d b x none

private theorem minusScan {q : ScanCx}
    (ok : visit (999+1) q n (.value (.mk (.unary .neg x) s)) = .ok ())
    (ordinary : ∀ i, x.k ≠ .int i) (unsuffixed : ∀ raw, x.k ≠ .bitVec raw) :
    expected 999 q (valueBudget q n s) x = .ok () := by
  apply Edge.passes (d := 999) (child := .expected q (valueBudget q n s) x) .unary _ ok
  simp only [plan]
  exact .one (atType := true)

private theorem minusDigits {q : ScanCx} {p : Span} {raw : String}
    (ok : visit (999+1) q n (.value (.mk (.unary .neg (.mk (.bitVec raw) p)) s)) = .ok ()) :
    ∃ m, bvLitValue raw = some m := by
  have seen : visit (998+1) q (valueBudget q n s) (.value (.mk (.bitVec raw) p)) = .ok () :=
    Edge.passes (d := 999) (child := .job q (valueBudget q n s) (.value (.mk (.bitVec raw) p)))
      .unary (.one (atType := false)) ok
  apply BodyExpr.parsedMagnitude
  cases bad : BodyExpr.hasMagnitude raw with
  | true => rfl
  | false =>
    exact False.elim (Fault.rejects (d := 998) (k := .bitVec raw)
      .digits (.digits (raw := raw) bad) seen)

theorem rhsMinus (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.unary .neg x) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (read : BodyExpr.NumericRead c s σ)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.unary .neg x) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : MinusOperand { c with met := mark } Γ (n - charge c s - 1) (d-3) b x) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.unary .neg x) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,room,q,scanner,budget,ok⟩ := unaryScan mark fresh frame seen
  have bypass : a.wantAtRec a.unit s = none ∨
      ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
    skipMeeting skip
  change (a.tyAtRec a.unit s >>= lay a.st layDepth) = some σ at read
  change ∃ t, tr _ .empty Γ a _ = .ok ⟨_,t⟩
  rw [show n - charge c s = (n - charge c s - 1)+1 by omega]
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨shape,arg⟩ := BodyExpr.negativeLayout (BodyExpr.negativeRun body) intrinsic
    by_cases literal : ∃ j, x.k = .int j
    · obtain ⟨k,p⟩ := x
      obtain ⟨j,h⟩ := literal
      cases h
      rcases shape with rfl | ⟨_,_,rfl⟩ <;>
        rcases bypass with eq | ⟨_,eq,off⟩ <;>
        simp only [tr, *,bvAt,Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩
    have ordinary := not_exists.mp literal
    obtain ⟨_,_,child,input⟩ := arg ordinary
    by_cases fixed : ∃ text, x.k = .bitVec text
    · obtain ⟨k,p⟩ := x
      obtain ⟨text,h⟩ := fixed
      cases h
      obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr child
      obtain ⟨_,_,rfl⟩ := trace.bitLayout input
      obtain ⟨_,digits⟩ := minusDigits ok
      rcases bypass with eq | ⟨_,eq,off⟩ <;>
        simp only [tr, *,bvAt,Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩
    have unsuffixed := not_exists.mp fixed
    have checked := minusScan ok ordinary unsuffixed
    rw [budget] at checked
    rw [← frame.finalState] at input
    obtain ⟨_,term⟩ := children ordinary unsuffixed caller child scanner checked input
    change trAt _ .empty Γ a σ x = .ok _ at term
    rcases shape with rfl | ⟨_,_,rfl⟩ <;>
      rcases bypass with eq | ⟨_,eq,off⟩ <;>
      rw [tr.eq_def] <;> simp only [*,bvAt,Bool.false_eq_true,↓reduceIte] <;> split
    all_goals first
      | exact (ordinary _ rfl).elim
      | exact (unsuffixed _ rfl).elim
      | exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
