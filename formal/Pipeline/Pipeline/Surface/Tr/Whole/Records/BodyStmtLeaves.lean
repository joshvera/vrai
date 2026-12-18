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

theorem RhsLeaf.allowed {depth : Nat} {k : ExprKind}
    (leaf : RhsLeaf (.mk k s))
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk k s))) :
    charge c s < n ∧ (BodyLimits.Failure.Leaf k none ∨ ∃ raw, k = .bitVec raw) ∧
      BodyLimits.validLiteral (scanCx c) s k = true := by
  have scan : ∃ a : BodyLimits.ScanCx, a.toCx = scanCx c ∧ visit (depth+1) a n (.value (.mk k s)) = .ok () := by
    unfold Scanned at seen
    exact ⟨_,rfl,seen⟩
  obtain ⟨a,eq,ok⟩ := scan
  obtain ⟨clean,room⟩ := valueSite (d := depth) ok
  refine ⟨by rw [eq] at room; exact room,?_⟩
  rcases leaf with ⟨tag,h⟩ | ⟨raw,rfl⟩
  · cases tag with
    | none =>
      refine ⟨.inl h,?_⟩
      have test := BodyLimits.Failure.leafRun (d := depth) (e := .mk k s) h clean room
      change visit (depth+1) a n (.value (.mk k s)) = BodyLimits.literalCheck a s k at test
      rw [test,BodyLimits.literalCheck] at ok
      cases bad : BodyLimits.validLiteral a s k with
      | true => rw [← eq]; exact bad
      | false => rw [bad] at ok; contradiction
    | some tag =>
      obtain ⟨_,bad⟩ := BodyLimits.Failure.leafRun (d := depth) (e := .mk k s) h clean room
      rw [ok] at bad
      contradiction
  · refine ⟨.inr ⟨raw,rfl⟩,?_⟩
    rw [← eq]
    apply Classical.byContradiction
    intro bad
    exact BodyLayout.ValueOperands.Fault.rejects (d := depth) (k := .bitVec raw)
      .digits (.literal (Bool.eq_false_iff.mpr bad)) ok

theorem RhsLeaf.notSet (leaf : RhsLeaf e) : ¬ ∃ es, e.k = .set es := by
  rintro ⟨es,eq⟩
  rcases leaf with ⟨tag,h⟩ | ⟨_,h⟩ <;> rw [eq] at h <;> cases h

/-- At a recorded conversion the marker is installed only on the
recursive call. A leaf reads the same receiver and numeric type there. -/
private theorem leafValue {k : ExprKind} {m : Option (Nat × Nat × Nat)}
    (skip : c.wantAtRec c.unit s = none ∨ m = some (c.unit,s.lo,s.hi))
    (valid : (BodyLimits.Failure.Leaf k none ∨ ∃ raw, k = .bitVec raw) ∧
      BodyLimits.validLiteral (scanCx c) s k = true)
    (run : (Check.exprAt d (.mk k s) w).run z = .ok (v,u))
    (frame : BodyExpr.Frame st z Γ c) (slot : TypeWrite.Survives c u s)
    (layout : lay st layDepth v.ty = some σ) :
    ∃ t, tr (n+1) .empty Γ { c with met := m } (.mk k s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := m }
  have bypass : a.wantAtRec a.unit s = none ∨
      (∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false) := by
    rcases skip with plain | rfl
    · exact .inl plain
    cases h : a.wantAtRec a.unit s with
    | none => exact .inl rfl
    | some dst =>
      right
      exact ⟨dst,rfl,by simp [a]⟩
  have read : (a.tyAtRec a.unit s >>= lay a.st layDepth) = some σ :=
    rhsNumericRead (c := c) run frame slot layout
  change ∃ t, tr (n+1) .empty Γ a (.mk k s) = .ok ⟨σ,t⟩
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have checked := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at checked; contradiction
  | succ i =>
    obtain ⟨kind,checkedLiteral⟩ := valid
    have scanRead : ((scanCx c).tyAtRec (scanCx c).unit s >>= lay (scanCx c).st layDepth) = some σ := read
    rcases kind with h | ⟨text,rfl⟩
    · cases h with
      | integer =>
        have shape : σ = .int ∨ ∃ sign width, σ = .bv sign width := by
          rcases BodyExpr.intRun checked with ty | ⟨_,_,ty,_⟩
          · rw [ty] at intrinsic
            cases intrinsic
            exact .inl rfl
          · exact .inr (BodyExpr.bitsLayout intrinsic ty)
        rcases shape with rfl | ⟨_,_,rfl⟩
        · rcases bypass with eq | ⟨_,eq,off⟩ <;>
            simp only [tr, *, bvAt,Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩
        · simp only [BodyLimits.validLiteral,BodyLimits.fitsMagnitude,bvAt,scanRead,
            Bool.and_eq_true,Bool.false_eq_true,↓reduceIte] at checkedLiteral
          rcases bypass with eq | ⟨_,eq,off⟩ <;>
            simp only [tr, *,bvAt,Bool.false_eq_true,↓reduceIte] <;>
            simp [bvLitAt,checkedBvLit,checkedLiteral.1,checkedLiteral.2,
              Bind.bind,Except.bind,pure,Except.pure]
      | boolean =>
        rw [Check.exprBodyAt.eq_def] at checked
        simp only [_root_.Surface.Expr.k] at checked
        cases checked
        cases intrinsic
        rcases bypass with eq | ⟨_,eq,off⟩ <;>
          simp only [tr, *, Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩
      | receiver =>
        obtain ⟨present,ty⟩ := BodyExpr.selfRun checked
        obtain ⟨x,τ,name,ly,bound⟩ := frame.scope.receiver present
        rw [frame.finalState,← ty,intrinsic] at ly
        cases ly
        have found : a.self = some x := name
        have variableTerm : Tm.var (Φ := .empty) (Γ := Γ) x =
            .ok ⟨σ,⟨.var x,.var bound⟩⟩ := by
          unfold Tm.var
          split <;> rename_i eq <;> rw [bound] at eq <;> cases eq
          rfl
        rcases bypass with eq | ⟨_,eq,off⟩ <;>
          simp only [tr, *, Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩
      | negative =>
        obtain ⟨shape,_⟩ := BodyExpr.negativeLayout (BodyExpr.negativeRun checked) intrinsic
        rcases shape with rfl | ⟨_,_,rfl⟩
        · rcases bypass with eq | ⟨_,eq,off⟩ <;>
            simp only [tr, *, bvAt,Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩
        · simp only [BodyLimits.validLiteral,BodyLimits.fitsMagnitude,bvAt,scanRead,
            Bool.and_eq_true,↓reduceIte] at checkedLiteral
          rcases bypass with eq | ⟨_,eq,off⟩ <;>
            simp only [tr, *,bvAt,Bool.false_eq_true,↓reduceIte] <;>
            simp [bvLitAt,checkedBvLit,checkedLiteral.1,checkedLiteral.2,
              Bind.bind,Except.bind,pure,Except.pure]
    · obtain ⟨_,_,ty⟩ := BodyExpr.bitRun checked
      obtain ⟨_,_,rfl⟩ := BodyExpr.bitsLayout intrinsic ty
      obtain ⟨_,digits⟩ := BodyExpr.parsedMagnitude (c := a) (by rw [bvAt,read]) checkedLiteral
      rcases bypass with eq | ⟨_,eq,off⟩ <;>
        simp only [tr, *, bvAt,Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩

theorem rhsLeafReady {depth : Nat} (leaf : RhsLeaf e) (plain : c.wantAtRec c.unit e.sp = none)
    (run : (Check.exprAt d e w).run z = .ok (v,u))
    (frame : BodyExpr.Frame st z Γ c) (slot : TypeWrite.Survives c u e.sp)
    (seen : Scanned (depth+1) (scanCx c) n (.value e)) (layout : lay st layDepth v.ty = some σ) :
    BodyExpr.Ready n .empty Γ c e σ := by
  obtain ⟨k,sp⟩ := e
  obtain ⟨room,valid⟩ := leaf.allowed seen
  cases n with
  | zero => exact (Nat.not_lt_zero _ room).elim
  | succ n =>
    exact BodyExpr.readyOfValue leaf.notSet (leafValue (m := c.met) (.inl plain) valid run frame slot layout)

theorem markedLeaf {dst} (leaf : RhsLeaf e) (want : c.wantAtRec c.unit e.sp = some dst)
    (run : (Check.exprAt d e w).run z = .ok (v,u))
    (frame : BodyExpr.Frame st z Γ c) (slot : TypeWrite.Survives c u e.sp)
    (seen : Scanned 1000 (scanCx c) n (.value e)) (layout : lay st layDepth v.ty = some σ) :
    ∃ t, tr (n-1) .empty Γ { c with met := some (c.unit,e.sp.lo,e.sp.hi) } e = .ok ⟨σ,t⟩ := by
  obtain ⟨k,sp⟩ := e
  obtain ⟨room,valid⟩ := leaf.allowed seen
  change c.wantAtRec c.unit sp = some dst at want
  simp only [charge,want,Option.isSome_some,↓reduceIte] at room
  rw [show n-1 = (n-2)+1 by omega]
  exact leafValue (.inr rfl) valid run frame slot layout

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
