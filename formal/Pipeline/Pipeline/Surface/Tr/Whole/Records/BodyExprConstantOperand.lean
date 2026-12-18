import Pipeline.Surface.Tr.Whole.Records.BodyExprCases
import Pipeline.Surface.Tr.Whole.Records.BodySingleSlots
import Pipeline.Surface.Tr.Whole.Records.BodyRecordLocalScan

/-! F0019, #440. Replay operands in the constant assignment unit,
where a nested value can have either a full or an intrinsic write. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLayout BodyLayout.Operand

variable {q : BodyLimits.ScanCx} {a b z : St} {d n : Nat} {x : SExpr}
  {w : Option Check.Ty} {v : V} {τ : Ty} {s : Span}

/-- The saved type can include an expected-value conversion. Its
layout still describes the result before the recording writes. -/
private theorem savedBodyLayout (run : ValueRun d b x w z)
    (body : (Check.exprBodyAt d x w).run b = .ok (v,a))
    (held : Saved q z x.sp) (layout : RecordedLayout q x.sp τ) :
    Front.lay q.st Front.layDepth v.ty = some τ := by
  unfold RecordedLayout at layout
  obtain ⟨_,full | inner⟩ := run
  · have active := (((BodyHistory.Pass.step _).exprAt _ _).run (b := true) full).record.symm.trans held.active
    obtain ⟨_,hit,ok,_⟩ := BodyStmt.TypeWrite.agreement full active held.stable
    obtain ⟨_,_,_,depth,trace⟩ := traceExpr full
    cases Nat.add_right_cancel depth
    have same := trace.body
    rw [body] at same
    cases same
    rw [hit] at layout
    exact trace.intrinsicLayout.trans ((compatibleLayout ok).symm.trans layout)
  · obtain ⟨_,checked⟩ := innerRun inner
    rw [body] at checked
    cases checked
    have hit := held.stable.2.trans (BodyStmt.TypeWrite.inner body inner _ held.active held.stable.1)
    rw [hit] at layout
    exact layout

/-- Keep the body run that witnessed the layout and its own surviving
child slots together. This also applies to an inner-only sibling. -/
theorem constantBody (saved : ValueRecording q x) (layout : RecordedLayout q x.sp τ) :
    ∃ i b w raw a, (Check.exprBodyAt (i+1) x w).run b = .ok (raw,a) ∧
      Front.lay q.st Front.layDepth raw.ty = some τ ∧ Region q b a x false := by
  obtain ⟨i,_,_,_,run,valid,_,home,tables,keep⟩ := saved.visit
  obtain ⟨_,_,body,post⟩ := run.body
  have root := keep (run.choose_spec.elim (fun h => .here h) (fun h => .intrinsic h))
  have lay := savedBodyLayout run body root layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    exact ⟨_,_,_,_,_,body,lay,saved.registry,saved.ready,valid,home,post.trans tables,
      fun site proper => keep (wrap run body site (proper rfl))⟩

/-- Unary minus folds a suffixed operand directly. The operand is
checked without a hint, so the width read at the child agrees with
the width at the operator even if the latter was checked with a hint. -/
theorem constantMinusRead {text p}
    (saved : ValueRecording q (.mk (.unary .neg (.mk (.bitVec text) p)) s))
    (layout : RecordedLayout q s τ) :
    (∃ sign width, τ = .bv sign width) ∧ RecordedLayout q p τ := by
  obtain ⟨i,_,_,_,_,body,lay,reg⟩ := constantBody saved layout
  have single : Single (.unary .neg (.mk (.bitVec text) p)) (.mk (.bitVec text) p) := .unary
  obtain ⟨_,run⟩ := single.visit (by intro _ eq; cases eq) body
  obtain ⟨_,_,child,input⟩ := (negativeLayout (negativeRun body) lay).2
    (by simp [_root_.Surface.Expr.k])
  rw [run] at child
  cases child
  obtain ⟨_,_,_,_,trace⟩ := traceExpr run
  have hit := MatchSlot.read run ((single.region reg).keep (.here run) (by simp))
  refine ⟨trace.bitLayout input,?_⟩
  change (BodyLimits.typed q _ >>= Front.lay q.st Front.layDepth) = some τ
  simp only [_root_.Surface.Expr.sp] at hit
  rw [hit]
  exact input

open BodyLimits.Failure (visit)
open ValueOperands

theorem suffixDigits {j text}
    (scan : visit j q n (.value (.mk (.bitVec text) s)) = .ok ()) :
    BodyLimits.validLiteral q s (.bitVec text) = true := by
  cases j with
  | zero => rw [visit] at scan; contradiction
  | succ j =>
    apply Classical.byContradiction
    intro bad
    exact Fault.rejects (d := j) (k := .bitVec text)
      .digits (.literal (Bool.eq_false_iff.mpr bad)) scan

theorem minusSuffixDigits {j p text}
    (scan : visit (j+1) q n (.value (.mk (.unary .neg (.mk (.bitVec text) p)) s)) = .ok ()) :
    BodyLimits.validLiteral q p (.bitVec text) = true := by
  have child : visit j q (valueBudget q n s) (.value (.mk (.bitVec text) p)) = .ok () :=
    Edge.passes (d := j) (child := .job q (valueBudget q n s) (.value (.mk (.bitVec text) p)))
      .unary (.one (atType := false)) scan
  exact suffixDigits child

/-- The translator either folds the negated magnitude or constructs
checked subtraction. Both branches produce a term of the saved width. -/
theorem minusSuffixValue {c : Cx} {p text sign width} {Φ : FnTyEnv} {Γ : TyEnv}
    (plain : c.wantAtRec c.unit s = none)
    (outer : RecordedLayout c s (.bv sign width))
    (child : RecordedLayout c p (.bv sign width))
    (valid : BodyLimits.validLiteral c p (.bitVec text) = true) :
    Ready (n+1) Φ Γ c (.mk (.unary .neg (.mk (.bitVec text) p)) s) (.bv sign width) := by
  unfold RecordedLayout at outer child
  obtain ⟨_,digits⟩ := parsedMagnitude (c := c) (by rw [bvAt,child]) valid
  apply readyOfValue (by simp [_root_.Surface.Expr.k])
  rw [tr.eq_def]
  simp only [plain,bvAt,outer,digits]
  simp only [Bind.bind,Except.bind]
  split <;> exact ⟨_,rfl⟩

/-- The not scan rejects bitwise negation and visits its operand at
an expected type. A Boolean operand cannot use the bit-vector shortcut. -/
theorem constantNotChild {j}
    (saved : ValueRecording q (.mk (.unary .not x) s))
    (layout : RecordedLayout q s τ)
    (scan : visit (j+1) q n (.value (.mk (.unary .not x) s)) = .ok ()) :
    τ = .bool ∧ ValueRecording q x ∧ BodyLimits.typed q x.sp = some .bool ∧
      (∃ i b v u, (Check.exprAt i x none).run b = .ok (v,u) ∧ v.ty = .bool) ∧
      ∃ m, valueBudget q n s = m+1 ∧ visit j q m (.value x) = .ok () := by
  have guard : (BodyLimits.typed q x.sp).any Check.isBv = false := by
    apply Bool.eq_false_iff.mpr
    intro bits
    exact Fault.rejects (d := j) .unary (.invert bits) scan
  have next : BodyLimits.Failure.expected j q (valueBudget q n s) x = .ok () :=
    Edge.passes (d := j) (child := .expected q (valueBudget q n s) x)
      .unary (.invert guard) scan
  obtain ⟨i,_,_,_,_,body,lay,reg⟩ := constantBody saved layout
  have single : Single (.unary .not x) x := .unary
  obtain ⟨_,run⟩ := single.visit (by intro _ eq; cases eq) body
  obtain ⟨_,_,child,shape⟩ := notRun body
  rw [run] at child
  cases child
  have region := single.region reg
  have hit := MatchSlot.read run (region.keep (.here run) (by simp))
  rcases shape with bits | ⟨arg,ty⟩
  · rw [hit] at guard
    exact False.elim (Bool.noConfusion (bits.symm.trans guard))
  rw [arg] at hit
  rw [ty] at lay
  refine ⟨(Option.some.inj (show some Ty.bool = some τ from lay)).symm,
    region.checked run BodyHistory.Index.Good.none,hit,⟨_,_,_,_,run,arg⟩,?_⟩
  have regular : BodyLimits.Failure.immediate q x = false := by
    simp [BodyLimits.Failure.immediate,hit]
  obtain ⟨_,m,rfl,eq,passed⟩ := BodyRecords.expectedValueStart next regular
  exact ⟨m+1,eq,passed⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
