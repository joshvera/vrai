import Pipeline.Surface.Tr.Whole.Records.BodyExprConstantOperand
import Pipeline.Surface.Tr.Whole.Records.BodyConstantSlot

/-! F0019, #440. In a flattened expression the checker visits the
operands and leaves the intermediate operator slots unwritten. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLayout BodyLayout.Operand BodyLayout.ConstantRows
open BodyLimits (ScanCx)

variable {q : ScanCx} {a b z : St} {d : Nat} {x l r : SExpr}
  {w : Option Check.Ty} {v : V} {s : Span} {op : BinaryOp}

local notation "walk" => BodyLimits.Occurrence.visit

/-- The actual checker interval supplies both kinds of evidence.
A visited child has a saved slot. For a skipped child we can instead
show that the interval preserves an empty slot. -/
structure ConstantRegion (q : ScanCx) (b z : St) (x : SExpr) (full : Bool) : Prop where
  slots : Region q b z x full
  vacant : ∀ {y : SExpr}, (∀ n, Cost y.sp (walk n (.expr x)) 1) →
    (full = false → Proper x y) →
    (∀ {m n}, State (focus m y.sp) b → Room y.sp (walk n (.expr x)) 1 →
      State (focus m y.sp) z) →
    q.tyAtRec q.unit y.sp = none ∧ q.wantAtRec q.unit y.sp = none

namespace ConstantRegion

/-- Enter the ordinary assignment with an empty slot, then carry it
through later constants and both callable queues. The shared lookup excludes
a shadowing specialized entry for any caller key. -/
theorem assignment {g model st key row} {h : History g model st} {p : Phases h}
    {rs : BodyLimits.RequestRoots st}
    (visit : ConstantRows.Visit st p.declared key row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (state : q.st = st)
    (unit : q.unit = row.valueUnit) (typed : CoercionsTyped q.st) :
    ConstantRegion q (entering visit.before row) visit.after x true := by
  constructor
  · refine ⟨?_,?_,visit.indices.1,unit.symm,?_,?_⟩
    · rw [state]; exact BodyStmt.Guard.registered h selected
    · rw [state,unit]; exact ⟨(visit.location assigned).1,Pass.noOpaque h⟩
    · rw [state]; exact visit.later
    intro y u site _
    obtain ⟨active,stable⟩ := visit.survives selected assigned site (c := q.toCx) state unit
    exact ⟨active,stable,fun _ => (declaredNames p selected state).earlier (visit.toDeclared site),
      fun _ => .inl (visit.afterValue selected assigned site).2.atNode.within⟩
  intro y cost _ keep
  suffices empty : q.tyAtRec q.unit y.sp = none from ⟨empty,typed.absent empty⟩
  rw [unit,visit.finalLookup selected assigned state cost]
  have inj := BodyLimits.roots_spanInjective selected
  have first := visit.beforeValue selected assigned (cost checkDepth)
  have initial := first.atUnit row.valueUnit
  have start : State (focus ⟨row.valueUnit,none,false,false⟩ y.sp) (entering visit.before row) :=
    initial.keep rfl rfl rfl rfl rfl rfl rfl rfl initial.calls rfl initial.stored rfl rfl
  have last := keep start (visit.sourceRoom inj assigned y.sp).1
  have restored : Rest (slot row.valueUnit y.sp)
      {visit.after with cur := visit.before.cur, body := visit.before.body} := by
    refine last.restore (m := ⟨0,none,false,false⟩) ?_ rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl .free
    change Mode.mk visit.before.cur visit.after.within visit.after.inMono visit.after.synthetic = _
    rw [first.cur,last.within,last.instance_,last.synthetic]
    rfl
  exact visit.throughJobs selected assigned (cost checkDepth)
    (visit.otherValues inj assigned (cost checkDepth) visit.suffixChecks
      (Pass.intervals p).total.constants (visit.once selected).2 restored)

/-- After either an intrinsic or a full run, the remaining writes
touch only the parent span. Proper children keep their slots. -/
theorem atBody {raw u} (reg : ConstantRegion q b z x true)
    (run : ValueRun d b x w z)
    (body : (Check.exprBodyAt d x w).run b = .ok (raw,u)) : ConstantRegion q b u x false := by
  obtain ⟨_,_,checked,post⟩ := run.body
  rw [body] at checked
  cases checked
  refine ⟨⟨reg.slots.registry,reg.slots.ready,reg.slots.valid,reg.slots.home,
    post.trans reg.slots.tables,?_⟩,?_⟩
  · intro y a site proper
    exact reg.slots.keep (wrap run body site (proper rfl)) (by simp)
  intro y cost proper keep
  apply reg.vacant (y := y) cost (by simp)
  intro m n start room
  exact run.finish body (keep start room) (fun _ => proper rfl n room)

theorem body {raw u} (reg : ConstantRegion q b z x true)
    (trace : Trace d b x w raw u v z) : ConstantRegion q b u x false :=
  reg.atBody ⟨_,.inl trace.continuation.choose_spec.2.2⟩ trace.body

/-- Split at the actual checker state between the two operands.
The other operand's source walk has no occurrence of the protected slot. -/
theorem split {full} (reg : ConstantRegion q b z x full) (pair : Pair l r x)
    (first : Interval b a l) (last : Interval a z r) :
    ConstantRegion q b a l true ∧ ConstantRegion q a z r true := by
  obtain ⟨left,right⟩ := reg.slots.split pair first last
  refine ⟨⟨left,?_⟩,⟨right,?_⟩⟩
  · intro y cost _ keep
    have both : ∀ n, Cost y.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq (cost n) growsVisit
    obtain ⟨whole,proper⟩ := pair.enclose (x := y) both
    apply reg.vacant (y := y) whole (fun _ => proper)
    rintro m (_|n) start room
    · obtain ⟨_,_,bad,_⟩ := room; contradiction
    rw [pair.walks] at room
    obtain ⟨here,away⟩ := (room.split growsAdd (both n)).2.split (cost n) growsVisit
    exact last.safe (child.expr (d := n) fun _ => away.none growsVisit) (keep start here)
  · intro y cost _ keep
    have both : ∀ n, Cost y.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq growsVisit (cost n)
    obtain ⟨whole,proper⟩ := pair.enclose (x := y) both
    apply reg.vacant (y := y) whole (fun _ => proper)
    rintro m (_|n) start room
    · obtain ⟨_,_,bad,_⟩ := room; contradiction
    rw [pair.walks] at room
    obtain ⟨away,here⟩ := (room.split growsAdd (both n)).2.split growsVisit (cost n)
    exact keep (first.safe (child.expr (d := n) fun _ => away.none growsVisit) start) here

/-- A skipped left accumulator has no expression wrapper at its
own span. In particular it cannot trigger a recorded Nat conversion. -/
theorem skipped {i} (reg : ConstantRegion q b z (.mk (.binary op l r) s) true)
    (flat : op = .and ∨ op = .or) (tree : Spine op d i b (.mk (.binary op l r) s) z) :
    q.tyAtRec q.unit s = none ∧ q.wantAtRec q.unit s = none := by
  have pos : ArithPrefix op (.mk (.binary op l r) s) (.mk (.binary op l r) s) :=
    .here (by cases op <;> rfl)
  exact reg.vacant (y := .mk (.binary op l r) s) pos.cost (by simp)
    (fun h room => pos.boolean flat tree room h)

theorem single {kind} (reg : ConstantRegion q b z (.mk kind s) false)
    (form : Single kind x) : ConstantRegion q b z x true := by
  refine ⟨form.region reg.slots,?_⟩
  intro y cost _ keep
  obtain ⟨whole,child,proper⟩ := form.enclose (sp := s) (y := y) cost
  exact reg.vacant (y := y) whole (fun _ => proper)
    (fun h room => keep h (child _ room))

open BodyLimits.Failure (visit expected immediate valueSite)
open ValueOperands

/-- Both Boolean operands have an expected-type edge. Each edge
costs one unit after the expression and binary dispatch charges. -/
theorem logicalScan {j n} (kind : Logical op)
    (plain : q.wantAtRec q.unit s = none)
    (lhs : immediate q l = false) (rhs : immediate q r = false)
    (scan : visit (j+1) q n (.value (.mk (.binary op l r) s)) = .ok ()) :
    ∃ m, n = m+3 ∧ visit j q m (.value l) = .ok () ∧ visit j q m (.value r) = .ok () := by
  have other : op ≠ .in_ := by rcases kind with rfl | rfl | rfl <;> decide
  obtain ⟨site,room⟩ := valueSite scan
  simp only [_root_.Surface.Expr.sp] at site room
  rw [Form.run (.binary other) site room] at scan
  have children :
      (expected j q (valueBudget q n s - 1) l >>= fun _ =>
       expected j q (valueBudget q n s - 1) r) = .ok () := by
    rcases kind with rfl | rfl | rfl <;> exact scan
  obtain ⟨_,left,right⟩ := BodyLimits.splitRun children
  obtain ⟨_,m,rfl,eq,seen⟩ := BodyRecords.expectedValueStart left lhs
  rw [eq,BodyLimits.Failure.expectedSucc,rhs] at right
  refine ⟨m+1,?_,seen,right⟩
  simp [valueBudget,BodyLimits.Failure.charge,plain] at eq
  omega

end ConstantRegion

variable {τ : Ty} {n j : Nat}

/-- A logical operand either returned from its own check or belongs
to the unchecked left spine. Only the latter lacks a recorded layout. -/
inductive ConstantBoolRun (q : ScanCx) : SExpr → Ty → Prop where
  | actual {d e w b z v τ} (run : (Check.exprAt d e w).run b = .ok (v,z))
      (good : Index.Good (Index.extent b) w) (reg : ConstantRegion q b z e true)
      (layout : RecordedLayout q e.sp τ) : ConstantBoolRun q e τ
  | flattened {op d b l r sp z} (flat : op = .and ∨ op = .or)
      (tree : Spine op d (d+4) b (.mk (.binary op l r) sp) z)
      (reg : ConstantRegion q b z (.mk (.binary op l r) sp) true) :
      ConstantBoolRun q (.mk (.binary op l r) sp) .bool

theorem ConstantRegion.read (reg : ConstantRegion q b z x true)
    (run : (Check.exprAt d x w).run b = .ok (v,z)) :
    ∃ src, q.tyAtRec q.unit x.sp = some src ∧ Check.compatible src v.ty = true := by
  have held := reg.slots.keep (.here run) (by simp)
  have active := (((Pass.step d).exprAt _ _).run (b := true) run).record.symm.trans held.active
  obtain ⟨src,hit,ok,_⟩ := BodyStmt.TypeWrite.agreement run active held.stable
  exact ⟨src,hit,ok⟩

namespace ConstantBoolRun

theorem expected (run : (Check.exprAt d x (some .bool)).run b = .ok (v,z))
    (reg : ConstantRegion q b z x true) : ConstantBoolRun q x .bool := by
  obtain ⟨_,hit,ok⟩ := reg.read run
  obtain ⟨_,_,_,_,trace⟩ := traceExpr run
  refine .actual run (wantBool _) reg ?_
  unfold RecordedLayout
  rw [hit]
  exact (compatibleLayout ok).trans trace.boolLayout

theorem operands {full} (logic : Logical op)
    (tree : Spine op d (d+4) b (.mk (.binary op l r) s) z)
    (reg : ConstantRegion q b z (.mk (.binary op l r) s) full) :
    ConstantBoolRun q l .bool ∧ ConstantBoolRun q r .bool := by
  cases tree with
  | branch ordinary left right =>
    obtain ⟨lhs,rhs⟩ := reg.split .binary (intervalSpine (logicalVisits left))
      (BodyLayout.Operand.interval right (wantBool _))
    refine ⟨?_,expected right rhs⟩
    cases left with
    | leaf _ run => exact expected run lhs
    | branch ord a v =>
      have flat : op = .and ∨ op = .or := by
        rcases logic with h|h|h
        · exact .inl h
        · exact .inr h
        · have := ordinary h; omega
      exact .flattened flat (.branch ord a v) lhs

theorem logical (step : ConstantBoolRun q (.mk (.binary op l r) s) τ) (logic : Logical op) :
    τ = .bool ∧ (RecordedLayout q s .bool ∨ q.wantAtRec q.unit s = none) ∧
    ConstantBoolRun q l .bool ∧ ConstantBoolRun q r .bool := by
  cases step with
  | flattened flat tree reg => exact ⟨rfl,.inr (reg.skipped flat tree).2,operands logic tree reg⟩
  | actual run good reg layout =>
    obtain ⟨i,raw,_,_,trace⟩ := traceExpr run
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨_,_,ty,tree⟩ := logicRun logic body
      obtain ⟨_,hit,ok⟩ := reg.read run
      have lay : Front.lay q.st Front.layDepth raw.ty = some τ := by
        unfold RecordedLayout at layout
        rw [hit] at layout
        exact trace.intrinsicLayout.trans ((compatibleLayout ok).symm.trans layout)
      rw [ty] at lay
      cases (Option.some.inj (show some Ty.bool = some τ from lay))
      exact ⟨rfl,.inl layout,operands logic tree (reg.body trace)⟩

theorem invert (step : ConstantBoolRun q (.mk (.unary .not x) s) τ)
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk (.unary .not x) s)) = .ok ()) :
    τ = .bool ∧ RecordedLayout q s .bool ∧ ConstantBoolRun q x .bool ∧
      ∃ m, valueBudget q n s = m+1 ∧ BodyLimits.Failure.visit j q m (.value x) = .ok () := by
  cases step with
  | actual run good reg layout =>
    obtain ⟨rfl,_,hit,_,rest⟩ := constantNotChild (reg.slots.checked run good) layout scan
    obtain ⟨i,_,_,_,trace⟩ := traceExpr run
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      have form : Single (.unary .not x) x := .unary
      obtain ⟨_,child⟩ := form.visit (by intro _ eq; cases eq) body
      refine ⟨rfl,layout,.actual child Index.Good.none ((reg.body trace).single form) ?_,rest⟩
      unfold BodyLimits.typed at hit
      rw [RecordedLayout,hit]; rfl

end ConstantBoolRun
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
