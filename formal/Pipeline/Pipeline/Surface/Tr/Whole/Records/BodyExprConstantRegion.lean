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
through later constants and both callable queues. The selected caller
cannot supply an overriding specialized entry. -/
theorem assignment {g model st key row j owner} {h : History g model st} {p : Phases h}
    {rs : BodyLimits.RequestRoots st}
    (visit : ConstantRows.Visit st p.declared key row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (caller : At h j owner) (state : q.st = st) (name : q.key = owner.key)
    (unit : q.unit = row.valueUnit) (typed : CoercionsTyped q.st) :
    ConstantRegion q (entering visit.before row) visit.after x true := by
  constructor
  · refine ⟨?_,?_,visit.indices.1,unit.symm,?_,?_⟩
    · rw [state]; exact BodyStmt.Guard.registered h selected
    · rw [state,unit]; exact ⟨(visit.location assigned).1,Pass.noOpaque h⟩
    · rw [state]; exact visit.later
    intro y u site _
    obtain ⟨active,stable⟩ := visit.survives selected assigned site caller (c := q.toCx) state name unit
    exact ⟨active,stable,fun _ => (declaredNames p selected state).earlier (visit.toDeclared site),
      fun _ => .inl (visit.afterValue selected assigned site).2.atNode.within⟩
  intro y cost _ keep
  suffices empty : q.tyAtRec q.unit y.sp = none from ⟨empty,typed.absent empty⟩
  rw [unit,visit.finalLookup selected assigned caller state name cost]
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

/-- The two writes after the intrinsic body can only touch the
parent span. A proper child is disjoint from both writes. -/
theorem body {raw u} (reg : ConstantRegion q b z x true)
    (trace : Trace d b x w raw u v z) : ConstantRegion q b u x false := by
  have run : ValueRun d b x w z := ⟨_,.inl trace.continuation.choose_spec.2.2⟩
  obtain ⟨_,_,checked,post⟩ := run.body
  rw [trace.body] at checked
  cases checked
  refine ⟨⟨reg.slots.registry,reg.slots.ready,reg.slots.valid,reg.slots.home,
    post.trans reg.slots.tables,?_⟩,?_⟩
  · intro y a site proper
    exact reg.slots.keep (wrap run trace.body site (proper rfl)) (by simp)
  intro y cost proper keep
  apply reg.vacant (y := y) cost (by simp)
  intro m n start room
  exact run.finish trace.body (keep start room) (fun _ => proper rfl n room)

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
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
