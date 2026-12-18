import Pipeline.Surface.Tr.Whole.Records.BodyConstantOrder
import Pipeline.Surface.Tr.Whole.Records.BodyResolutionHeaders
import Pipeline.Surface.Tr.Whole.Records.BodyNestedValue

/-! F0019, #440. Carry the post-expectedV type through both sides of
the actual assignment schedule and the two callable queues. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {g : Graph} {m : String} {st : St} {w : History g m st}
  {p : Phases w} {k : String} {row : Check.ConstDef} {x : Expr}
  {sp : Span} {rs : BodyLimits.RequestRoots st}

theorem Visit.beforeValue (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (cost : Cost sp (exprSites x) 1) :
    Rest (slot row.valueUnit sp) v.before := by
  have inj := BodyLimits.roots_spanInjective selected
  let a := quiet (slot row.valueUnit sp)
  have safe : Slots.Safe (a.home 0) headers := by
    unfold headers
    checker_slots
  have first := (safe (v.initial inj assigned cost) v.setup).1
  have same := ((Pass.step checkDepth).exprAt _ _).progress (b := true) v.run
  refine v.otherValues inj assigned cost v.prefixChecks (v.later.constants.trans same.constants) (v.once selected).1 ?_
  refine v.types.keep (a := a) ?_ first
  intro b key h
  unfold checkType
  checker_slots

variable {y : Expr} {u : St}

/-- Protect the chosen child from its own write to the end of the RHS,
then leave the assignment unit with that child's slot still saved. -/
theorem Visit.afterValue (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (site : InsideValue (entering v.before row) v.after x y u) :
    Rest (slot row.valueUnit y.sp (RecordingFrame.ordinarySlot row.valueUnit y.sp u))
      {v.after with cur := v.before.cur, body := v.before.body} ∧
    Recorded (focus ⟨row.valueUnit,none,false,false⟩ y.sp) y u := by
  have inj := BodyLimits.roots_spanInjective selected
  let a := focus ⟨row.valueUnit,none,false,false⟩ y.sp
  have beginPass := v.beforeValue selected assigned (site.cost checkDepth)
  have h := beginPass.atUnit row.valueUnit
  have init : State a (entering v.before row) :=
    h.keep rfl rfl rfl rfl rfl rfl rfl rfl h.calls rfl h.stored rfl rfl
  have flag := ((Pass.step checkDepth).exprAt _ _).progress (b := true) v.run
  obtain ⟨last,node⟩ := site.protect (mode := ⟨row.valueUnit,none,false,false⟩) (n := checkDepth)
    init (flag.record.symm.trans v.active) (v.sourceRoom inj assigned y.sp).1
  refine ⟨?_,node⟩
  refine last.restore (t := {v.after with cur := v.before.cur, body := v.before.body})
    (m := ⟨0,none,false,false⟩) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl .free
  change Mode.mk v.before.cur v.after.within v.after.inMono v.after.synthetic = _
  rw [beginPass.cur,last.within,last.instance_,last.synthetic]
  rfl

theorem Visit.ordinaryStable (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (site : InsideValue (entering v.before row) v.after x y u) :
    RecordingFrame.ordinarySlot row.valueUnit y.sp st =
      RecordingFrame.ordinarySlot row.valueUnit y.sp u ∧
    Recorded (focus ⟨row.valueUnit,none,false,false⟩ y.sp) y u := by
  obtain ⟨ready,node⟩ := v.afterValue selected assigned site
  refine ⟨?_,node⟩
  have inj := BodyLimits.roots_spanInjective selected
  apply v.throughJobs selected assigned (site.cost checkDepth)
  exact v.otherValues inj assigned (site.cost checkDepth) v.suffixChecks
    (Pass.intervals p).total.constants (v.once selected).2 ready

theorem Visit.survives {j q} (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (site : InsideValue (entering v.before row) v.after x y u)
    (caller : At w j q) {c : Cx} (state : c.st = st) (owner : c.key = q.key)
    (unit : c.unit = row.valueUnit) :
    u.record = true ∧ BodyStmt.TypeWrite.Survives c u y.sp := by
  obtain ⟨stable,node⟩ := v.ordinaryStable selected assigned site
  have h := node.atNode
  have off : (u.inMono || u.synthetic) = false := by
    rw [h.instance_,h.synthetic]; rfl
  refine ⟨node.checked.active,fun on => by rw [off] at on; contradiction,?_⟩
  rw [unit,v.finalLookup selected assigned caller state owner site.cost,
    BodyStmt.TypeWrite.slot,off,ite_eq_right (by decide),show u.cur = row.valueUnit from h.cur]
  exact stable

theorem Visit.finalTyped {j q} (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (caller : At w j q) {c : Cx} (state : c.st = st) (owner : c.key = q.key)
    (unit : c.unit = row.valueUnit) :
    ∃ t, BodyLimits.typed c x.sp = some t ∧ Check.compatible t v.result.ty = true := by
  have flag := ((Pass.step checkDepth).exprAt _ _).progress (b := true) v.run
  obtain ⟨_,stable⟩ := v.survives selected assigned (.here v.run) caller state owner unit
  obtain ⟨t,hit,ok,_⟩ := BodyStmt.TypeWrite.agreement v.run (flag.record.symm.trans v.active) stable
  exact ⟨t,hit,ok⟩

/-- Restore the assignment scope and follow the remaining scheduled
values. No intermediate resolution can disappear on this interval. -/
theorem Visit.toDeclared (v : Visit st p.declared k row x)
    (site : InsideValue (entering v.before row) v.after x y u) :
    Pass.ResFrame u p.declared :=
  site.later.resolutions.trans ((Pass.ResFrame.same rfl rfl rfl).trans
    (v.suffixChecks.progress valueSafe).resolutions)

/-- The single disjointness check at the end of declarations covers
all nested snapshots, including the ones taken before later siblings. -/
theorem Visit.recordingOfDeclared {j q} (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (caller : At w j q) {c : BodyLimits.ScanCx} (state : c.st = st)
    (owner : c.key = q.key) (unit : c.unit = row.valueUnit)
    (free : NoOverlap c p.declared) : ValueRecording c x := by
  obtain ⟨_,run⟩ := ValueRun.full v.run
  obtain ⟨valid,want⟩ := v.indices
  refine ⟨?_,?_,_,_,_,_,run,valid,want,unit.symm,?_,?_⟩
  · rw [state]; exact BodyStmt.Guard.registered w selected
  · rw [state,unit]; exact ⟨(v.location assigned).1,Pass.noOpaque w⟩
  · rw [state]; exact v.later
  · intro y u site
    obtain ⟨active,stable⟩ := v.survives selected assigned site caller (c := c.toCx) state owner unit
    refine ⟨active,stable,?_,fun _ => .inl (v.afterValue selected assigned site).2.atNode.within⟩
    exact fun _ => free.earlier (v.toDeclared site)

/-- The selected run separates every ordinary name recorded by setup
from the final specialized table, for any caller key. -/
theorem declaredNames {c : BodyLimits.ScanCx} (p : Phases w)
    (selected : BodyLimits.roots st = .ok rs) (state : c.st = st) :
    NoOverlap c p.declared := by
  rintro ⟨u,lo,hi⟩ present
  rw [state]
  apply Classical.byContradiction
  intro shadow
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  obtain ⟨j,mem,q,hit,_,write⟩ := resolutionOrigin p inj uniq shadow
  have line := lines p uniq mem
  exact present (write.throughAssignments (sp := ⟨lo,hi⟩) p line hit inj
    (write.headers (sp := ⟨lo,hi⟩) line hit inj))

/-- The assignment remains ordinary under a specialized caller. -/
theorem Visit.recording {j q} (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (caller : At w j q) {c : BodyLimits.ScanCx} (state : c.st = st)
    (owner : c.key = q.key) (unit : c.unit = row.valueUnit) : ValueRecording c x :=
  v.recordingOfDeclared selected assigned caller state owner unit (declaredNames p selected state)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
