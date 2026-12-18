import Pipeline.Surface.Tr.Whole.Records.BodyConstantSupport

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
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    (cost : Cost sp (exprSites x) 1) (prior : OutsideValues st row.valueUnit x v.left) :
    Rest (slot row.valueUnit sp) v.before := by
  let a := quiet (slot row.valueUnit sp)
  have safe : Slots.Safe (a.home 0) headers := by
    unfold headers
    checker_slots
  have first := (safe (v.initial inj assigned cost) v.setup).1
  have same := ((Pass.step checkDepth).exprAt _ _).progress (b := true) v.run
  refine v.otherValues inj assigned cost v.prefixChecks (v.later.constants.trans same.constants) prior ?_
  refine v.types.keep (a := a) ?_ first
  intro b key h
  unfold checkType
  checker_slots

theorem Visit.afterValue (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    (prior : OutsideValues st row.valueUnit x v.left) :
    Rest (slot row.valueUnit x.sp (RecordingFrame.ordinarySlot row.valueUnit x.sp v.after))
      {v.after with cur := v.before.cur, body := v.before.body} := by
  let a := quiet (slot row.valueUnit x.sp) row.valueUnit
  have beginPass := v.beforeValue inj assigned (costRoot checkDepth x) prior
  have h := beginPass.atUnit row.valueUnit
  have init : State a (entering v.before row) :=
    h.keep rfl rfl rfl rfl rfl rfl rfl rfl h.calls rfl h.stored rfl rfl
  have last := atExpression init ⟨rfl,rfl⟩ rfl rfl (v.sourceRoom inj assigned x.sp).1
    (fun h => (BodyExpr.expectedResult h).1) v.run
  refine last.restore (t := {v.after with cur := v.before.cur, body := v.before.body})
    (m := ⟨0,none,false,false⟩) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl .free
  change Mode.mk v.before.cur v.after.within v.after.inMono v.after.synthetic = _
  rw [beginPass.cur,last.within,last.instance_,last.synthetic]
  rfl

theorem Visit.ordinaryStable (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (prior : OutsideValues st row.valueUnit x v.left)
    (later : OutsideValues st row.valueUnit x v.right) :
    RecordingFrame.ordinarySlot row.valueUnit x.sp st =
      RecordingFrame.ordinarySlot row.valueUnit x.sp v.after := by
  have inj := BodyLimits.roots_spanInjective selected
  apply v.throughJobs selected assigned (costRoot checkDepth x)
  exact v.otherValues inj assigned (costRoot checkDepth x) v.suffixChecks
    (Pass.intervals p).total.constants later (v.afterValue inj assigned prior)

theorem Visit.survives {j q} (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (prior : OutsideValues st row.valueUnit x v.left)
    (later : OutsideValues st row.valueUnit x v.right)
    (caller : At w j q) {c : Cx} (state : c.st = st) (owner : c.key = q.key)
    (unit : c.unit = row.valueUnit) :
    BodyStmt.TypeWrite.Survives c v.after x.sp := by
  have h := v.ordinary (BodyLimits.roots_spanInjective selected) c.key
  have off : (v.after.inMono || v.after.synthetic) = false := by
    rw [h.instance_,h.synthetic]; rfl
  refine ⟨fun on => by rw [off] at on; contradiction,?_⟩
  rw [unit,v.finalLookup selected assigned caller state owner (fun n => costRoot n x),
    BodyStmt.TypeWrite.slot,off,ite_eq_right (by decide),show v.after.cur = row.valueUnit from h.cur]
  exact v.ordinaryStable selected assigned prior later

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
