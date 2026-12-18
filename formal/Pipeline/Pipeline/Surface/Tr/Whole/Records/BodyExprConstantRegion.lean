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

end ConstantRegion
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
