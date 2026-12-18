import Pipeline.Surface.Tr.Whole.Records.BodyConstantVisits
import Pipeline.Surface.Tr.Whole.Records.BodyTailSlot

/-! F0019, #440. The checker assigns a constant outside the caller's
specialization. Recover that mode and its resolution interval directly
from the declaration prefix, assignment and suffix. This snapshot precedes
callable checking and the final model pass. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots

variable {g : Graph} {m : String} {st : St} {w : History g m st}
  {p : Phases w} {k : String} {row : Check.ConstDef} {x : Expr}

theorem Visits.keep {s t : St} {ks f} (visits : Visits f s ks t)
    {a : Focus} (safe : ∀ b key, State (a.home 0) b → Slots.Safe (a.home 0) (f b key))
    (start : State (a.home 0) s) : State (a.home 0) t := by
  induction visits with
  | nil => exact start
  | cons one _ ih => exact ih ((safe _ _ start) start one).1

def reservedSlot (owner : String) (unit : Nat) (sp : Span) : Address :=
  { reserve owner with unit, span := sp }

theorem Visit.prefixMode (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (owner : String) :
    Rest (reservedSlot owner row.valueUnit x.sp) v.before := by
  let a := quiet (reservedSlot owner row.valueUnit x.sp)
  have initial : State (a.home 0) (BodyEntry.recordingStart st) := by
    rw [← recordingStartOfStable (w := w) (resolvedInputStability w)]
    apply startAt w.input rfl
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact inj
    · intro bad; contradiction
  have safe : Slots.Safe (a.home 0) headers := by
    unfold headers
    checker_slots
  have first := (safe initial v.setup).1
  have second : State (a.home 0) v.middle := by
    refine v.types.keep ?_ first
    intro b key h
    unfold checkType
    checker_slots
  refine v.prefixChecks.keep (a := a) ?_ second
  intro b key h
  unfold checkValue
  checker_slots

theorem Visit.active (v : Visit st p.declared k row x) : v.after.record = true := by
  have flags := (Pass.setupRun p.setup).2.1
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at flags
  exact (v.suffixChecks.progress valueSafe).record.symm.trans (congrArg Prod.fst flags)

theorem Visit.ordinary (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (owner : String) :
    State (quiet (reservedSlot owner row.valueUnit x.sp) row.valueUnit) v.after := by
  let a := quiet (reservedSlot owner row.valueUnit x.sp) row.valueUnit
  have prior := (v.prefixMode inj owner).atUnit row.valueUnit
  have start : State a (entering v.before row) :=
    prior.keep rfl rfl rfl rfl rfl rfl rfl rfl prior.calls rfl prior.stored rfl rfl
  have good : Good a x := .inr fun live => by
    have bad : (none : Option String) = some owner := live.2
    contradiction
  exact (Slots.Safe.expr _ _ good start v.run).1

open BodyLimits (ScanCx)

/-- The immediate snapshot uses the scanner's owner, even when the
caller is a specialization. No specialized table is populated yet. -/
theorem Visit.saved (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (c : ScanCx) :
    Saved {c with st := v.after, unit := row.valueUnit} v.after x.sp := by
  have h := v.ordinary inj c.key
  have off : (v.after.inMono || v.after.synthetic) = false := by
    rw [h.instance_,h.synthetic]; rfl
  have miss : v.after.monoTy.get? (c.key,row.valueUnit,x.sp.lo,x.sp.hi) = none := h.stored.1
  have unit : v.after.cur = row.valueUnit := h.cur
  refine ⟨v.active,⟨fun on => by rw [off] at on; contradiction,?_⟩,
    fun _ site _ => h.vacant c.key rfl site⟩
  simp only [Cx.tyAtRec,BodyStmt.TypeWrite.slot,off,miss,unit,Bool.false_eq_true,↓reduceIte]
  rfl

/-- This is the actual post-expectedV slot. Literal narrowing can
change its type, so use compatibility with the checked result. -/
theorem Visit.typed (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (c : ScanCx) :
    ∃ t, BodyLimits.typed {c.toCx with st := v.after, unit := row.valueUnit} x.sp = some t ∧
      Check.compatible t v.result.ty = true := by
  have flag := ((Pass.step checkDepth).exprAt _ _).progress (b := true) v.run
  obtain ⟨t,hit,ok,_⟩ := BodyStmt.TypeWrite.agreement v.run (flag.record.symm.trans v.active)
    (v.saved inj c).stable
  exact ⟨t,hit,ok⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
