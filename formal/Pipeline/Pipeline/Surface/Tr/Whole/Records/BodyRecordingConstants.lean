import Pipeline.Surface.Tr.Whole.Records.BodyRecordingScope
import Pipeline.Surface.Tr.Whole.Records.BodyConstantOrigin

/-! F0019, #440. Constant assignments are checked after the type pass.
Use the supplying unit and the actual scheduled expression. Keeping
a declaration in the table does not keep its initializer in scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St)
open Slots (Address Good quiet)
open BodyLayout.ConstantRows (Visits checkType checkValue valueSafe assignmentItem)

variable {policy : Policy} {r : Address} {s t st : St} {keys : List String}
  {g : Graph} {m : String} {w : History g m st}

/-- Only the values actually found in the committed table are checked. -/
def AssignmentSources (r : Address) (st : St) : Prop :=
  ∀ key row x, st.consts.get? key = some row → row.value = some x →
    Good (quiet r row.valueUnit) x

/-- Signature support already carries an assignment at its supplying
site. Project it only when the constant pass needs that expression. -/
theorem AssignmentSources.ofRegistry (p : Phases w)
    (sig : BodyExpr.Registry.SignatureSupport (quiet r) st) :
    AssignmentSources r p.declared := by
  intro key row x found assigned
  rw [← (Pass.intervals p).total.constants] at found
  obtain ⟨_,item,mem,src⟩ := assignmentItem p found assigned
  exact (sig _ _ mem).assignment src

open Slots (child Paid weight sourceFns functions costItem sourceWeight fileRoom weight_nil Room)
open BodyLimits.Occurrence (itemSites)

/-- If a method pays for the unique occurrence, each assignment
has a zero budget at that span. A keyed observation is inactive in
the ordinary assignment pass. -/
theorem AssignmentSources.ofCharge (p : Phases w) (inj : BodyLimits.SpanInjective st)
    (spent : r.owner = none → 1 ≤ weight r.span (sourceFns st r.unit)) :
    AssignmentSources r p.declared := by
  intro key row x found assigned
  rw [← (Pass.intervals p).total.constants] at found
  obtain ⟨lt,item,mem,src⟩ := assignmentItem p found assigned
  apply child.expr (d := checkDepth)
  intro live
  have unit : row.valueUnit = r.unit := live.1
  have full : weight r.span (sourceFns st row.valueUnit) = 1 := by
    apply Nat.le_antisymm (sourceWeight inj lt)
    rw [unit]
    exact spent live.2.symm
  have paid : Paid (quiet r row.valueUnit) (itemSites item) (weight r.span (functions item)) := by
    refine Paid.each costItem ?_ _ mem
    intro _
    change Room r.span _ (weight r.span (sourceFns st row.valueUnit))
    rw [full]
    exact fileRoom inj lt _
  have zero := paid live
  rw [show functions item = [] by cases src <;> rfl,weight_nil] at zero
  exact (src.room zero).none Slots.growsVisit

private theorem typePass (ok : Passive policy)
    (ty : ∀ u key sp, Walks policy (quiet r u) (Check.constTy key sp))
    (visits : Visits checkType s keys t) :
    Carries policy (Active (quiet r)) s t := by
  induction visits with
  | nil => exact .refl _
  | @cons b key u _ _ one _ ih =>
    apply Carries.trans _ ih
    suffices Walks policy (quiet r) (checkType b key) from this one
    unfold checkType
    exact (Walks.inUnit ok (ty _ _ _)).bind fun _ => Walks.pure _

private theorem valuePass (ok : Passive policy)
    (expr : ∀ u x ty, Good (quiet r u) x →
      Walks policy (quiet r u) (Check.expr x (some ty)))
    (visits : Visits checkValue s keys t) (sources : AssignmentSources r t) :
    Carries policy (Active (quiet r)) s t := by
  induction visits with
  | nil => exact .refl _
  | @cons b key u ks z one rest ih =>
    apply Carries.trans _ (ih sources)
    have same := ((valueSafe b key).progress (b := true) one).trans (rest.progress valueSafe)
    suffices Walks policy (quiet r) (checkValue b key) from this one
    unfold checkValue
    rw [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?,
      ← Std.HashMap.get?_eq_getElem?]
    cases hit : b.consts.get? key with
    | none => exact Walks.pure _
    | some row =>
      dsimp only [Option.get!_some]
      cases value : row.value with
      | none => exact Walks.pure _
      | some x =>
        have good := sources key row x (same.constants ▸ hit) value
        apply Walks.inUnit ok
        exact (Walks.withBody ok (expr _ _ _ good)).bind fun _ => Walks.pure _

/-- A clean definition pass commits both lists. In particular the value
callback runs at the assignment unit, which can differ from the unit
where the type was declared. -/
theorem definedConstants (ok : Passive policy)
    (ty : ∀ u key sp, Walks policy (quiet r u) (Check.constTy key sp))
    (expr : ∀ u x ty, Good (quiet r u) x →
      Walks policy (quiet r u) (Check.expr x (some ty)))
    (sources : AssignmentSources r t) (run : Check.defineConsts.run s = .ok ([],t)) :
    Carries policy (Active (quiet r)) s t := by
  obtain ⟨_,types,values⟩ := BodyLayout.ConstantRows.passes run
  exact (typePass ok ty types).trans (valuePass ok expr values sources)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
