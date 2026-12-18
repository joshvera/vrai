import Pipeline.Surface.Tr.Whole.Records.BodyRecordingScope

/-! F0019, #440. Constant assignments are checked after the type pass.
Use the supplying unit and the actual scheduled expression. Keeping
a declaration in the table does not keep its initializer in scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St)
open Slots (Address Good quiet)
open BodyLayout.ConstantRows (Visits checkType checkValue valueSafe)

variable {policy : Policy} {r : Address} {s t : St} {keys : List String}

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
