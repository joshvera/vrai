import Pipeline.Surface.Tr.Whole.Records.BodyRecordAbsence

/-! F0019, #440. Model checks can read and write name resolutions while
instantiating types and checking closures in a fresh body. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open BodyHistory BodyHistory.Slots

variable {k : FocusAt true} {params : List Param} {body : SExpr}

private theorem captures (e : SExpr) : Slots.Safe k (Check.captures e) := by
  unfold Check.captures
  checker_slots

/-- The lifted predicate or view sees syntax at the enclosing formula's
unit. Its captures are read from the actual enclosing checker body. -/
theorem formulaFunction (state ret what) (args : Good k params) (src : Good k body) :
    Slots.Safe k (Check.liftFn params body state ret what) := by
  have readCaptures := @captures k
  unfold Check.liftFn
  generalize Check.captures = read at readCaptures ⊢
  checker_slots

/-- A fairness closure invokes the action checker. Its branch can
contain further probes and record checks under the lifted scope. -/
theorem formulaAction (state) (args : Good k params) (src : Good k body) :
    Slots.Safe k (Check.liftAction params body state) := by
  have readCaptures := @captures k
  unfold Check.liftAction
  generalize Check.captures = read at readCaptures ⊢
  checker_slots

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
