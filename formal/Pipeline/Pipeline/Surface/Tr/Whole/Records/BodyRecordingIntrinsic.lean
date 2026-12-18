import Pipeline.Surface.Tr.Whole.Records.BodyExprRecording

/-! F0019, #440. The expression lane's intrinsic checker induction
also covers the expressions reached by a lifted action. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open Slots (Address quiet)
open BodyExpr.Ordinary (Intrinsic FairBranches)

variable {policy : Policy} {r : Address}

/-- At full depth a fairness action has the same block and step
cases as a callable. Its expressions use the formula's unit. -/
theorem intrinsicBranches (ok : Passive policy) (values : ValueRules policy r)
    (bodies : Intrinsic policy r) : FairBranches policy r :=
  (formulaCalls ok values (fun j => bodies (quiet r j).mode)).branch

/-- The inherited mode includes the generated and instance flags.
Neither formula entry nor branch dispatch needs its own premise. -/
theorem Rules.ofIntrinsic (ok : Passive policy) (values : ValueRules policy r)
    (bodies : Intrinsic policy r) : Rules policy r :=
  bodies.rules ok values (intrinsicBranches ok values bodies)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
