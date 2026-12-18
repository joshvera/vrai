import Pipeline.Surface.Tr.Whole.Records.BodySlotSettings

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

variable {k : Focus} {u : Nat}
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

theorem Safe.behavior a b c (_a : Good k a) : Safe k (Check.behavior a b c) := by
  unfold Check.behavior
  checker_slots

theorem Safe.reached a : Safe k (Check.reached a) := by
  unfold Check.reached
  checker_slots

theorem Safe.actionsOf a b c d e (_a : Good k a) : Safe k (Check.actionsOf a b c d e) := by
  unfold Check.actionsOf
  checker_slots

theorem Safe.expectSetting a b c (_a : Good k a) : Safe k (Check.expectSetting a b c) := by
  unfold Check.expectSetting
  checker_slots

theorem Safe.refinement a b : Safe (k.home u) (Check.refinement a b) := by
  unfold Check.refinement
  checker_slots

theorem Safe.pushType {ρ : Bool} {k : FocusAt ρ} a : Safe k (Check.pushType a) := by
  unfold Check.pushType
  checker_slots

theorem Safe.noStates a b : Safe k (Check.noStates a b) := by
  unfold Check.noStates
  simp only [pure_bind]
  checker_slots

theorem Safe.lowerModel (k : Focus) a : Safe (k.home 0) (Check.lowerModel a) := by
  unfold Check.lowerModel
  checker_slots

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
