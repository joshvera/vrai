import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinarySettings

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open BodyHistory (bindRun bindResult okBind)
open BodyHistory.Slots (Mode)
open BodyLimits.Occurrence

variable {k : Focus} {u : Nat}
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

theorem Safe.behavior a b c (_a : Good k a) : Safe k (Check.behavior a b c) := by
  unfold Check.behavior
  ordinary_writes

theorem Safe.reached a : Safe k (Check.reached a) := by
  unfold Check.reached
  ordinary_writes

theorem Safe.actionsOf a b c d e (_a : Good k a) : Safe k (Check.actionsOf a b c d e) := by
  unfold Check.actionsOf
  ordinary_writes

theorem Safe.expectSetting a b c (_a : Good k a) : Safe k (Check.expectSetting a b c) := by
  unfold Check.expectSetting
  ordinary_writes

theorem Safe.refinement a b : Safe (k.home u) (Check.refinement a b) := by
  unfold Check.refinement
  ordinary_writes

theorem Safe.pushType a : Safe k (Check.pushType a) := by
  unfold Check.pushType
  ordinary_writes

theorem Safe.noStates a b : Safe k (Check.noStates a b) := by
  unfold Check.noStates
  simp only [pure_bind]
  ordinary_writes

theorem Safe.lowerModel (k : Focus) a : Safe (k.home 0) (Check.lowerModel a) := by
  unfold Check.lowerModel
  ordinary_writes

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
