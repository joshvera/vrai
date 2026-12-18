import Pipeline.Surface.Tr.Whole.Records.CheckerModelBase
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

set_option maxHeartbeats 300000
set_option maxRecDepth 4096

theorem Safe.lowerModel a : Safe (Check.lowerModel a) := by
  unfold Check.lowerModel
  checker_effect

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
