import InductionSelect

namespace F0029.Induction.Run
open Machine TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

theorem initialized : startsOK checked = true := by decide +kernel

#print axioms initialized
end F0029.Induction.Run
