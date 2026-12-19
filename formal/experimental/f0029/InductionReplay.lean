import InductionSample
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

-- The supplied history is chronological. The replay API is newest first.
def history := (samples.map encode).reverse
def failedSlot := ((List.range checked.source.frame.header.invs.length).find?
  (fun i => replayInv checked.model history (checked.source.index i))).get (by decide +kernel)

theorem replayed : checked.Violation history failedSlot :=
  checked.violation (by decide +kernel) (by decide +kernel)

#eval (failedSlot,checked.source.frame.header.invs[failedSlot]?.map Frame.Ref.key)
#print axioms replayed
run_cmd audit ``replayed
end F0029.Induction.Run
