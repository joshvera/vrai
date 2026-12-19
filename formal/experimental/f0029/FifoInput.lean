import CohortRaw
import ModelConstraints

namespace F0029.Cohort.Fifo
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def queue : Constrained fifo "three_messages" :=
  (produceConstrained fifo "three_messages").get (by decide +kernel)

def chan (v : Val) (ready ack : Bool) : Val :=
  .pair v (.pair (.int (if ready then 1 else 0)) (.int (if ack then 1 else 0)))
def state (a b : Val) (q : List Val) := Val.pair a (.pair b (.seq q))

theorem selected :
    queue.source.input.filters.refs.map Frame.Ref.key = [("State","q_constraint")] ∧
    queue.source.base.frame.header.invs.isEmpty = true ∧
    queue.model.invs.length = 1 ∧ queue.model.constraints.length = 1 ∧
    queue.model.deadlock = true ∧ (produce fifo "three_messages").isNone = true := by
  decide +kernel

#print axioms selected
#print axioms Frame.filtered_exact
#print axioms Constrained.request
end F0029.Cohort.Fifo
