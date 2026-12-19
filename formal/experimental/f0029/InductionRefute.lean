import InductionSafety

namespace F0029.Induction.Run
open Machine TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

-- Only after an open preservation goal, try one substitution. No
-- work queue, fallback verdict from proof failure, or search for a trace.
def first : Val := checked.source.initial.1.headD (.bool false)
def post : Val := (checked.source.successors first).1.headD (.bool false)
def failure? : Option Nat :=
  (List.range checked.source.frame.header.invs.length).find?
    (fun i => failsAt checked i first post)

def failedIndex := failure?.get (by decide +kernel)

theorem broken : checked.source.starts first ∧
    (checked.source.frame.header.invs[failedIndex]?).isSome = true ∧
    failsAt checked failedIndex first post = true := by
  unfold Source.starts
  decide +kernel

theorem rejected : ¬ Preservation checked cols.rep :=
  (counterexample checked broken.2.2).2.2.2 cols.rep (base.2 first broken.1)

theorem violation : checked.Violation [post,first] failedIndex :=
  checked.violation (by decide +kernel) (by decide +kernel)

#eval (failedIndex,checked.source.frame.header.invs[failedIndex]?.map Frame.Ref.key)
#print axioms rejected
run_cmd audit ``rejected
#print axioms violation
run_cmd audit ``violation
end F0029.Induction.Run
