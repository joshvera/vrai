import CohortPrepared

namespace F0029.Cohort.Ewd
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def ring4 : Checked ewd840 "json" := (produce ewd840 "json").get (by decide +kernel)

def keys := ["N","sync_termination_detection::N","sync_termination_detection::NODES"]

theorem prepared : Prepared ring4 keys ["n_assumption"] ["inv"] 1 false :=
  prepare _ (by decide +kernel)

def output := Shape.named "sync_termination_detection::State" (.pair (.map .int .bool) .bool)

theorem linked :
    ring4.source.plan.ranges.map Prod.fst = ["Node","sync_termination_detection::Node"] ∧
    ring4.source.plan.methods.map (fun f => (f.key,f.result)) =
      [("terminated",.bool),("termination_detected",.bool),("termination_detection",.bool),
        ("inv",.bool),("as_td",output)] ∧
    ring4.constants.map Prod.snd = [.ok (.int 4),.ok (.int 4),
      .ok (.set [.int 0,.int 1,.int 2,.int 3])] := by decide +kernel

#print axioms prepared
#print axioms linked
end F0029.Cohort.Ewd
