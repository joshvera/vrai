import CohortPrepared

namespace F0029.Cohort.Queens
open Machine TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def game : Checked queens "four" := (produce queens "four").get (by decide +kernel)

theorem prepared : Prepared game ["N"] ["n_is_positive"]
    ["type_invariant","invariant","no_solutions"] 1 false :=
  prepare _ (by decide +kernel)

#print axioms prepared
end F0029.Cohort.Queens
