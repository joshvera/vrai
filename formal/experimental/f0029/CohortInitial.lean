import CohortLarge
import Stores

namespace F0029.Cohort
open Machine TypedTLA Pipeline

/-- Only the local obligations at *all* initial states. This is weaker
than safety over every reachable state. -/
def Initial (c : Checked g name) :=
  c.model.Global ∧ ∀ v, c.model.Init v → c.model.Local v

set_option maxHeartbeats 64000000
set_option maxRecDepth 32768

theorem regular_initial : Initial regular :=
  Stores.startsWell_sound (by decide +kernel)

theorem nbacc_initial : Initial nbacc :=
  Stores.startsWell_sound (by decide +kernel)

theorem byzantine_initial : Initial byzantine :=
  Stores.startsWell_sound (by decide +kernel)

#print axioms regular_initial
#print axioms nbacc_initial
#print axioms byzantine_initial
end F0029.Cohort
