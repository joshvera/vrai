import CohortPrepared
import CertificateTree

namespace F0029.Cohort
open Machine TypedTLA Pipeline

set_option maxHeartbeats 48000000
set_option maxRecDepth 32768

theorem inductive_safe : Safe cons.model ∧ cons.source.safe :=
  cons.verified (fuel := 6) (by decide +kernel)

-- Search suggests the lists only. Each literal must pass the independent
-- replay and the fault checks in the kernel, at the raw request's index.
elab "threeDisks_trace%" : term => return Lean.toExpr (findBad threeDisks.model 8)
def threeDisksTrace : List Val := threeDisks_trace%

theorem threeDisks_fails : threeDisksTrace.length = 8 ∧ threeDisks.Violation threeDisksTrace 0 := by
  exact ⟨by decide +kernel,threeDisks.violation (by decide +kernel) (by decide +kernel)⟩

elab "fiveDisks_trace%" : term => return Lean.toExpr (findBad fiveDisks.model 32)
def fiveDisksTrace : List Val := fiveDisks_trace%

theorem fiveDisks_fails : fiveDisksTrace.length = 32 ∧ fiveDisks.Violation fiveDisksTrace 0 := by
  exact ⟨by decide +kernel,fiveDisks.violation (by decide +kernel) (by decide +kernel)⟩

elab "river_trace%" : term => return Lean.toExpr (findBad river.model 12)
def riverTrace : List Val := river_trace%

theorem river_fails : riverTrace.length = 12 ∧ river.Violation riverTrace 0 := by
  exact ⟨by decide +kernel,river.violation (by decide +kernel) (by decide +kernel)⟩

#print axioms inductive_safe
#print axioms threeDisks_fails
#print axioms fiveDisks_fails
#print axioms river_fails
end F0029.Cohort
