import NbaccTree
import CertificateChunks

namespace F0029.Cohort
open Pipeline

elab "check_nbacc" : tactic => Certificate.certify nbacc.model nbaccTree

set_option maxHeartbeats 480000000 in
theorem nbacc_closed : checkTree nbacc.model nbaccTree = true := by
  check_nbacc

/-- The selected model requests the generated state predicate and
deadlock checking. The declared validity method is not a request. -/
theorem nbacc_safe :
    Prepared nbacc ["N","PROCS"] ["n_is_natural"] [] 1 true ∧
    Safe nbacc.model ∧ nbacc.source.safe := by
  have safe := checkTree_sound _ _ nbacc_closed
  exact ⟨nbacc_prepared,safe,nbacc.safe_iff.mp safe⟩

#print axioms nbacc_closed
#print axioms nbacc_safe
end F0029.Cohort
