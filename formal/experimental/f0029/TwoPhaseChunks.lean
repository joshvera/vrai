import TwoPhaseTree
import CertificateChunks

namespace F0029.TwoPhase
open Pipeline

elab "check_two_phase" : tactic => Certificate.certify checked.model certificate

set_option maxHeartbeats 24000000 in
theorem chunked : Safe checked.model ∧ checked.source.safe := by
  have ok : checkTree checked.model certificate = true := by check_two_phase
  have safe := checkTree_sound _ _ ok
  exact ⟨safe, checked.safe_iff.mp safe⟩

#print axioms chunked
end F0029.TwoPhase
