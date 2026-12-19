import CohortTrees
import CertificateChunks

namespace F0029.Cohort
open Pipeline

elab "check_ring" : tactic => Certificate.certify ring.model ringTree
elab "check_forks" : tactic => Certificate.certify forks.model forksTree

set_option maxHeartbeats 160000000

theorem forks_closed : checkTree forks.model forksTree = true := by check_forks

theorem forks_safe : Safe forks.model ∧ forks.source.safe := by
  have safe := checkTree_sound _ _ forks_closed
  exact ⟨safe,forks.safe_iff.mp safe⟩

theorem ring_closed : checkTree ring.model ringTree = true := by check_ring

theorem ring_safe : Safe ring.model ∧ ring.source.safe := by
  have safe := checkTree_sound _ _ ring_closed
  exact ⟨safe,ring.safe_iff.mp safe⟩

#print axioms forks_safe
#print axioms ring_safe
end F0029.Cohort
