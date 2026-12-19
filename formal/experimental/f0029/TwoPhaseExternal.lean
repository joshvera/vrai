import TwoPhaseTree

namespace F0029.TwoPhase
open Pipeline

/- P3 consumer. The producer supplies data only. -/
set_option maxHeartbeats 16000000 in
theorem external : Safe checked.model ∧ checked.source.safe := by
  have ok : checkTree checked.model certificate = true := by decide +kernel
  have safe := checkTree_sound _ _ ok
  exact ⟨safe, checked.safe_iff.mp safe⟩

#print axioms external
end F0029.TwoPhase
