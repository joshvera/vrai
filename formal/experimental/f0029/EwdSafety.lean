import EwdTree

namespace F0029.Cohort.Ewd
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

elab "check_ewd" : tactic => Certificate.certify ring4.model tree

set_option maxHeartbeats 480000000 in
theorem closed : checkTree ring4.model tree = true := by check_ewd

theorem ewd_safe :
    Prepared ring4 keys ["n_assumption"] ["inv"] 1 false ∧
    Safe ring4.model ∧ ring4.source.safe := by
  have safe := checkTree_sound _ _ closed
  exact ⟨prepared,safe,ring4.safe_iff.mp safe⟩

#print axioms closed
#print axioms ewd_safe
end F0029.Cohort.Ewd
