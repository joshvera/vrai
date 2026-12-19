import SubstringInit
import CertificatePaths

namespace F0029.Cohort.Substring
open Machine TypedTLA Pipeline F0029.Certificate
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def checkedLength (k : Nat) : Bool :=
  (words k).all fun w => covers medium.model 132 (seed k (.seq w))

-- This is the remaining proof obligation. A prefix of lengths or an
-- executable search result alone cannot discharge the premise.
theorem medium_of_paths
    (paths : ∀ k ≤ 8, checkedLength k = true) :
    Safe medium.model ∧ medium.source.safe := by
  have h := paths_sound medium_global (by
    intro v hv
    rw [medium.starts] at hv
    obtain ⟨k,le,w,hw,rfl⟩ := (medium_initial.2 v).mp hv
    exact ⟨132,List.all_eq_true.mp (paths k le) _ hw⟩)
  exact ⟨h,medium.safe_iff.mp h⟩

theorem short_paths : checkedLength 0 = true ∧ checkedLength 1 = true := by
  exact ⟨by decide +kernel,by decide +kernel⟩

#print axioms medium_of_paths
#print axioms short_paths
end F0029.Cohort.Substring
