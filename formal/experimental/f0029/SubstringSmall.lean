import CertificatePaths
import SubstringStarts

namespace F0029.Cohort.Substring
open Machine TypedTLA Pipeline F0029.Certificate
set_option maxRecDepth 32768
set_option maxHeartbeats 360000000

-- Each kernel decision checks a complete path. The final rfl requires
-- the remaining list to be empty, even if the quoted starts change.
theorem binary_paths : binary.all (covers small.model 96) = true := by
  iterate 127
    refine headPath (by decide +kernel) ?_
  rfl

theorem small_safe : Safe small.model ∧ small.source.safe := by
  have h := certifyPaths (by decide +kernel) small_initial
    (by intro h; have := binary_count; simp [h] at this) binary_paths
  exact ⟨h,small.safe_iff.mp h⟩

#print axioms binary_paths
#print axioms small_safe
end F0029.Cohort.Substring
