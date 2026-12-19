import SubstringInput
import CertificateTree

namespace F0029.Cohort.Substring
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

-- Quotation is untrusted. Check the full ordered list, including the
-- empty string, and the initialization error bit before splitting it.
elab "binaryStarts%" : term => return Lean.toExpr small.source.initial.1
def binary : List Val := binaryStarts%

theorem small_initial : small.model.evA (fun _ => none) small.model.init = (binary,false) := by
  decide +kernel

theorem binary_count : binary.length = 127 := by decide +kernel

#print axioms small_initial
#print axioms binary_count
end F0029.Cohort.Substring
