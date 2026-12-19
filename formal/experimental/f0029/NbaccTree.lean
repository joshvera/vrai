import CohortLarge
import CertificateTree

namespace F0029.Cohort
open Pipeline

-- Search supplies a candidate only. Check the quoted literal in a
-- different process, using the original two-process model.
elab "nbacc_tree%" : term => Certificate.quoteTree nbacc.model 10000

set_option maxHeartbeats 48000000 in
def nbaccTree : VTree := nbacc_tree%

#guard nbaccTree.toList.length == 3016
#print axioms nbaccTree
end F0029.Cohort
