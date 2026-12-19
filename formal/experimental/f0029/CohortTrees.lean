import CohortLarge
import CertificateTree

namespace F0029.Cohort
open Pipeline

elab "ring_tree%" : term => Certificate.quoteTree ring.model 1000
elab "forks_tree%" : term => Certificate.quoteTree forks.model 1000

set_option maxHeartbeats 16000000
def ringTree : VTree := ring_tree%
def forksTree : VTree := forks_tree%

#guard ringTree.toList.length == 723 && forksTree.toList.length == 58
end F0029.Cohort
