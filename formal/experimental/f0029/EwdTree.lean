import EwdInput
import CertificateControls

namespace F0029.Cohort.Ewd
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

elab "ewd_tree%" : term => Certificate.quoteTree ring4.model 4096
def tree : VTree := ewd_tree%
#guard tree.toList.length == 1566 && (Certificate.plan ring4.model tree).size == 43
#guard Certificate.inspectPlan ring4.model tree == some (13938,9191)
#print axioms tree

end F0029.Cohort.Ewd
