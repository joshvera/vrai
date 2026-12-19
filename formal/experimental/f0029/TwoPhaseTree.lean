import TwoPhaseInput
import CertificateTree

/- P3 and P5 producer. Search runs as a separate process outside kernel reduction.
The next process imports a literal tree. No proof of search is exported. -/
namespace F0029.TwoPhase
open Pipeline TypedTLA

elab "two_phase_tree%" : term => Certificate.quoteTree checked.model 1000000

set_option maxHeartbeats 4000000 in
def certificate : VTree := two_phase_tree%

#print axioms certificate
end F0029.TwoPhase
