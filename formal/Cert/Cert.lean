import Cert.Sim
import Cert.ObsFair
import Cert.Compose
import Cert.Comp
import Cert.Cert
import Cert.Progress
import Cert.ProgressLex
import Cert.Live
import Cert.NodeCert
import Cert.LiveComplete
import Cert.Spock
import Cert.Backward
import Cert.Complete
import Cert.Explicit

/-! CI checks the axioms of these theorems: only `propext`, `Classical.choice`, `Quot.sound`. -/
#print axioms LeslieSim.CertOracle.refines_live
#print axioms LeslieSim.LiveOracle.refines
#print axioms LeslieSim.LGraph.check_iff
#print axioms SpockCert.certify_sound
#print axioms SpockCert.certify_total
#print axioms SpockCert.certifyChunk_all
#print axioms SpockIR.Val.eqB_sound
#print axioms LeslieSim.SafeOracle.refinesB
#print axioms LeslieSim.refines_fwd_bwd
#print axioms LeslieSim.fwd_bwd_complete
#print axioms LeslieSim.refines_iff_fin_trace
#print axioms LeslieSim.r_check
#print axioms LeslieSim.BackwardSim.soundness
#print axioms LeslieSim.fin_trace_refines
#print axioms LeslieSim.prophecy_no_forward
#print axioms TlcCert.certify_sound
#print axioms TlcCert.World.exact
#print axioms TlcCert.live_iff
