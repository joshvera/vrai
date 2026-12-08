import Cert.Sim
import Cert.ObsFair
import Cert.Compose
import Cert.Comp
import Cert.Cert
import Cert.Progress
import Cert.ProgressLex
import Cert.Spock

/-! CI checks the axioms of these theorems: only `propext`, `Classical.choice`, `Quot.sound`. -/
#print axioms LeslieSim.CertOracle.refines_live
#print axioms SpockCert.certify_sound
#print axioms SpockIR.Val.eqB_sound
