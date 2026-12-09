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
import Cert.Kernel.TokenRing
import Cert.Kernel.IncrementLocked
import Cert.Kernel.LockHs
import Cert.Kernel.Peterson
import Cert.Backward
import Cert.Complete
import Cert.Bin
import Cert.ChunkLocal
import Cert.Sym
import Cert.SpockSym
import Cert.SpockSymFair
import Cert.Kernel.SymRing

/-! CI checks the axioms of these theorems: only `propext`, `Classical.choice`, `Quot.sound`. -/
#print axioms LeslieSim.CertOracle.refines_live
#print axioms LeslieSim.LiveOracle.refines
#print axioms LeslieSim.LGraph.check_iff
#print axioms SpockCert.certify_sound
#print axioms SpockCert.certify_total
#print axioms LeslieSim.LiveOracle.checkNode_congr
#print axioms SpockCert.certifyChunk_local
#print axioms SpockCert.certifyChunk_all
#print axioms SpockIR.Val.eqB_sound
#print axioms SpockCert.certify_sound_run
#print axioms SpockCert.certify_sound_act
#print axioms SpockIR.run_stepD_iff
#print axioms SpockCert.certifyIR_sound
#print axioms SpockCert.certifyIR_of_parts
#print axioms SpockCert.H_iff_run
#print axioms SpockCert.A_iff_run
#print axioms SpockIR.runAction_ok
#print axioms SpockIR.runAction_error
#print axioms SpockIR.run_stepD_bind
/-! Kernel-checked certificates (`decide +kernel`; no `Lean.ofReduceBool`). -/
#print axioms TokenRing.refines
#print axioms IncrementLocked.refines
#print axioms LockHs.refines
#print axioms Peterson.refines
#print axioms SpockIR.firstOk_outs
#print axioms SpockIR.run_stepD_bind_actionProg
#print axioms SpockIR.evalF_mono
#print axioms SpockIR.enabled_actionProg
#print axioms SpockIR.call_sem_error
#print axioms LeslieSim.SafeOracle.refinesB
#print axioms LeslieSim.refines_fwd_bwd
#print axioms LeslieSim.fwd_bwd_complete
#print axioms LeslieSim.refines_iff_fin_trace
#print axioms LeslieSim.r_check
#print axioms LeslieSim.BackwardSim.soundness
#print axioms LeslieSim.fin_trace_refines
#print axioms LeslieSim.prophecy_no_forward
#print axioms LeslieSim.LiveSym.expand_check
#print axioms LeslieSim.LiveSym.refines_spec
#print axioms LeslieSim.ring_live
#print axioms LeslieSim.Ren.refines_spec_unfolded
#print axioms LeslieSim.r3_live
#print axioms SpockCert.certifyQ_sound
#print axioms SpockCert.certifyQ_total
#print axioms LeslieSim.LiveSymOn.expand_check
#print axioms LeslieSim.LiveSymOn.refines_spec
#print axioms SpockCert.certifyQS_ucheck
#print axioms SpockCert.certifyQS_sound
#print axioms SpockCert.certifyQS_total
#print axioms SpockCert.certifyQSIR_sound
#print axioms SymRing.ring_refines
#print axioms SymRing.nl_naive_accepts
#print axioms SymRing.nl_rejects
#print axioms SpockIR.successorsS_ok
#print axioms SpockIR.evalS_rename
#print axioms SpockIR.successors_rename_inv
#print axioms SpockIR.initStates_rename
#print axioms SpockIR.predicate_rename
#print axioms SpockIR.ex_renamed
