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
import Cert.Flat
import Cert.LiveChunk
import Cert.FairPath
import Cert.FairCore
import Cert.Marks
import Cert.ClosureTest
import Cert.Closure
import Cert.ClosureExamples
import Cert.Spock
import Cert.Backward
import Cert.Complete
import Cert.Explicit
import Cert.ExplicitExamples
import Cert.ExplicitComplete
import Cert.ExplicitBehaviour

/-! CI checks the axioms of these theorems: only `propext`, `Classical.choice`, `Quot.sound`. -/
#print axioms LeslieSim.CertOracle.refines_live
#print axioms LeslieSim.LiveOracle.refines
#print axioms LeslieSim.LGraph.check_iff
#print axioms LeslieSim.ProgressOracle.check_toLex
#print axioms LeslieSim.LiveOracle.check_intro
#print axioms LeslieSim.LiveOracle.liveNode_of_check
#print axioms SpockIR.Val.eqB_sound
#print axioms SpockIR.run_stepD_iff
/-! Non-vacuity: machine closure of the model's fairness (FairPath, FairCore, Marks,
ClosureTest, Closure). -/
#print axioms LeslieSim.LGraph.fairFrom_of_discharges
#print axioms LeslieSim.LGraph.FairCore.fairFrom
#print axioms LeslieSim.LGraph.Path.fairCore
#print axioms LeslieSim.LGraph.machineClosed_iff
#print axioms LeslieSim.LGraph.machineClosed_of_subaction
#print axioms LeslieSim.LGraph.core_greatest
#print axioms LeslieSim.LGraph.mcB_iff
#print axioms LeslieSim.LGraph.mcB_sound
#print axioms LeslieSim.LGraph.mcB_nil
#print axioms LeslieSim.LiveOracle.fair_extension
#print axioms LeslieSim.LiveOracle.refines_nonvacuous
#print axioms LeslieSim.LiveOracle.machineClosed_of_fair_extension
#print axioms LeslieSim.LiveOracle.fair_extension_iff
#print axioms LeslieSim.LGraph.reachB_sound
#print axioms LeslieSim.LiveOracle.reach_of_reachable
#print axioms LeslieSim.LGraph.reachB_complete
#print axioms LeslieSim.LGraph.reachB_iff
#print axioms LeslieSim.LiveOracle.reachable_iff
#print axioms LeslieSim.LiveOracle.not_closed_iff
#print axioms LeslieSim.mcDescend_reach
#print axioms LeslieSim.unreachable_not_reach
#print axioms LeslieSim.mcOpen_reach
#print axioms LeslieSim.LiveOracle.fair_extension_iff_reachable
#print axioms LeslieSim.mcPhantom_not_closed
#print axioms LeslieSim.mcConflict_not_closed
#print axioms LeslieSim.mcGap_closed
#print axioms LeslieSim.reachB_two_passes
#print axioms SpockIR.runAction_ok
#print axioms SpockIR.runAction_error
#print axioms SpockIR.run_stepD_bind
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
#print axioms TlcCert.certify_sound
#print axioms TlcCert.World.exact
#print axioms TlcCert.live_iff
#print axioms TlcCert.certify_fair_extension
#print axioms TlcCert.certify_nonvacuous
#print axioms TlcCert.certify_closure_iff_reachable
#print axioms TlcCert.certify_not_closed
#print axioms TlcCert.certify_init
#print axioms TlcCert.mcB_of_check
#print axioms TlcCert.certify_iff
#print axioms TlcCert.World.H_next
#print axioms TlcCert.certify_complete
#print axioms TlcCert.refines_of_certify
#print axioms TlcCert.certify_iff_refines
#print axioms TlcCert.World.refines_iff_behavioural
#print axioms TlcCert.certify_iff_behavioural
#print axioms TlcCert.World.behavioural_iff_direct
#print axioms TlcCert.certify_iff_direct
#print axioms TlcCert.fairness_of_stutterExpands
#print axioms TlcCert.ExplicitExamples.toggle_nonvacuous
#print axioms TlcCert.ExplicitExamples.noInit_check
#print axioms TlcCert.ExplicitExamples.noInit_vacuous
#print axioms TlcCert.ExplicitExamples.noInit_never_passes
#print axioms TlcCert.ExplicitExamples.phantom_never_passes
#print axioms TlcCert.ExplicitExamples.toggle_closed
#print axioms TlcCert.ExplicitExamples.noInit_reason
#print axioms SpockIR.successorsS_ok
#print axioms SpockIR.evalS_rename
#print axioms SpockIR.successors_rename_inv
#print axioms SpockIR.initStates_rename
#print axioms SpockIR.predicate_rename
#print axioms SpockIR.ex_renamed
