import Composed.Act
import Composed.System
import Composed.Lentil
import Composed.Stutter
import Composed.TypedTLA
import Composed.Velvet
import Composed.Veil
import Composed.LentilTLA
import Composed.LeslieBridge
import Composed.Examples.Net
import Composed.Effects
import Composed.EffectLift
import Composed.EffectReplay
import Composed.EffectKeyed
import Composed.EffectHidden
import Composed.EffectAbort
import Composed.Examples.NetEffect
import Composed.Examples.LeslieSim

/-!
# Composed semantics for Spock (F0013)

A monadic step layer (`Composed.Act`) under Typed TLA's temporal layer, with the bridge between
them proved, and embeddings of Typed TLA's actions and Lentil's (Veil's) temporal operators.

CI checks the axioms of the theorems listed below, and no others: it fails if one of them
depends on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`. A `sorry` anywhere
in the package fails the build through its warning.
-/

#print axioms Composed.Act.wlp_bind
#print axioms Composed.Act.wpD_bind
#print axioms Composed.Act.wpD_loop
#print axioms Composed.Act.wpA_bind
#print axioms Composed.Act.wlp_loop_inv
#print axioms Composed.Act.wpD_loop_var
#print axioms Composed.Act.wpD_iff
#print axioms Composed.Act.diverges_loop
#print axioms Composed.Act.wlp_iff_not_wpA
#print axioms Composed.Act.eval_lists
#print axioms Composed.Act.wp_iff_eval
#print axioms Composed.Act.eval_mono
#print axioms Composed.Act.eval_complete
#print axioms Composed.Act.eval_incomplete_pred
#print axioms Composed.Act.toTransition_iff_wpA
#print axioms Composed.Act.triple_preserves
#print axioms Composed.Act.triple_noErr
#print axioms Composed.Spec.inv_rule
#print axioms Composed.Spec.isBehavior_stutter
#print axioms Composed.weak_fairness_iff
#print axioms Composed.strong_fairness_iff
#print axioms Composed.lentil_leads_to_iff
#print axioms Composed.weak_fairness_stutter_counterexample
#print axioms Composed.weakFair_stutterAt
#print axioms Composed.strongFair_stutterAt
#print axioms Composed.weak_fairness_iff_of_irrefl
#print axioms Composed.strong_fairness_iff_of_irrefl
#print axioms Composed.weak_fairness_divStutter_counterexample
#print axioms Composed.Spec.inv_rule_total
#print axioms Composed.Spec.inv_rule_exec
#print axioms Composed.Spec.isExec_iff_of_refl
#print axioms Composed.Spec.isExec_blocked_counterexample
#print axioms Composed.Spec.isExec_divergent_counterexample
#print axioms Composed.Spec.deadlocked_divergent_counterexample
#print axioms Composed.denote_ok
#print axioms Composed.denote_err
#print axioms Composed.toTransition_ofAction
#print axioms Composed.errs_ofAction
#print axioms Composed.toTransition_ofAction_sem
#print axioms Composed.halts_ofAction
#print axioms Composed.listed_ofAction
#print axioms Composed.Velvet.wp_sound
#print axioms Composed.Velvet.wp_iff
#print axioms Composed.Velvet.wp_false_incomplete
#print axioms Composed.Velvet.wp_false_incomplete_state
#print axioms Composed.Velvet.loop_var_incomplete
#print axioms Composed.Velvet.naive_false_assume
#print axioms Composed.Velvet.naive_false_spin
#print axioms Composed.Veil.wpD_iff
#print axioms Composed.Veil.wpAng_iff
#print axioms Composed.Veil.toTransition_iff
#print axioms Composed.Veil.enabled_iff
#print axioms Composed.Veil.toTransitionDerived_iff
#print axioms Composed.Veil.operational_iff
#print axioms Composed.Veil.demonFail_partial
#print axioms Composed.Veil.exception_keeps_state
#print axioms Composed.Examples.Net.safe
#print axioms Composed.Examples.Net.delivered
#print axioms Composed.toLentil_iff
#print axioms Composed.toLentil_stutter
#print axioms Composed.wf_iff
#print axioms Composed.sf_iff
#print axioms Composed.wf_stutter
#print axioms Composed.sf_stutter
#print axioms Composed.spec_iff
#print axioms Composed.spec_stutter
#print axioms Composed.refines
#print axioms Composed.refines_formula
#print axioms Composed.spec_not_le_veil_closure
#print axioms Composed.Lentil.wf_id_of_irrefl
#print axioms Composed.Lentil.wf_eq_wf_id
#print axioms Composed.wf_refine
#print axioms Composed.sf_refine
#print axioms Composed.Act.toTransition_orSkip
#print axioms Composed.spec_refines_inv
#print axioms Composed.wf_id_iff_of_irrefl_on
#print axioms Composed.RefinesVia.trans
#print axioms Composed.Act.enabled_iff_not_wlp
#print axioms Composed.Act.tlaEnabled_iff_not_wlp
#print axioms Composed.Prog.soundness
#print axioms Composed.Prog.wlp_specOf
#print axioms Composed.Prog.run_handle
#print axioms Composed.Prog.refines_specOf_iff
#print axioms Composed.Prog.runL_ok_covers
#print axioms Composed.Prog.steps_iff
#print axioms Composed.Act.listed_zoom
#print axioms Composed.Act.run_zoom
#print axioms Composed.Handler.within_at
#print axioms Composed.Handler.covers_at
#print axioms Composed.Prog.run_replay
#print axioms Composed.Prog.checkLines_sound
#print axioms Composed.Prog.checkLines_complete
#print axioms Composed.Prog.checkLines_exact
#print axioms Composed.Prog.verdict_exact
#print axioms Composed.Prog.wStep_iff
#print axioms Composed.Prog.countHeads_log
#print axioms Composed.Prog.live_within_not_enough
#print axioms Composed.Examples.NetEffect.drain_safe
#print axioms Composed.Examples.NetEffect.wire_log
#print axioms Composed.Prog.wlp_mono
#print axioms Composed.Prog.covers_iff_wpA
#print axioms Composed.Prog.runL_sim
#print axioms Composed.Prog.psim_world
#print axioms Composed.Prog.hsim_world
#print axioms Composed.Handler.refines_at
#print axioms Composed.Prog.steps_sim
#print axioms Composed.Prog.verdict_accepts
#print axioms Composed.Examples.NetEffect.fifo_driver
#print axioms Composed.Examples.NetEffect.fifo_not_covers_bag
#print axioms Composed.Prog.hsim_inv
#print axioms Composed.Prog.hsim_snd
#print axioms Composed.Handler.refines_sum
#print axioms Composed.Handler.hsim_sum
#print axioms Composed.Prog.wStep_lStep
#print axioms Composed.Prog.steps_reach
#print axioms Composed.Examples.NetEffect.lossy_refines
#print axioms Composed.Prog.driver_accepted
#print axioms Composed.Prog.hsim_fst
#print axioms Composed.Handler.hsim_pair
#print axioms Composed.Examples.NetEffect.flakyFifo_driver
#print axioms Composed.Prog.covers_iff_hsim
#print axioms Composed.Examples.NetEffect.bag_driver_accepted
#print axioms Composed.Examples.NetEffect.stranded
#print axioms Composed.Examples.NetEffect.countFifo_hsim
#print axioms Composed.Examples.NetEffect.no_line
#print axioms Composed.Examples.NetEffect.log_continues
#print axioms Composed.Handler.refines_keyed
#print axioms Composed.Handler.within_keyed
#print axioms Composed.Handler.covers_keyed
#print axioms Composed.Handler.keyed_frame
#print axioms Composed.Prog.hsim_keyed
#print axioms Composed.Prog.runL_keeps
#print axioms Composed.Prog.keyed_frame_prog
#print axioms Composed.Prog.keyed_verdict_accepts
#print axioms Composed.Prog.keyed_driver_accepted
#print axioms Composed.Prog.hsteps_eq
#print axioms Composed.Prog.hsteps_none
#print axioms Composed.Prog.reach_iff_unlabelled
#print axioms Composed.Prog.hsteps_iff_frontier
#print axioms Composed.Prog.hsteps_iff_witness
#print axioms Composed.Prog.hsteps_iff_conforms
#print axioms Composed.Prog.hsteps_reach
#print axioms Composed.Prog.run_hid
#print axioms Composed.Prog.hsim_hid
#print axioms Composed.Prog.wStepIn_iff
#print axioms Composed.Prog.wStepIn_view
#print axioms Composed.Prog.hstepsIn_iff_of_view
#print axioms Composed.Prog.hsim_keyedOn
#print axioms Composed.Prog.runL_within
#print axioms Composed.Prog.mem_closeB
#print axioms Composed.Prog.closeB_complete
#print axioms Composed.Prog.closeB_nodup
#print axioms Composed.Prog.Hidden.close_nodup
#print axioms Composed.Prog.Hidden.close_complete_up
#print axioms Composed.Prog.closeB_closed
#print axioms Composed.Prog.hiddenSim1_ofActs
#print axioms Composed.Prog.hiddenSim_ofActs
#print axioms Composed.Prog.reachK_sim
#print axioms Composed.Prog.reachK_sim_mul
#print axioms Composed.Prog.Hidden.complete_ofActs
#print axioms Composed.Prog.Hidden.close_sound
#print axioms Composed.Prog.Hidden.close_exact
#print axioms Composed.Prog.Hidden.closeK_exact
#print axioms Composed.Prog.Closer.run_handler
#print axioms Composed.Prog.gcheckLines_sound
#print axioms Composed.Prog.gcheckLines_exact
#print axioms Composed.Prog.gverdict_exact
#print axioms Composed.Prog.gverdict_exact_in
#print axioms Composed.Prog.gverdict_complete
#print axioms Composed.Prog.gverdict_complete_in
#print axioms Composed.Prog.hcheckLines_complete
#print axioms Composed.Prog.hverdict_exact
#print axioms Composed.Prog.hverdictK_exact
#print axioms Composed.Prog.hverdictIn_exact
#print axioms Composed.Prog.hverdictKIn_exact
#print axioms Composed.Prog.hverdictK_of_reject
#print axioms Composed.Prog.hsteps_sim
#print axioms Composed.Prog.gverdict_accepts
#print axioms Composed.Prog.gverdict_accepts_in
#print axioms Composed.Prog.gverdict_accepts_up
#print axioms Composed.Prog.hverdictIn_accepts_up
#print axioms Composed.Prog.hverdict_accepts
#print axioms Composed.Prog.hverdictIn_accepts
#print axioms Composed.Prog.hverdictK_accepts
#print axioms Composed.Prog.hverdictKIn_accepts
#print axioms Composed.Prog.hverdictK_accepts_mul
#print axioms Composed.Prog.hverdictKIn_accepts_mul
#print axioms Composed.Prog.hdriver_accepted
#print axioms Composed.Prog.hcheckLinesIn_complete
#print axioms Composed.Prog.hdriverIn_accepted
#print axioms Composed.Prog.hdriverKIn_accepted
#print axioms Composed.Prog.runL_cut_some
#print axioms Composed.Prog.psim_cut
#print axioms Composed.Prog.listed_cut
#print axioms Composed.Prog.errL_iff
#print axioms Composed.Prog.errL_sim
#print axioms Composed.Prog.abort_related
#print axioms Composed.Prog.rollback_related
#print axioms Composed.Prog.aborts_only_harness
#print axioms Composed.Prog.hsteps_abort_iff
#print axioms Composed.Prog.abort_ends
#print axioms Composed.Prog.abort_ends_gap
#print axioms Composed.Prog.asteps_lines
#print axioms Composed.Prog.errFound_exact
#print axioms Composed.Prog.errFound_complete
#print axioms Composed.Prog.abortOk_exact
#print axioms Composed.Prog.faultOk_exact
#print axioms Composed.Prog.blocksOk_exact
#print axioms Composed.Prog.acheck_exact_gap
#print axioms Composed.Prog.acheck_exact
#print axioms Composed.Prog.acheck_exact_in
#print axioms Composed.Prog.acheck_after_abort
#print axioms Composed.Prog.acheck_only_harness
#print axioms Composed.Prog.aborts_harness_sim
#print axioms Composed.Prog.aborts_end_sim
#print axioms Composed.Prog.fault_workload_sim
#print axioms Composed.Prog.acheck_end
#print axioms Composed.Prog.acheck_end_in
#print axioms Composed.Prog.acheck_harness
#print axioms Composed.Prog.acheck_at_end
#print axioms Composed.Prog.acheck_fault
#print axioms Composed.Prog.adriver_accepted
#print axioms Composed.Prog.adriver_fault_found
#print axioms Composed.Examples.NetEffect.stranded_site
#print axioms Composed.Examples.NetEffect.stranded_abort
#print axioms Composed.Examples.NetEffect.abort_at_end
#print axioms Composed.Examples.NetEffect.entry_after_abort
#print axioms Composed.Examples.NetEffect.workload_fault
#print axioms Composed.Examples.NetEffect.sendBoom_harness_at_end
#print axioms Composed.Examples.NetEffect.sendBoom_fault
#print axioms Composed.Examples.NetEffect.zero_op_harness_rejected
#print axioms Composed.Examples.NetEffect.sendRecv_notEnabled
#print axioms Composed.Examples.NetEffect.flaky_rollback
#print axioms Composed.Examples.NetEffect.recv2_blocks
#print axioms Composed.Examples.NetEffect.recv2_notEnabled
#print axioms Composed.Examples.NetEffect.first_op_notEnabled
#print axioms Composed.Examples.NetEffect.bag_driver_aborted
#print axioms Composed.Examples.NetEffect.hidden_log
#print axioms Composed.Examples.NetEffect.bag_driver_hidden
#print axioms Composed.Examples.NetEffect.hidden_abort
#print axioms Composed.Examples.NetEffect.dup_rejected
#print axioms Composed.Examples.NetEffect.wi_rejected_between
#print axioms Composed.Examples.NetEffect.wi_accepted
#print axioms Composed.Examples.NetEffect.obs_after_hidden_rejected
#print axioms Composed.Examples.NetEffect.obs_after_hidden_accepted
#print axioms Composed.Examples.NetEffect.wi_abort
#print axioms Composed.Examples.NetEffect.wi_notEnabled
#print axioms Composed.Examples.NetEffect.wi_driver_hidden_accepted
#print axioms Composed.Examples.NetEffect.move2_sim
#print axioms Composed.Examples.NetEffect.wi_driver_hidden
#print axioms Composed.Examples.NetEffect.flush_sim
#print axioms Composed.Examples.NetEffect.keyed_bag_driver
#print axioms Composed.Examples.NetEffect.keyed_bag_driver_accepted
#print axioms Composed.Examples.NetEffect.kdeliver_frame
#print axioms Composed.Examples.NetEffect.keyed_hidden_log
#print axioms Composed.Examples.NetEffect.keyed_bag_driver_hidden
#print axioms Composed.Examples.NetEffect.keyed_bag_driver_aborted
#print axioms Composed.Examples.NetEffect.keyed_dedup
#print axioms Composed.Examples.NetEffect.keyed_ring_saturates
#print axioms Composed.Examples.NetEffect.keyed_ring_driver
#print axioms Composed.spec_iff_safety_stutter
#print axioms Composed.spec_iff_safety
#print axioms Composed.wf_iff_leslie
#print axioms Composed.sf_iff_leslie
#print axioms Composed.spec_simulation
#print axioms Composed.spec_fair_simulation
#print axioms Composed.Leslie.SimulationRel.soundness
#print axioms Composed.Leslie.FairObsSim.refines
#print axioms Composed.Leslie.BackwardSim.soundness
#print axioms Composed.Leslie.BackwardSim.preserves_invariant
#print axioms Composed.Leslie.ObsSim.refines
#print axioms Composed.Leslie.StutterExpands.stutterEquiv
#print axioms Composed.stutterExpands_formula
#print axioms Composed.spec_wf_simulation
#print axioms Composed.tickerSelf_spec_wf
