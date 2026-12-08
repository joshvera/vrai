import Composed.Act
import Composed.System
import Composed.Lentil
import Composed.Stutter
import Composed.TypedTLA
import Composed.Velvet
import Composed.Veil
import Composed.Same
import Composed.EvalFuel
import Composed.Finite
import Composed.DecideGraph
import Composed.DecideSearch
import Composed.Decide
import Composed.DecideVelvet
import Composed.DecideScale
import Composed.LentilTLA
import Composed.LeslieBridge
import Composed.Examples.Net
import Composed.Effects
import Composed.EffectLift
import Composed.EffectReplay
import Composed.Examples.NetEffect
import Composed.EffectCommit
import Composed.Examples.NetCommit
import Composed.EffectFrame
import Composed.EffectSource
import Composed.Examples.NetSource
import Composed.EffectSourcePrefix
import Composed.EffectSourceCommit
import Composed.Examples.NetTerms
import Composed.Examples.LeslieSim
import Composed.Lawful
import Composed.Examples.LawfulCounter
import Composed.SemWP
import Composed.Examples.LawfulCounterWP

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
#print axioms Composed.Act.NoGuard.run
#print axioms Composed.Prog.prefix_of_runL
#print axioms Composed.Prog.opsLive_of_oneOp
#print axioms Composed.Prog.pending_loop
#print axioms Composed.Prog.committed_completes
#print axioms Composed.Prog.committed_extends
#print axioms Composed.Prog.committed_line
#print axioms Composed.Prog.committed_wline
#print axioms Composed.Examples.NetEffect.wacts_extend
#print axioms Composed.Examples.NetEffect.drain_extends
#print axioms Composed.Examples.NetEffect.recv2_not_opsLive
#print axioms Composed.Examples.NetEffect.recv2_no_extension
#print axioms Composed.Examples.NetEffect.sendGuard_not_committed
#print axioms Composed.Examples.NetEffect.sendGuard_no_run
#print axioms Composed.Examples.NetEffect.sendSpin_not_halts
#print axioms Composed.Examples.NetEffect.sendFail_not_safe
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
#print axioms Composed.Act.Equiv.pick
#print axioms Composed.Act.eval_stable
#print axioms Composed.Act.eval_halts
#print axioms Composed.Act.halts_iff_eval
#print axioms Composed.Act.run_iff_exists_eval
#print axioms Composed.Act.diverges_iff_eval
#print axioms Composed.Act.wpD_iff_eval
#print axioms Composed.Act.wp_iff_exists_eval
#print axioms Composed.Act.wlp_iff_forall_eval
#print axioms Composed.Act.wpA_iff_eval
#print axioms Composed.Act.toTransition_iff_eval
#print axioms Composed.Act.eval_noLoop
#print axioms Composed.Enum.mem_witnesses
#print axioms Composed.Enum.mem_pis
#print axioms Composed.Dom.mem_ofPred
#print axioms Composed.Act.same_pick_ofPred
#print axioms Composed.Act.decWpD
#print axioms Composed.Velvet.same_ofVelvetL
#print axioms Composed.Velvet.listed_ofVelvetL
#print axioms Composed.Velvet.run_ofVelvet_iff_eval
#print axioms Composed.Velvet.halts_ofVelvet_iff_eval
#print axioms Composed.Velvet.wp_ofVelvet_iff_eval
#print axioms Composed.Velvet.wp_eval_sound
#print axioms Composed.Velvet.wp_false_eval
#print axioms Composed.Velvet.wp_iff_eval
#print axioms Composed.Velvet.wp_iff_eval_loopFree
#print axioms Composed.Velvet.wp_true_iff_eval
#print axioms Composed.Velvet.decWp
#print axioms Composed.Velvet.wp_pickNotOne
#print axioms Composed.Velvet.not_wp_pickNotOne
#print axioms Composed.Velvet.wp_pickBelow
#print axioms Composed.Velvet.eval_tosses
#print axioms Composed.Velvet.halts_tosses
#print axioms Composed.Velvet.wp_tosses
#print axioms Composed.Velvet.eval_coin_gives_up
#print axioms Composed.Velvet.diverges_coin
#print axioms Composed.Velvet.not_wp_false_coin
#print axioms Composed.Velvet.not_wp_true_coin
#print axioms Composed.Velvet.no_listing_pickThenCount
#print axioms Composed.Velvet.eval_pickThenCount
#print axioms Composed.Veil.same_ofVeilL
#print axioms Composed.Veil.listed_ofVeilL
#print axioms Composed.Veil.eval_fuel
#print axioms Composed.Veil.halts_iff_eval
#print axioms Composed.Veil.run_iff_eval
#print axioms Composed.Veil.run_ofVeil_iff_eval
#print axioms Composed.Veil.halts_ofVeil_iff_eval
#print axioms Composed.Veil.wpD_ofVeil_iff_eval
#print axioms Composed.Veil.wpD_iff_eval
#print axioms Composed.Veil.wpAng_iff_eval
#print axioms Composed.Veil.toTransition_iff_eval
#print axioms Composed.Veil.decWpD
#print axioms Composed.Veil.decWpAng
#print axioms Composed.Veil.decToTransition
#print axioms Composed.Veil.toTransition_flip
#print axioms Composed.Veil.toTransition_pickFun
#print axioms Composed.Veil.wpD_pickFun
#print axioms Composed.Act.Equiv.bind
#print axioms Composed.Act.Equiv.loop
#print axioms Composed.Act.Equiv.pure_bind
#print axioms Composed.Act.Equiv.bind_pure
#print axioms Composed.Act.Equiv.bind_assoc
#print axioms Composed.Act.Equiv.loop_unfold
#print axioms Composed.Act.Equiv.of_readings
#print axioms Composed.Act.Equiv.wpD_iff
#print axioms Composed.Sem.mk_bind
#print axioms Composed.Sem.mk_loop
#print axioms Composed.Sem.instLawfulMonad
#print axioms Composed.Sem.loop_unfold
#print axioms Composed.Sem.ext_readings
#print axioms Composed.Sem.wpD_bind
#print axioms Composed.Sem.wpD_and
#print axioms Composed.Sem.wlp_loop_inv
#print axioms Composed.Sem.wpD_loop_var
#print axioms Composed.Sem.diverge_ne_pure
#print axioms Composed.Sem.instWPMonad
#print axioms Composed.Sem.wp_apply_mk
#print axioms Composed.Sem.triple_iff
#print axioms Composed.Examples.LawfulCounter.tick_spec
#print axioms Composed.Examples.LawfulCounter.tick_wp
#print axioms Composed.Sem.instStdWPMonad
#print axioms Composed.Sem.stdWP_wp_iff
#print axioms Composed.Sem.stdWP_wp_bind_eq
#print axioms Composed.Examples.LawfulCounter.tick_spec_stdWP
#print axioms Composed.Examples.LawfulCounter.tick_wp_stdWP
#print axioms Composed.Act.equiv_iff_wpD
#print axioms Composed.Sem.ext_wpD
#print axioms Composed.Sem.wp_not_injective
#print axioms Composed.Partial.instWPMonad
#print axioms Composed.Partial.wp_apply
#print axioms Composed.Prog.loopRun_of_runL
#print axioms Composed.Prog.framed_inWorld
#print axioms Composed.Prog.frame_runL
#print axioms Composed.Source.world_of_seval
#print axioms Composed.Source.seval_of_world
#print axioms Composed.Source.adequacy
#print axioms Composed.Source.adequacy_ok
#print axioms Composed.Source.adequacy_err
#print axioms Composed.Source.frame
#print axioms Composed.Source.frame_nil
#print axioms Composed.Source.representation_independence
#print axioms Composed.Source.obs_irrelevant
#print axioms Composed.Source.source_sound
#print axioms Composed.Examples.NetSource.drainS_wt
#print axioms Composed.Examples.NetSource.drainS_driver
#print axioms Composed.Examples.NetSource.peek_ill_typed
#print axioms Composed.Examples.NetSource.peek_breaks
#print axioms Composed.Examples.NetSource.restore_ill_typed
#print axioms Composed.Examples.NetSource.restore_run
#print axioms Composed.Examples.NetSource.send_replay
#print axioms Composed.Examples.NetSource.restore_no_world_run
#print axioms Composed.Examples.NetSource.restore_not_adequate
#print axioms Composed.Examples.NetSource.restore_not_framed
#print axioms Composed.Examples.NetSource.forge_ill_typed
#print axioms Composed.Examples.NetSource.forge_run
#print axioms Composed.Examples.NetSource.forge_breaks
#print axioms Composed.Prog.PrefixL.resume
#print axioms Composed.Prog.loopPrefix_of_prefixL
#print axioms Composed.Prog.oneOp_extends
#print axioms Composed.Prog.opsLive_of_total
#print axioms Composed.Prog.total_at
#print axioms Composed.Prog.driver_commit
#print axioms Composed.Prog.driver_commit_line
#print axioms Composed.Prog.driver_commit_verdict
#print axioms Composed.Prog.ab_prefix
#print axioms Composed.Prog.ab_stranded
#print axioms Composed.Prog.ab_conclusion
#print axioms Composed.Prog.ab_not_opsLive
#print axioms Composed.Examples.NetEffect.totalFifo_total
#print axioms Composed.Examples.NetEffect.totalFifo_hsim
#print axioms Composed.Examples.NetEffect.wacts_driver_commit
#print axioms Composed.Examples.NetEffect.sendGuard_driver
#print axioms Composed.Act.halts_zoom
#print axioms Composed.Source.SVia.seval
#print axioms Composed.Source.SVia.sprefix
#print axioms Composed.Source.world_of_sprefix
#print axioms Composed.Source.sprefix_of_world
#print axioms Composed.Source.sprefix_iff
#print axioms Composed.Source.halts_of_shalts
#print axioms Composed.Source.shalts_of_noLoop
#print axioms Composed.Source.committed_trans
#print axioms Composed.Source.oneOp_trans
#print axioms Composed.Source.source_completes
#print axioms Composed.Source.source_commit
#print axioms Composed.Source.source_commit_oneOp
#print axioms Composed.Source.discipline
#print axioms Composed.Examples.NetSource.passS_wt
#print axioms Composed.Examples.NetSource.passS_committed
#print axioms Composed.Examples.NetSource.deliverS_wt
#print axioms Composed.Examples.NetSource.deliverS_committed
#print axioms Composed.Examples.NetSource.deliverS_deliver
#print axioms Composed.Examples.NetSource.deliverS_extends
#print axioms Composed.Examples.NetSource.deliverS_discipline
#print axioms Composed.Examples.NetSource.deliverGuardS_wt
#print axioms Composed.Examples.NetSource.deliverGuardS_not_committed
#print axioms Composed.Examples.NetSource.deliverGuard_not_committed
#print axioms Composed.Examples.NetSource.deliverGuardS_stranded
#print axioms Composed.Examples.NetSource.deliverTotalS_wt
#print axioms Composed.Examples.NetSource.deliverTotalS_committed
#print axioms Composed.Examples.NetSource.deliverTotalS_covers
#print axioms Composed.Examples.NetSource.journal_hsim
#print axioms Composed.Examples.NetSource.deliverLogS_wt
#print axioms Composed.Examples.NetSource.deliverLogS_driver
#print axioms Composed.Prog.total_sum
#print axioms Composed.Examples.NetSource.deliverLogS_discipline
#print axioms Composed.Act.diverges_of_cycle
#print axioms Composed.Act.run_loop_iff_reach
#print axioms Composed.Act.diverges_loop_iff_lasso
#print axioms Composed.Act.evalGraph_exact
#print axioms Composed.Act.evalF_exact
#print axioms Composed.Act.run_iff_evalF
#print axioms Composed.Act.halts_iff_evalF
#print axioms Composed.Act.diverges_iff_evalF
#print axioms Composed.Act.evalFin_eq_none
#print axioms Composed.Act.evalFin_eq_some
#print axioms Composed.Act.isSome_evalFin
#print axioms Composed.Act.wp_iff_evalFin
#print axioms Composed.Act.Exact.congr
#print axioms Composed.Act.Exact.decHalts
#print axioms Composed.Act.Exact.decDiverges
#print axioms Composed.Act.Exact.decWlp
#print axioms Composed.Act.Exact.decWpD
#print axioms Composed.Act.Exact.decWpA
#print axioms Composed.Act.Exact.decToTransition
#print axioms Composed.Act.Bound.closed
#print axioms Composed.Velvet.Listing.FinLoops.exact
#print axioms Composed.Velvet.Listing.FinLoops.decWp
#print axioms Composed.Velvet.halts_ofVelvet_iff_evalF
#print axioms Composed.Velvet.run_ofVelvet_iff_evalF
#print axioms Composed.Velvet.diverges_ofVelvet_iff_evalFin
#print axioms Composed.Velvet.wp_ofVelvet_iff_evalFin
#print axioms Composed.Velvet.halts_tossesF
#print axioms Composed.Velvet.diverges_coinF
#print axioms Composed.Velvet.halts_nested
#print axioms Composed.Velvet.wp_nested
#print axioms Composed.Velvet.wp_false_incomplete_fin
#print axioms Composed.Velvet.halts_walk16
#print axioms Composed.Velvet.halts_walk49
#print axioms Composed.Velvet.diverges_round17
#print axioms Composed.Velvet.diverges_round199
#print axioms Composed.Velvet.halts_tosses_decided
#print axioms Composed.Velvet.wp_tosses_decided
