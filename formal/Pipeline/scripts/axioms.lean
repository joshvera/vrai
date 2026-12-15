import Lean
import Pipeline
import Pipeline.Proofs.Big
import Pipeline.Surface.Tr.Refine
import Pipeline.Surface.Tr.FxAlpha
import Pipeline.Surface.Tr.FxRefine
open Lean Core

/-! Fails unless every theorem uses only Lean's three axioms, plus, for the compiled verdicts
listed in `native`, the one axiom `native_decide` adds for that theorem (and, for a theorem in
`derived`, the axiom of the compiled verdict it follows from). -/

def std : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]

def kernel : List Lean.Name := [``Pipeline.checkTree_sound, ``Pipeline.rep_sound,
  ``Pipeline.verifyK_sound, ``Pipeline.verifyN_sound, ``Pipeline.replay_refutes,
  ``Pipeline.refuteB_sound, ``Pipeline.Proofs.tokenRing33, ``Pipeline.Proofs.tokenRing44,
  ``Pipeline.Proofs.paxosOne, ``Pipeline.Proofs.lostUpdateOne, ``Pipeline.Proofs.lostUpdateTwo,
  -- F0019: well-typed models (`elab`'s output is checked in CI)
  ``TypedTLA.type_soundnessM, ``TypedTLA.action_type_soundnessM, ``TypedTLA.infer_sound,
  ``TypedTLA.checkAction_sound, ``Pipeline.Model.Typed.reachable,
  ``Pipeline.Model.Typed.reachableC, ``Pipeline.Model.Typed.inv_bool,
  ``Pipeline.Model.typeCheck_sound, ``Pipeline.Model.typeOf_sound,
  ``Pipeline.Surface.Tr.trModel_typed, ``Pipeline.Surface.Tr.accept_iff,
  ``Pipeline.Surface.Tr.accept_typed, ``Pipeline.Surface.Tr.check_of_accept,
  ``Pipeline.Surface.Tr.tr_meaning_of_accept, ``Pipeline.Surface.Tr.alphaEq_typed,
  ``Pipeline.Surface.Tr.alphaEqA_typed, ``Pipeline.Surface.Tr.typed_of_tr_alpha,
  ``Pipeline.Surface.Tr.refine_typed_of_tr, ``Pipeline.Surface.Tr.trFx_typed,
  ``Pipeline.Surface.Tr.alphaEqF_typed, ``Pipeline.Surface.Tr.fxTyped_of_tr_alpha, ``Pipeline.Surface.Tr.refineFx_typed_of_tr,
  ``Pipeline.Surface.Tr.trRefineFx,
  -- F0019 / #273: independent declarations, both value sources and controls
  ``Pipeline.Surface.Tr.ConstantOrder.independent,
  ``Pipeline.Surface.Tr.ConstantOrder.runNext,
  ``Pipeline.Surface.Tr.ConstantOrder.literalNames,
  ``Pipeline.Surface.Tr.ConstantOrder.importedPair,
  ``Pipeline.Surface.Tr.ConstantOrder.rejectReversal,
  ``Pipeline.Surface.Tr.ConstantOrder.modelBound,
  ``Pipeline.Surface.Tr.ConstantOrder.rejectLostOrigin,
  -- F0019 / #273: experimental dependency order and completed visits
  ``Pipeline.Surface.Tr.ConstantOrder.skipDone,
  ``Pipeline.Surface.Tr.ConstantOrder.edgeScan,
  ``Pipeline.Surface.Tr.ConstantOrder.referenceNames,
  ``Pipeline.Surface.Tr.ConstantOrder.splitReference,
  ``Pipeline.Surface.Tr.ConstantOrder.qualifySingle,
  ``Pipeline.Surface.Tr.ConstantOrder.dependencyFirst,
  ``Pipeline.Surface.Tr.ConstantOrder.rejectWrongOrder,
  ``Pipeline.Surface.Tr.ConstantOrder.orderControls,
  -- #273: ranked dependency forests and per-root work bounds
  ``Pipeline.Surface.Tr.ConstantOrder.memberWork,
  ``Pipeline.Surface.Tr.ConstantOrder.appendOrdered,
  ``Pipeline.Surface.Tr.ConstantOrder.activateValid,
  ``Pipeline.Surface.Tr.ConstantOrder.finishValid,
  ``Pipeline.Surface.Tr.ConstantOrder.advanceCons,
  ``Pipeline.Surface.Tr.ConstantOrder.forest,
  ``Pipeline.Surface.Tr.ConstantOrder.scheduleAll,
  ``Pipeline.Surface.Tr.ConstantOrder.scheduleDeclarations,
  ``Pipeline.Surface.Tr.ConstantOrder.sharedLeaf,
  ``Pipeline.Surface.Tr.ConstantOrder.noMutualBudget,
  ``Pipeline.Surface.Tr.ConstantOrder.noShortClock,
  -- M3: the lowering to spock_ir and its adequacy, and the verdicts through the IR
  ``Pipeline.IR.cmp_enc, ``Pipeline.IR.enc_inj, ``Pipeline.IR.EnvRel.put_fresh,
  ``Pipeline.IR.sim_e, ``Pipeline.IR.sim_a, ``Pipeline.IR.lowerModel_lowers,
  -- F0019: set cardinality, union of all, powerset and maps as operations of the core
  ``TypedTLA.mem_flattenSets, ``TypedTLA.mem_powersetVals, ``TypedTLA.mem_mapsVals,
  ``Pipeline.IR.sim_setCard, ``Pipeline.IR.sim_bigUnion, ``Pipeline.IR.sim_powerset,
  ``Pipeline.IR.sim_setMaps,
  ``Pipeline.IR.checkIR_sound, ``Pipeline.IR.verifyIR_sound,
  ``Pipeline.Proofs.tokenRing33IR, ``Pipeline.Proofs.paxosOneIR,
  ``Pipeline.Proofs.lostUpdateOneIR, ``Pipeline.Proofs.lostUpdateTwo_ir,
  ``Pipeline.Proofs.memOnMap_unsafe, ``Pipeline.Proofs.memOnMap_rejected,
  ``Pipeline.Proofs.lenOfSet_unsafe, ``Pipeline.Proofs.lenOfSet_rejected,
  ``Pipeline.Proofs.mem_nonstrict_unsound, ``Pipeline.Proofs.mapOfChoose_ir,
  ``Pipeline.Proofs.chooseEmpty_rejected,
  -- M4: symmetry, on orbit representatives through the IR
  ``Pipeline.IR.constVal_spec, ``Pipeline.IR.binds, ``Pipeline.IR.lowerSym_lowers,
  ``Pipeline.IR.tableOk_sound, ``Pipeline.IR.checkIRSym_sound, ``Pipeline.IR.verifyIRSym_sound,
  ``Pipeline.Proofs.paxosOneSym, ``Pipeline.Proofs.lostUpdateOneSym,
  ``Pipeline.Proofs.lostUpdateTwoSym_rejected, ``Pipeline.Proofs.lostUpdateTwoSym_unsafe,
  ``Pipeline.Proofs.lostBound3,
  ``Pipeline.Proofs.symCx_unsafe, ``Pipeline.Proofs.symCx_rejected,
  ``Pipeline.Proofs.symCx_exhaustive, ``Pipeline.Proofs.hintOutside_rejected,
  ``Pipeline.Proofs.junkHint_identity, ``Pipeline.Proofs.junkHint_harmless,
  ``Pipeline.Proofs.constNotFixed_rejected, ``Pipeline.Proofs.constFixed_accepted,
  ``Pipeline.Proofs.namedAtom_rejected,
  -- M2: liveness under weak fairness
  ``Pipeline.stab_rep, ``Pipeline.leadsTo_rep, ``Pipeline.stab_sound, ``Pipeline.leadsTo_sound,
  ``Pipeline.verifyStabK_sound, ``Pipeline.verifyLeadsK_sound, ``Pipeline.verifyStabN_sound,
  ``Pipeline.verifyLeadsN_sound, ``Pipeline.Proofs.tokenRingStab33,
  ``Pipeline.Proofs.tokenRingLeads33,
  -- M5: verdicts about `.spock` files' syntax trees, through `elabModel`
  ``Pipeline.Surface.checkElab_sound, ``Pipeline.Surface.checkElabStab_sound,
  ``Pipeline.Surface.elabSafeK, ``Pipeline.Surface.elabSafeN, ``Pipeline.Surface.elabUnsafeK,
  ``Pipeline.Surface.elabStabN,
  -- M6a: refinement under weak and strong fairness
  ``Pipeline.fair_exit, ``Pipeline.refines_rep, ``Pipeline.checkRefine_sound,
  ``Pipeline.verifyRefineK_sound, ``Pipeline.verifyRefineN_sound, ``Pipeline.fairBehavior_exists,
  ``Pipeline.Proofs.flip_refines, ``Pipeline.Proofs.flip_refines_strong,
  ``Pipeline.Surface.checkElabRefine_sound, ``Pipeline.Surface.elabRefinesK,
  ``Pipeline.Surface.elabRefinesN,
  -- M6a: machine closure by the sub-action rule, and what it excludes
  ``Pipeline.fair_from, ``Pipeline.fair_extends, ``Pipeline.machineClosed_of_subAction,
  ``Pipeline.fairBehavior_through, ``Pipeline.ClosedRefines.nonvacuous,
  ``Pipeline.phantomB_sound, ``Pipeline.refines_of_no_fairBehavior,
  -- M8: liveness and refinement on a view of the state space, and through the IR
  ``Pipeline.View.stab_sound, ``Pipeline.View.leads_sound, ``Pipeline.View.refine_sound,
  ``Pipeline.View.closedRefines, ``Pipeline.Model.view_sound, ``Pipeline.Model.view_fair,
  ``Pipeline.IR.view_sound, ``Pipeline.IR.view_fair, ``Pipeline.IR.lowerModel_fair,
  ``Pipeline.IR.lowerModel_fn, ``Pipeline.IR.lowerWithin_some, ``Pipeline.IR.onIR_sound,
  ``Pipeline.IR.verifyStabIR_sound, ``Pipeline.IR.verifyLeadsIR_sound,
  ``Pipeline.IR.verifyRefineIR_sound, ``Pipeline.Surface.elabRefinesIR,
  ``Pipeline.Surface.elabStabIR, ``Pipeline.Surface.elabRefinesAgree,
  ``Pipeline.Surface.ElabRefinesAgree.refines,
  ``Pipeline.Proofs.tokenRingStab33IR, ``Pipeline.Proofs.tokenRingLeads33IR,
  ``Pipeline.Proofs.tokenRingMutantStab_ir, ``Pipeline.Proofs.tokenRingFalseStab_ir,
  ``Pipeline.Proofs.tokenRingFalseLeads_ir, ``Pipeline.Proofs.flipRefinesIR,
  ``Pipeline.Proofs.flipRefinesStrongIR, ``Pipeline.Proofs.flipWeak_rejected_ir,
  ``Pipeline.Proofs.flipDropped_rejected_ir, ``Pipeline.Proofs.flipWrongMap_rejected_ir,
  -- M7: liveness, refinement and violations on orbit representatives
  ``Pipeline.IR.lowerVal_lowers, ``Pipeline.IR.orbitAll_sound, ``Pipeline.IR.checkStabSym_sound,
  ``Pipeline.IR.checkLeadsSym_sound, ``Pipeline.IR.verifyStabSym_sound,
  ``Pipeline.IR.verifyLeadsSym_sound, ``Pipeline.IR.checkRefineSym_sound,
  ``Pipeline.IR.lowerRef_lowers, ``Pipeline.IR.verifyRefineSym_sound,
  ``Pipeline.refutesB_sound, ``Pipeline.IR.refuteSymB_sound,
  ``Pipeline.Proofs.lostLive3_stab, ``Pipeline.Proofs.lostLive3_leads,
  ``Pipeline.Proofs.lostLive3_false_rejected, ``Pipeline.Proofs.pass_held,
  ``Pipeline.Proofs.passCycle_rejected, ``Pipeline.Proofs.namedRank_rejected,
  ``Pipeline.Proofs.lostFlag3, ``Pipeline.Proofs.lostFlagUnfair_rejected,
  ``Pipeline.Proofs.lostFlagWrongMap_rejected, ``Pipeline.Proofs.lostFlagNoStep_rejected,
  ``Pipeline.Proofs.passFlag_fair, ``Pipeline.Proofs.passFlagCycle_rejected,
  ``Pipeline.Proofs.lostUpdateTwoSym_violation, ``Pipeline.Proofs.lostUpdateThreeSym_unsafe,
  ``Pipeline.Proofs.symCx_inconclusive,
  ``Pipeline.Surface.elabRefinesSym, ``Pipeline.Surface.elabSafeSym,
  -- M9: the mode (integers, recursion depth), recursion through the IR, checked integers
  ``TypedTLA.evalM_default, ``TypedTLA.evalActionM_default, ``Pipeline.Model.ev_default,
  ``Pipeline.Model.evA_default, ``Pipeline.safe_default, ``Pipeline.IR.sim_letRec,
  ``Pipeline.IR.same_chk, ``Pipeline.IR.sim_int, ``Pipeline.Proofs.gaussIR,
  -- M9: the exact machine-closure test
  ``Pipeline.holds_of_fairT, ``Pipeline.closedB_sound, ``Pipeline.fairT_of_holds,
  ``Pipeline.closedB_complete, ``Pipeline.closedB_iff,
  -- M13: liveness violations, a fair lasso checked against the source semantics
  ``Pipeline.Lasso.infOften_iff, ``Pipeline.Lasso.evAlways_iff, ``Pipeline.Lasso.holds_iff,
  ``Pipeline.Lasso.fairBehavior_iff, ``Pipeline.Lasso.run_map, ``Pipeline.fairLassoB_iff,
  ``Pipeline.refuteStab_run, ``Pipeline.refuteStab_sound, ``Pipeline.refuteLeads_run,
  ``Pipeline.refuteLeads_sound, ``Pipeline.refuteRefine_run, ``Pipeline.refuteRefine_sound,
  ``Pipeline.refuteStabK_sound, ``Pipeline.refuteStabN_sound, ``Pipeline.refuteLeadsK_sound,
  ``Pipeline.refuteLeadsN_sound, ``Pipeline.refuteRefineK_sound, ``Pipeline.refuteRefineN_sound,
  ``Pipeline.Surface.elabStabK, ``Pipeline.Surface.elabNotStabK, ``Pipeline.Surface.elabNotStabN,
  ``Pipeline.Surface.elabNotRefinesK, ``Pipeline.Surface.elabNotRefinesN,
  ``Pipeline.Proofs.tokenRingMutant_notStab, ``Pipeline.Proofs.tokenRing33_notStabZero,
  ``Pipeline.Proofs.tokenRing33_notLeads, ``Pipeline.Proofs.flip_weakFire_notRefines,
  ``Pipeline.Proofs.flip_noToggle_notRefines, ``Pipeline.Proofs.flip_wrongMap_notRefines,
  ``Pipeline.Proofs.ElabLasso.notRefinesN,
  -- M10: constraints, step properties and a terminal predicate (`SafeC`); a model without
  -- states (`Assumed`); and verdicts about models with the constructs `elab` gained
  ``Pipeline.safeC_iff_safe, ``Pipeline.checkTreeC_sound, ``Pipeline.checkTreeC_reach,
  ``Pipeline.verifyCK_sound, ``Pipeline.verifyCN_sound, ``Pipeline.localCB_complete,
  ``Pipeline.replayC_refutes, ``Pipeline.refuteCB_sound, ``Pipeline.verifyAssumed_sound,
  -- F0017: refinement under constraints (`ConstrainedRefines`), its certificates, and the
  -- vacuous pass it rejects
  ``Pipeline.Model.inModel_plain, ``Pipeline.constrainedRefines_iff_closedRefines,
  ``Pipeline.ConstrainedRefines.nonvacuous, ``Pipeline.machineClosedC_of_subActionC,
  ``Pipeline.subActionC_of_steps, ``Pipeline.machineClosedC_of_steps,
  ``Pipeline.engineBehavior_fairC, ``Pipeline.RefinesC.engine,
  ``Pipeline.SafeCertC.reach, ``Pipeline.SafeCertC.along, ``Pipeline.SafeCertC.safeC,
  ``Pipeline.LiveCertC.refinesC, ``Pipeline.LiveCertC.machineClosedC,
  ``Pipeline.LiveCertC.constrainedRefines,
  -- F0017 M2a: `four` of ewd998.spock by an inductive invariant, and its negative test
  ``Pipeline.Proofs.Ewd998.next_eq,
  ``Pipeline.Proofs.Ewd998.step_inv, ``Pipeline.Proofs.Ewd998.init_eq,
  ``Pipeline.Proofs.Ewd998.cti_not_local,
  -- F0017 ML-L: `SimOut` and `LeadsToFC`, their certificates, and `four`'s refinement of
  -- AsyncTerminationDetection and its leads-to, under its constraint and its fairness
  ``Pipeline.ExitRep.single, ``Pipeline.SafeCertC.leadsToFC, ``Pipeline.RefCertC.simOut,
  -- F0017 M2b: the safety certificate of a shallow model, and the generated proofs of
  -- ewd998 at 3 to 6 nodes
  ``Pipeline.ShallowCert.safeC, ``Pipeline.Shallow.allOk_oneOf_shape,
  ``Pipeline.ShallowLeads.leadsToFC,
  ``Pipeline.ShallowRef.constrainedRefines, ``Pipeline.ShallowRef.simOut,
  ``Pipeline.Surface.OfElabLeads.of_parts,
  ``Pipeline.Proofs.Ewd998.fair_eq, ``Pipeline.Proofs.Ewd998.tdnext_eq,
  ``Pipeline.Proofs.Ewd998.tdinit_eq, ``Pipeline.Proofs.Ewd998.sim_flag,
  ``Pipeline.Proofs.Ewd998.live_step, ``Pipeline.Proofs.Ewd998.sys_enabled,
  ``Pipeline.Proofs.Ewd998.sys_sub, ``Pipeline.Proofs.Ewd998.fourRefines,
  ``Pipeline.Proofs.Ewd998.fourSimOut, ``Pipeline.Proofs.Ewd998.fourLeadsTo,
  ``Pipeline.Proofs.Ewd998.fourNonvacuous,
  ``Pipeline.Proofs.Gen.Ewd998Four.admissible, ``Pipeline.Proofs.Gen.Ewd998Four.nonvacuous,
  ``Pipeline.Proofs.pruned_engine_none, ``Pipeline.Proofs.pruned_engine_vacuous,
  ``Pipeline.Proofs.pruned_fairC, ``Pipeline.Proofs.pruned_rejected,
  ``Pipeline.Proofs.pruned_safeC, ``Pipeline.Proofs.pruned_machineClosedC,
  ``Pipeline.Surface.ElabSafe.safeC, ``Pipeline.Surface.plainly_sound, ``Pipeline.Surface.plainly2_sound,
  ``Pipeline.Surface.elabSafeCK, ``Pipeline.Surface.elabSafeCN,
  ``Pipeline.Surface.elabUnsafeCK, ``Pipeline.Surface.elabAssumed,
  -- M11: effects. The link to formal/Composed's handler semantics, the commit rule, the
  -- verdicts about models with effects and what they give for a conforming handler
  ``Pipeline.eval_congr, ``Pipeline.evalAction_congr, ``Pipeline.inline_sim,
  ``Pipeline.FxModel.behavior_iff, ``Pipeline.FxModel.subst_behavior_split,
  ``Pipeline.FxModel.behavior_subst, ``Pipeline.FxModel.conforms_self,
  ``Pipeline.FxModel.subst_behavior, ``Pipeline.FxModel.safe_subst,
  ``Pipeline.FxModel.errFree_subst, ``Pipeline.FxModel.refines_subst,
  ``Pipeline.FxModel.refines_subst_fair, ``Pipeline.strands_iff,
  ``Pipeline.FxModel.strandsAt_iff, ``Pipeline.FxModel.committed_of_check,
  ``Pipeline.fxOn_sound, ``Pipeline.verifyFxK_sound, ``Pipeline.verifyFxN_sound,
  ``Pipeline.verifyFxRefineK_sound, ``Pipeline.verifyFxRefineN_sound,
  ``Pipeline.FxSafe.transfers, ``Pipeline.FxSafe.nonvacuous, ``Pipeline.FxRefines.transfers,
  ``Pipeline.isTrace_behavior, ``Pipeline.strandedB_sound, ``Pipeline.notConformsB_sound,
  ``Pipeline.Proofs.HandlerConformance.alwaysFail_conforms,
  ``Pipeline.Proofs.HandlerConformance.matchesSource_sound,
  ``Pipeline.Proofs.HandlerConformance.lossy_safe,
  ``Pipeline.Proofs.HandlerConformance.bag_within_lossy,
  ``Pipeline.Proofs.HandlerConformance.bag_send,
  ``Pipeline.Proofs.HandlerConformance.bag_implements_lossy,
  ``Pipeline.Proofs.HandlerConformance.new_enabled,
  ``Pipeline.Proofs.HandlerConformance.alwaysFail_not_strong,
  ``Pipeline.Proofs.HandlerConformance.empty_recv,
  ``Pipeline.Proofs.HandlerConformance.alwaysFail_unexpected_error,
  ``Pipeline.Proofs.HandlerConformance.round_trip,
  ``Pipeline.Proofs.HandlerConformance.lost,
  ``Pipeline.Proofs.HandlerConformance.lossy_not_bag,
  ``Pipeline.Proofs.HandlerConformance.bag_moves,
  ``Pipeline.Proofs.HandlerConformance.atMostOne_under_bag,
  ``Pipeline.Proofs.HandlerConformance.bag_next_error_free,
  ``Pipeline.Surface.checkElabFx_sound, ``Pipeline.Surface.elabSafeFxK,
  ``Pipeline.Surface.elabSafeFxN, ``Pipeline.Surface.ElabSafeFx.transfers,
  ``Pipeline.Surface.checkElabRefineFx_sound, ``Pipeline.Surface.elabRefinesFxK,
  ``Pipeline.Surface.elabRefinesFxN, ``Pipeline.Surface.ElabRefinesFx.transfers,
  -- S4c: liveness across handlers. Fairness labels, stuttering, the served driver's match,
  -- what a liveness verdict transfers, and the behaviour that is not served
  ``Pipeline.fair_map, ``Pipeline.FxModel.step_fair_iff, ``Pipeline.FxModel.fair_iff,
  ``Pipeline.FxModel.fairOn_iff, ``Pipeline.Temp.sat_stutter, ``Pipeline.Temp.sat_guarded,
  ``Pipeline.Temp.sat_stutterRefines, ``Pipeline.fx_sat, ``Pipeline.fairSubOn_sound,
  ``Pipeline.FxModel.served_subst, ``Pipeline.verifyFxFairK_sound,
  ``Pipeline.FxRefines.transfers_fair, ``Pipeline.FxProps.model, ``Pipeline.FxProps.transfers,
  ``Pipeline.verifyFxPropsK_sound, ``Pipeline.verifyFxPropsN_sound,
  ``Pipeline.FxModel.idle_not_served, ``Pipeline.FxModel.idle_unmatched,
  ``Pipeline.starvesB_sound, ``Pipeline.Surface.elabRefinesFxFairK,
  ``Pipeline.Surface.ElabRefinesFxFair.transfers_fair,
  ``Pipeline.Surface.propsOn_sound, ``Pipeline.Surface.checkElabProps_sound,
  ``Pipeline.Surface.checkElabPropsFx_sound, ``Pipeline.Surface.ElabPropsFx.transfers,
  -- F0020: spock's IR lifted and checked against elabModel, end to end
  ``Pipeline.Lowering.liftP_sound, ``Pipeline.Lowering.liftS_sound,
  ``Pipeline.Lowering.lifted_safe, ``Pipeline.Lowering.aeqE_sound,
  ``Pipeline.Lowering.aeqA_sound, ``Pipeline.Lowering.safeC_iff,
  ``Pipeline.Lowering.checkLowering_sound]
def native : List Lean.Name := [
  -- F0019 S4e: verdicts through the typed translator over source graphs (`Surface/GenG`)
  ``Pipeline.Proofs.Ewd998.four_elab, ``Pipeline.Proofs.Ewd998.refine_elab, ``Pipeline.Proofs.Ewd998.leads_elab,
  ``Pipeline.Proofs.ElabRefineSym.paxosOneAcceptorSafe, ``Pipeline.Proofs.ElabRefineSym.paxosOneAcceptorVoting,
  ``Pipeline.Proofs.ElabRefineSym.paxosIdentity_rejected,
  ``Pipeline.Proofs.Elab.paxosOneAcceptor, ``Pipeline.Proofs.Elab.lostUpdateOneProc,
  ``Pipeline.Proofs.Elab.lostUpdateTwoProcs, ``Pipeline.Proofs.ElabRefine.incrementLockedAbstract,
  ``Pipeline.Proofs.ElabRefine.incrementLockedRacy, ``Pipeline.Proofs.ElabRefine.petersonLock,
  ``Pipeline.Proofs.ElabRefine.paxosOneAcceptorVoting, ``Pipeline.Proofs.ElabRefine.phantomToggles,
  ``Pipeline.Proofs.ElabRefine.phantomStuck_vacuous,
  ``Pipeline.Proofs.ElabRefine.phantomStuck_rejected, ``Pipeline.Proofs.ElabRefine.gateFair,
  ``Pipeline.Proofs.ElabRefine.incrementSeqAbstract, ``Pipeline.Proofs.ElabRefine.incrementSeqRacy,
  ``Pipeline.Proofs.ElabRefine.lockHsLock, ``Pipeline.Proofs.ElabRefine.lockHsPeterson,
  ``Pipeline.Proofs.ElabRefine.effectsTokenRingLive,
  ``Pipeline.Proofs.ElabRefine.incrementLockedAbstractIR,
  ``Pipeline.Proofs.ElabRefine.incrementLockedRacyIR, ``Pipeline.Proofs.ElabRefine.petersonLockIR,
  ``Pipeline.Proofs.ElabRefine.lockHsLockIR, ``Pipeline.Proofs.ElabRefine.lockHsPetersonIR,
  ``Pipeline.Proofs.ElabRefine.incrementSeqAbstractIR,
  ``Pipeline.Proofs.ElabRefine.incrementSeqRacyIR,
  ``Pipeline.Proofs.ElabRefine.effectsTokenRingLiveIR, ``Pipeline.Proofs.ElabRefine.gateFairIR,
  ``Pipeline.Proofs.ElabRefine.paxosOneAcceptorVotingIR,
  ``Pipeline.Proofs.ElabRefine.incrementLockedWrongMap_rejectedIR,
  ``Pipeline.Proofs.ElabRefine.gateStarved_rejectedIR,
  ``Pipeline.Proofs.ElabRefine.gateHeld_rejectedIR,
  ``Pipeline.Proofs.ElabRefine.effectsTokenRingUnfair_rejectedIR,
  ``Pipeline.Proofs.ElabRefine.phantom_ir, ``Pipeline.Proofs.gaussShallow_unsafe,
  ``Pipeline.Proofs.gaussFour, ``Pipeline.Proofs.wideMath, ``Pipeline.Proofs.wideChecked_unsafe,
  ``Pipeline.Proofs.overflowDoubling, ``Pipeline.Proofs.overflowBounded,
  ``Pipeline.Proofs.overflowBelowLeast, ``Pipeline.Proofs.overflowPartialSums,
  ``Pipeline.Proofs.overflowSetSizes, ``Pipeline.Proofs.ElabRefine.phantomAvoids,
  ``Pipeline.Proofs.ElabLasso.tokenRingBumped_notStab,
  ``Pipeline.Proofs.ElabLasso.tokenRingThree_stab,
  ``Pipeline.Proofs.ElabLasso.gateStarved_notRefines,
  ``Pipeline.Proofs.ElabLasso.gateHeld_notRefines, ``Pipeline.Proofs.ElabConstrained.hourClockHc2,
  ``Pipeline.Proofs.ElabConstrained.hourClockHc,
  ``Pipeline.Proofs.ElabConstrained.resetCauseOneReader,
  ``Pipeline.Proofs.ElabConstrained.snapshotOrderTwoViews,
  ``Pipeline.Proofs.ElabConstrained.seatReservationsFirstBookingWins,
  ``Pipeline.Proofs.ElabConstrained.seatReservationsBookingOverwritten,
  ``Pipeline.Proofs.ElabWider.missionariesThreeEach,
  ``Pipeline.Proofs.ElabWider.consensusInductive,
  ``Pipeline.Proofs.ElabWider.diningPhilosophersFive,
  ``Pipeline.Proofs.ElabWider.simpleMathSevenValues, ``Pipeline.Proofs.ElabFx.tokenRingBag,
  ``Pipeline.Proofs.ElabFx.tokenRingFifo, ``Pipeline.Proofs.ElabFx.tokenRingLossy,
  ``Pipeline.Proofs.ElabFx.tokenRingLive, ``Pipeline.Proofs.ElabFx.tokenRingLiveSafe,
  ``Pipeline.Proofs.ElabFx.mutantsBag, ``Pipeline.Proofs.ElabFx.dupUnsafe,
  ``Pipeline.Proofs.ElabFx.dupNotConforming, ``Pipeline.Proofs.ElabFx.strictBag,
  ``Pipeline.Proofs.ElabFx.strictLossyStrands, ``Pipeline.Proofs.ElabFx.tokenRingLiveFair,
  ``Pipeline.Proofs.ElabFx.tokenRingLive_needs_served,
  ``Pipeline.Proofs.ElabFx.tokenRingLive_arrives,
  ``Pipeline.Proofs.tokenRing55, ``Pipeline.Proofs.tokenRing66,
  ``Pipeline.Proofs.paxosThree, ``Pipeline.Proofs.paxosThreeBallots,
  ``Pipeline.Proofs.tokenRing44_ir, ``Pipeline.Proofs.tokenRing55_ir,
  ``Pipeline.Proofs.paxosThree_ir,
  ``Pipeline.Proofs.tokenRingStab55, ``Pipeline.Proofs.tokenRingStab66,
  ``Pipeline.Proofs.Elab.tokenRingSix, ``Pipeline.Proofs.Elab.tokenRingSixStab,
  ``Pipeline.Proofs.Elab.paxosThreeAcceptors, ``Pipeline.Proofs.Elab.paxosThreeBallots,
  ``Pipeline.Proofs.paxosThreeSym_ir, ``Pipeline.Proofs.paxosLopsided_rejected,
  ``Pipeline.Proofs.paxosThreeBallotsSym_ir,
  ``Pipeline.Proofs.ElabRefine.ewd840Sync, ``Pipeline.Proofs.ElabRefine.pcrProductStages,
  ``Pipeline.Proofs.ElabRefine.pcrStagesClean,
  ``Pipeline.Proofs.ElabRefine.paxosThreeAcceptorsVoting,
  ``Pipeline.Proofs.ElabRefine.votingThreeBallotsConsensus,
  ``Pipeline.Proofs.ElabRefine.voucherIssueLifeCycle,
  ``Pipeline.Proofs.ElabRefine.barriersSixBarrier,
  ``Pipeline.Proofs.ElabRefine.votingThreeAcceptorsConsensus,
  ``Pipeline.Proofs.ElabRefine.germanControlCmp, ``Pipeline.Proofs.ElabRefine.germanDataControl,
  ``Pipeline.Proofs.ElabRefine.ewd840Unfair_rejected, ``Pipeline.Proofs.ElabRefine.ewd840Unfair_safe,
  ``Pipeline.Proofs.ElabRefine.pcrProductDropped_rejected,
  ``Pipeline.Proofs.ElabRefine.pcrProductStrong,
  ``Pipeline.Proofs.ElabRefine.paxosIdentity_rejected,
  ``Pipeline.Proofs.ElabRefine.paxosSpecStronger_rejected,
  ``Pipeline.Proofs.ElabRefine.writeThroughCacheInternal,
  ``Pipeline.Proofs.ElabRefine.writeThroughCacheLive,
  ``Pipeline.Proofs.ElabRefine.writeThroughCacheLiveEach,
  ``Pipeline.Proofs.ElabRefine.schedulingAllocatorSimple,
  ``Pipeline.Proofs.ElabRefine.allocatorImplementationScheduling,
  ``Pipeline.Proofs.ElabRefine.tlcmcReachability, ``Pipeline.Proofs.ElabRefine.voteProofConsensus,
  ``Pipeline.Proofs.ElabRefine.parReachReachable,
  ``Pipeline.Proofs.ElabRefine.writeThroughCacheWeak_rejected,
  ``Pipeline.Proofs.ElabRefine.writeThroughCacheDropped_rejected,
  ``Pipeline.Proofs.ElabRefine.ewd840Phantom_rejected,
  -- S3b: temporal properties under the model's fairness
  ``Pipeline.Proofs.ElabProps.hourClockLive, ``Pipeline.Proofs.ElabProps.schedulingAllocatorThree,
  ``Pipeline.Proofs.ElabProps.tokenRingSixProps,
  -- M8: through the IR, each with the Typed TLA route's answer in the same run
  ``Pipeline.Proofs.tokenRingStab55_ir, ``Pipeline.Proofs.Elab.tokenRingSixStabIR,
  ``Pipeline.Proofs.ElabRefine.ewd840SyncIR, ``Pipeline.Proofs.ElabRefine.parReachReachableIR,
  ``Pipeline.Proofs.ElabRefine.pcrProductStagesIR, ``Pipeline.Proofs.ElabRefine.pcrStagesCleanIR,
  ``Pipeline.Proofs.ElabRefine.paxosThreeAcceptorsVotingIR,
  ``Pipeline.Proofs.ElabRefine.votingThreeBallotsConsensusIR,
  ``Pipeline.Proofs.ElabRefine.voteProofConsensusIR,
  ``Pipeline.Proofs.ElabRefine.voucherIssueLifeCycleIR,
  ``Pipeline.Proofs.ElabRefine.barriersSixBarrierIR,
  ``Pipeline.Proofs.ElabRefine.votingThreeAcceptorsConsensusIR,
  ``Pipeline.Proofs.ElabRefine.germanControlCmpIR, ``Pipeline.Proofs.ElabRefine.germanDataControlIR,
  ``Pipeline.Proofs.ElabRefine.tlcmcReachabilityIR,
  ``Pipeline.Proofs.ElabRefine.schedulingAllocatorSimpleIR,
  ``Pipeline.Proofs.ElabRefine.allocatorImplementationSchedulingIR,
  ``Pipeline.Proofs.ElabRefine.writeThroughCacheInternalIR,
  ``Pipeline.Proofs.ElabRefine.writeThroughCacheLiveIR,
  ``Pipeline.Proofs.ElabRefine.writeThroughCacheLiveEachIR,
  ``Pipeline.Proofs.ElabRefine.voteProofConsensusIR32,
  ``Pipeline.Proofs.ElabRefine.ewd840Unfair_rejectedIR,
  ``Pipeline.Proofs.ElabRefine.pcrProductDropped_rejectedIR,
  ``Pipeline.Proofs.ElabRefine.paxosIdentity_rejectedIR,
  ``Pipeline.Proofs.ElabRefine.paxosSpecStronger_rejectedIR,
  ``Pipeline.Proofs.ElabRefine.ewd840Phantom_rejectedIR,
  -- M7: on orbit representatives
  ``Pipeline.Proofs.ElabRefineSymNative.votingThreeAcceptorsConsensus,
  ``Pipeline.Proofs.ElabRefineSymNative.votingThreeAcceptorsSafe,
  ``Pipeline.Proofs.ElabRefineSymNative.germanControlCmp,
  ``Pipeline.Proofs.ElabRefineSymNative.germanDataControl,
  ``Pipeline.Proofs.ElabRefineSymNative.germanDataIdentity_rejected,
  ``Pipeline.Proofs.ElabRefineSymNative.votingSpecStronger_rejected,
  -- M13: liveness violations
  ``Pipeline.Proofs.tokenRingMutant55_notStab, ``Pipeline.Proofs.tokenRing55_notLeads,
  ``Pipeline.Proofs.ElabLasso.ewd840Unfair_notRefines,
  ``Pipeline.Proofs.ElabLasso.pcrProductDropped_notRefines,
  ``Pipeline.Proofs.ElabLasso.writeThroughCacheWeak_notRefines,
  ``Pipeline.Proofs.ElabLasso.writeThroughCacheDropped_notRefines,
  ``Pipeline.Proofs.ElabLasso.paxosSpecStronger_notRefines,
  -- M10
  ``Pipeline.Proofs.ElabConstrained.fifoThreeMessages,
  ``Pipeline.Proofs.ElabConstrained.fifoThreeMessages_excludes,
  ``Pipeline.Proofs.ElabConstrained.tcpTwoPeers,
  ``Pipeline.Proofs.ElabConstrained.tcpTwoPeers_excludes,
  ``Pipeline.Proofs.ElabWider.majorityThreeValues]

/-- Theorems that follow from a compiled verdict: they carry that verdict's axiom. -/
def derived : List (Lean.Name × Lean.Name) := [
  (``Pipeline.Proofs.Ewd998.ewd998Four, ``Pipeline.Proofs.Ewd998.four_elab),
  (``Pipeline.Proofs.Gen.Ewd998Small.safe, ``Pipeline.Proofs.Gen.Ewd998Small.model_elab),
  (``Pipeline.Proofs.Gen.Ewd998Four.safe, ``Pipeline.Proofs.Gen.Ewd998Four.model_elab),
  (``Pipeline.Proofs.Gen.Ewd998Five.safe, ``Pipeline.Proofs.Gen.Ewd998Five.model_elab),
  (``Pipeline.Proofs.Gen.Ewd998Six.safe, ``Pipeline.Proofs.Gen.Ewd998Six.model_elab),
  (``Pipeline.Proofs.Gen.Ewd998Four.leadsTo, ``Pipeline.Proofs.Gen.Ewd998Four.leads_elab),
  (``Pipeline.Proofs.Gen.Ewd998Five.leadsTo, ``Pipeline.Proofs.Gen.Ewd998Five.leads_elab),
  (``Pipeline.Proofs.Gen.Ewd998Six.leadsTo, ``Pipeline.Proofs.Gen.Ewd998Six.leads_elab),
  (``Pipeline.Proofs.Gen.Ewd998Four.refines, ``Pipeline.Proofs.Gen.Ewd998Four.refine_elab),
  (``Pipeline.Proofs.Gen.Ewd998Five.refines, ``Pipeline.Proofs.Gen.Ewd998Five.refine_elab),
  (``Pipeline.Proofs.Gen.Ewd998Six.refines, ``Pipeline.Proofs.Gen.Ewd998Six.refine_elab),
  (``Pipeline.Proofs.Gen.LockHsTwoProcs.safe, ``Pipeline.Proofs.Gen.LockHsTwoProcs.model_elab),
  (``Pipeline.Proofs.Gen.LockHsTwoProcs.Ref0.refines, ``Pipeline.Proofs.Gen.LockHsTwoProcs.Ref0.refine_elab),
  (``Pipeline.Proofs.Gen.LockHsTwoProcs.Ref1.refines, ``Pipeline.Proofs.Gen.LockHsTwoProcs.Ref1.refine_elab),
  (``Pipeline.Proofs.Ewd998.ewd998FourRefines, ``Pipeline.Proofs.Ewd998.refine_elab),
  (``Pipeline.Proofs.Ewd998.ewd998FourLeadsTo, ``Pipeline.Proofs.Ewd998.leads_elab),
  (``Pipeline.Proofs.ElabFx.tokenRingBag_transfers, ``Pipeline.Proofs.ElabFx.tokenRingBag),
  (``Pipeline.Proofs.ElabFx.dupNotFxSafe, ``Pipeline.Proofs.ElabFx.dupUnsafe),
  (``Pipeline.Proofs.ElabFx.tokenRingLive_transfers_fair, ``Pipeline.Proofs.ElabFx.tokenRingLiveFair),
  (``Pipeline.Proofs.ElabFx.tokenRingLive_arrives_transfers, ``Pipeline.Proofs.ElabFx.tokenRingLive_arrives),
  (``Pipeline.Proofs.tokenRing44IR, ``Pipeline.Proofs.tokenRing44_ir),
  (``Pipeline.Proofs.tokenRing55IR, ``Pipeline.Proofs.tokenRing55_ir),
  (``Pipeline.Proofs.paxosThreeIR, ``Pipeline.Proofs.paxosThree_ir),
  (``Pipeline.Proofs.paxosThreeSym, ``Pipeline.Proofs.paxosThreeSym_ir),
  (``Pipeline.Proofs.paxosThreeBallotsSym, ``Pipeline.Proofs.paxosThreeBallotsSym_ir),
  (``Pipeline.Proofs.tokenRingStab55IR, ``Pipeline.Proofs.tokenRingStab55_ir)]

#eval show CoreM Unit from do
  let nativeAx (n : Lean.Name) (a : Lean.Name) : Bool :=
    a.toString.startsWith s!"{n}._native.native_decide.ax_"
  for (n, from?) in (kernel.map (·, none)) ++ (native.map fun n => (n, some n)) ++
      (derived.map fun (n, v) => (n, some v)) do
    let axs ← collectAxioms n
    for a in axs do
      let ok := std.contains a || (match from? with
        | some v => nativeAx v a
        | none => false)
      unless ok do throwError "{n} depends on {a}"
    IO.println s!"{n}: {axs.toList}"

-- The non-vacuity checks (`Proofs/Nonvacuity*.lean`), read from the environment rather than
-- listed: each theorem in `Pipeline.Proofs.Nonvacuity` may use Lean's three axioms and its own
-- `native_decide` axiom, and there must be at least 50 of them.
#eval show CoreM Unit from do
  let env ← getEnv
  let ns := `Pipeline.Proofs.Nonvacuity
  let thms := env.constants.map₁.fold (init := #[]) fun acc n ci =>
    match ci with
    | .thmInfo _ => if ns.isPrefixOf n && !n.isInternal then acc.push n else acc
    | _ => acc
  if thms.size < 50 then throwError "only {thms.size} non-vacuity theorems"
  for n in thms.qsort Lean.Name.lt do
    for a in ← collectAxioms n do
      unless std.contains a || a.toString.startsWith s!"{n}._native.native_decide.ax_" do
        throwError "{n} depends on {a}"
  IO.println s!"{thms.size} non-vacuity theorems: Lean's axioms and their own native_decide"
