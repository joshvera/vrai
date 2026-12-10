import Lean
import Pipeline
import Pipeline.Proofs.Big
open Lean Core

/-! Fails unless every theorem uses only Lean's three axioms, plus, for the compiled verdicts
listed in `native`, the one axiom `native_decide` adds for that theorem (and, for a theorem in
`derived`, the axiom of the compiled verdict it follows from). -/

def std : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]

def kernel : List Lean.Name := [``Pipeline.checkTree_sound, ``Pipeline.rep_sound,
  ``Pipeline.verifyK_sound, ``Pipeline.verifyN_sound, ``Pipeline.replay_refutes,
  ``Pipeline.refuteB_sound, ``Pipeline.Proofs.tokenRing33, ``Pipeline.Proofs.tokenRing44,
  ``Pipeline.Proofs.paxosOne, ``Pipeline.Proofs.lostUpdateOne, ``Pipeline.Proofs.lostUpdateTwo,
  -- M3: the lowering to spock_ir and its adequacy, and the verdicts through the IR
  ``Pipeline.IR.cmp_enc, ``Pipeline.IR.enc_inj, ``Pipeline.IR.EnvRel.put_fresh,
  ``Pipeline.IR.sim_e, ``Pipeline.IR.sim_a, ``Pipeline.IR.lowerModel_lowers,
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
  ``Pipeline.Surface.elabStabN, ``Pipeline.Proofs.Elab.paxosOneAcceptor,
  ``Pipeline.Proofs.Elab.lostUpdateOneProc, ``Pipeline.Proofs.Elab.lostUpdateTwoProcs,
  -- M6a: refinement under weak and strong fairness
  ``Pipeline.fair_exit, ``Pipeline.refines_rep, ``Pipeline.checkRefine_sound,
  ``Pipeline.verifyRefineK_sound, ``Pipeline.verifyRefineN_sound, ``Pipeline.fairBehavior_exists,
  ``Pipeline.Proofs.flip_refines, ``Pipeline.Proofs.flip_refines_strong,
  ``Pipeline.Surface.checkElabRefine_sound, ``Pipeline.Surface.elabRefinesK,
  ``Pipeline.Surface.elabRefinesN, ``Pipeline.Proofs.ElabRefine.incrementLockedAbstract,
  ``Pipeline.Proofs.ElabRefine.incrementLockedRacy, ``Pipeline.Proofs.ElabRefine.petersonLock,
  ``Pipeline.Proofs.ElabRefine.paxosOneAcceptorVoting,
  -- M6a: machine closure by the sub-action rule, and what it excludes
  ``Pipeline.fair_from, ``Pipeline.fair_extends, ``Pipeline.machineClosed_of_subAction,
  ``Pipeline.fairBehavior_through, ``Pipeline.ClosedRefines.nonvacuous, ``Pipeline.subB_sound,
  ``Pipeline.phantomB_sound, ``Pipeline.refines_of_no_fairBehavior,
  ``Pipeline.Proofs.ElabRefine.phantomToggles, ``Pipeline.Proofs.ElabRefine.phantomStuck_vacuous,
  ``Pipeline.Proofs.ElabRefine.phantomStuck_rejected, ``Pipeline.Proofs.ElabRefine.gateFair,
  -- M6a: sequences, a used file's methods, an effect's handler
  ``Pipeline.Proofs.ElabRefine.incrementSeqAbstract, ``Pipeline.Proofs.ElabRefine.incrementSeqRacy,
  ``Pipeline.Proofs.ElabRefine.lockHsLock, ``Pipeline.Proofs.ElabRefine.lockHsPeterson,
  ``Pipeline.Proofs.ElabRefine.effectsTokenRingLive,
  -- M9: the mode (integers, recursion depth), recursion through the IR, checked integers
  ``TypedTLA.evalM_default, ``TypedTLA.evalActionM_default, ``Pipeline.Model.ev_default,
  ``Pipeline.Model.evA_default, ``Pipeline.safe_default, ``Pipeline.IR.sim_letRec,
  ``Pipeline.IR.same_chk, ``Pipeline.IR.sim_int, ``Pipeline.Proofs.gaussIR,
  ``Pipeline.Proofs.gaussShallow_unsafe, ``Pipeline.Proofs.gaussFour,
  ``Pipeline.Proofs.wideMath, ``Pipeline.Proofs.wideChecked_unsafe,
  ``Pipeline.Proofs.overflowDoubling, ``Pipeline.Proofs.overflowBounded,
  -- M9: the exact machine-closure test
  ``Pipeline.holds_of_fairT, ``Pipeline.closedB_sound, ``Pipeline.fairT_of_holds,
  ``Pipeline.closedB_complete, ``Pipeline.closedB_iff,
  ``Pipeline.Proofs.ElabRefine.phantomAvoids,
  -- M10: constraints, step properties and a terminal predicate (`SafeC`); a model without
  -- states (`Assumed`); and verdicts about models with the constructs `elab` gained
  ``Pipeline.safeC_iff_safe, ``Pipeline.checkTreeC_sound, ``Pipeline.checkTreeC_reach,
  ``Pipeline.verifyCK_sound, ``Pipeline.verifyCN_sound, ``Pipeline.localCB_complete,
  ``Pipeline.replayC_refutes, ``Pipeline.refuteCB_sound, ``Pipeline.verifyAssumed_sound,
  ``Pipeline.Surface.ElabSafe.safeC, ``Pipeline.Surface.plainly_sound,
  ``Pipeline.Surface.elabSafeCK, ``Pipeline.Surface.elabSafeCN,
  ``Pipeline.Surface.elabUnsafeCK, ``Pipeline.Surface.elabAssumed,
  ``Pipeline.Proofs.ElabConstrained.hourClockHc2, ``Pipeline.Proofs.ElabConstrained.hourClockHc,
  ``Pipeline.Proofs.ElabConstrained.resetCauseOneReader,
  ``Pipeline.Proofs.ElabConstrained.snapshotOrderTwoViews,
  ``Pipeline.Proofs.ElabConstrained.seatReservationsFirstBookingWins,
  ``Pipeline.Proofs.ElabConstrained.seatReservationsBookingOverwritten,
  ``Pipeline.Proofs.ElabWider.missionariesThreeEach,
  ``Pipeline.Proofs.ElabWider.consensusInductive,
  ``Pipeline.Proofs.ElabWider.diningPhilosophersFive,
  ``Pipeline.Proofs.ElabWider.simpleMathSevenValues]

def native : List Lean.Name := [``Pipeline.Proofs.tokenRing55, ``Pipeline.Proofs.tokenRing66,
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
  -- M10
  ``Pipeline.Proofs.ElabConstrained.fifoThreeMessages,
  ``Pipeline.Proofs.ElabConstrained.fifoThreeMessages_excludes,
  ``Pipeline.Proofs.ElabConstrained.tcpTwoPeers,
  ``Pipeline.Proofs.ElabConstrained.tcpTwoPeers_excludes,
  ``Pipeline.Proofs.ElabWider.majorityThreeValues]

/-- Theorems that follow from a compiled verdict: they carry that verdict's axiom. -/
def derived : List (Lean.Name × Lean.Name) := [
  (``Pipeline.Proofs.tokenRing44IR, ``Pipeline.Proofs.tokenRing44_ir),
  (``Pipeline.Proofs.tokenRing55IR, ``Pipeline.Proofs.tokenRing55_ir),
  (``Pipeline.Proofs.paxosThreeIR, ``Pipeline.Proofs.paxosThree_ir),
  (``Pipeline.Proofs.paxosThreeSym, ``Pipeline.Proofs.paxosThreeSym_ir),
  (``Pipeline.Proofs.paxosThreeBallotsSym, ``Pipeline.Proofs.paxosThreeBallotsSym_ir)]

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
