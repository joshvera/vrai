import Lean
import Pipeline
import Pipeline.Proofs.Big
import Pipeline.Proofs.Nightly
open Lean Core

/-! The nightly half of the axiom audit: the theorems of `Pipeline.Proofs.Big`,
`Pipeline.Proofs.Gen` and `Pipeline.Proofs.Nightly`, which the default `lake build` does not
import. Same rule as `axioms.lean` (Lean's three axioms, plus the one `native_decide` axiom of
each listed compiled verdict, and for a `derived` theorem that of the verdict it follows from).
`axioms.lean` audits everything else, so together they cover every name audited before the
split. -/

def std : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]

def kernel : List Lean.Name := [
  ``Pipeline.Proofs.tokenRingStab33IR,
  ``Pipeline.Proofs.tokenRingLeads33IR,
  ``Pipeline.Proofs.tokenRingMutantStab_ir,
  ``Pipeline.Proofs.tokenRingFalseStab_ir,
  ``Pipeline.Proofs.tokenRingFalseLeads_ir,
  ``Pipeline.Proofs.flipRefinesIR,
  ``Pipeline.Proofs.flipRefinesStrongIR,
  ``Pipeline.Proofs.flipWeak_rejected_ir,
  ``Pipeline.Proofs.flipDropped_rejected_ir,
  ``Pipeline.Proofs.flipWrongMap_rejected_ir,
  ``Pipeline.Proofs.Gen.Ewd998Four.admissible,
  ``Pipeline.Proofs.Gen.Ewd998Four.nonvacuous]

def native : List Lean.Name := [
  ``Pipeline.Proofs.paxosThreeBallots,
  ``Pipeline.Proofs.Elab.paxosThreeBallots,
  ``Pipeline.Proofs.paxosThreeBallotsSym_ir,
  ``Pipeline.Proofs.tokenRingStab55_ir,
  ``Pipeline.Proofs.Elab.tokenRingSixStabIR,
  ``Pipeline.Proofs.ElabRefine.ewd840SyncIR,
  ``Pipeline.Proofs.ElabRefine.parReachReachableIR,
  ``Pipeline.Proofs.ElabRefine.pcrProductStagesIR,
  ``Pipeline.Proofs.ElabRefine.pcrStagesCleanIR,
  ``Pipeline.Proofs.ElabRefine.paxosThreeAcceptorsVotingIR,
  ``Pipeline.Proofs.ElabRefine.votingThreeBallotsConsensusIR,
  ``Pipeline.Proofs.ElabRefine.voteProofConsensusIR,
  ``Pipeline.Proofs.ElabRefine.voucherIssueLifeCycleIR,
  ``Pipeline.Proofs.ElabRefine.barriersSixBarrierIR,
  ``Pipeline.Proofs.ElabRefine.votingThreeAcceptorsConsensusIR,
  ``Pipeline.Proofs.ElabRefine.germanControlCmpIR,
  ``Pipeline.Proofs.ElabRefine.germanDataControlIR,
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
  ``Pipeline.Proofs.ElabRefine.ewd840Phantom_rejectedIR]

/-- Theorems that follow from a compiled verdict: they carry that verdict's axiom. -/
def derived : List (Lean.Name × Lean.Name) := [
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
