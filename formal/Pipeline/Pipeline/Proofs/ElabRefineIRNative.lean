import Pipeline.Proofs.ElabRefineNative

/-!
# Compiled refinements of `.spock` files, through the IR

The refinements of `Proofs/ElabRefineNative`, by the IR route, each with the Typed TLA route in
the same compiled run: `ElabRefinesAgree` says that `verifyRefineIR` and `verifyRefineN` answer
the same on what `elabRefine` gives and that `ClosedRefines` holds, which is proved from the IR
route's answer. Each theorem trusts the Lean compiler and carries the one axiom `native_decide`
adds for it.

All 19 corpus models of `ci/refines_expected.txt` go through the lowering. Five of them, of four files, did not
while `elab` unrolled a recursive function or a fold over a sequence 64 levels deep (plan M8):
one of their terms had more than `lowerCap` (2^20) nodes as a tree. With `letRec` (plan M9) a
recursive function is one IR function, and they are lowered with the default frame of 32
locals ("The models that needed `letRec`"). `vote_proof` needed frames of 1,024 locals for
the same reason and goes through with 32 (`voteProofConsensusIR32`).
-/

namespace Pipeline.Proofs.ElabRefine

open Pipeline.Surface
open Pipeline.IR (verifyRefineIR)

/-- **`ewd840.spock`, `ring_of_3`, refines `sync_termination_detection::main`, through the IR**
(302 states; one weakly fair action a side). -/
theorem ewd840SyncIR : ElabRefinesAgree (.elab Gen.ewd840 [("sync_termination_detection", Gen.syncTerminationDetection)]) "ring_of_3" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`par_reach.spock`, `mc`, refines `reachable::main`, through the IR** (393 states; 2
weakly fair actions give the spec's 1). -/
theorem parReachReachableIR :
    ElabRefinesAgree (.elab Gen.parReach [("reachable", Gen.reachable)]) "mc" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`pcr_product.spock`, `five`, refines `pcr_stages::main`, through the IR** (305 states; 4
weakly fair actions a side). -/
theorem pcrProductStagesIR : ElabRefinesAgree (.elab Gen.pcrProduct pcrDeps) "five" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`pcr_stages.spock`, `five`, refines `pcr_clean::main`, through the IR** (83 states). -/
theorem pcrStagesCleanIR : ElabRefinesAgree (.elab Gen.pcrStages pcrDeps) "five" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`paxos.spock`, `three_acceptors`, refines `voting::main`, through the IR** (3,921
states). -/
theorem paxosThreeAcceptorsVotingIR :
    ElabRefinesAgree (.elab Gen.paxos [("voting", Gen.voting)]) "three_acceptors" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`voting.spock`, `three_ballots`, refines `consensus::main`, through the IR** (6,752
states). -/
theorem votingThreeBallotsConsensusIR :
    ElabRefinesAgree (.elab Gen.voting [("consensus", Gen.consensus)]) "three_ballots" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`vote_proof.spock`, `three_acceptors`, refines `consensus::main`, through the IR** (6,962
states), with frames of 1,024 locals, which the unrolled `safe_at` needed; with `letRec` the
default suffices (`voteProofConsensusIR32`). -/
theorem voteProofConsensusIR :
    ElabRefinesAgree (.elab Gen.voteProof [("consensus", Gen.consensus)]) "three_acceptors" 0 1024 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`voucher_transaction.spock`, `issue`, refines `voucher_life_cycle::main`, through the IR**
(4,199 states). -/
theorem voucherIssueLifeCycleIR : ElabRefinesAgree (.elab Gen.voucherTransaction [("voucher_life_cycle", Gen.voucherLifeCycle)]) "issue" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`barriers.spock`, `six`, refines `barrier::main`, through the IR** (29,279 states). -/
theorem barriersSixBarrierIR :
    ElabRefinesAgree (.elab Gen.barriers [("barrier", Gen.barrier)]) "six" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-! ## The models that declare a symmetry, without it -/

/-- **`voting.spock`, `three_acceptors`, refines `consensus::main`, through the IR** (599
states). -/
theorem votingThreeAcceptorsConsensusIR :
    ElabRefinesAgree (.elab Gen.voting [("consensus", Gen.consensus)]) "three_acceptors" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`german_control.spock`, `two_nodes`, refines `german_cmp_with_mutex::main`, through the
IR** (1,461 states). -/
theorem germanControlCmpIR : ElabRefinesAgree (.elab Gen.germanControl germanDeps) "two_nodes" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`german_data.spock`, `two_nodes`, refines `german_control::main`, through the IR** (3,390
states). -/
theorem germanDataControlIR : ElabRefinesAgree (.elab Gen.germanData germanDeps) "two_nodes" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-! ## The models that needed `letRec`

Unrolled, these had a term of more than `lowerCap` nodes and `verifyRefineIR` refused them
(the theorems `…_tooLarge` and `voteProof_frame` of plan M8 said so; they are false of what
`elab` gives since M9 and are replaced by these). -/

/-- **`tlcmc.spock`, `graph_7`, refines `mc_reachability::main`, through the IR** (2,590
states). -/
theorem tlcmcReachabilityIR : ElabRefinesAgree (.elab Gen.tlcmc [("mc_reachability", Gen.mcReachability)]) "graph_7" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`scheduling_allocator.spock`, `refinement`, refines `simple_allocator::main`, through the
IR** (1,690 states). -/
theorem schedulingAllocatorSimpleIR :
    ElabRefinesAgree (.elab Gen.schedulingAllocator allocatorDeps) "refinement" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`allocator_implementation.spock`, `three_clients`, refines `scheduling_allocator::main`,
through the IR** (17,701 states). -/
theorem allocatorImplementationSchedulingIR :
    ElabRefinesAgree (.elab Gen.allocatorImplementation allocatorDeps) "three_clients" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`write_through_cache.spock`, `two_procs`, refines `internal_memory::main`, through the
IR** (5,196 states): the mapping folds the queue with the recursive `vmem`. -/
theorem writeThroughCacheInternalIR :
    ElabRefinesAgree (.elab Gen.writeThroughCache memoryDeps) "two_procs" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`write_through_cache.spock`, `live`, refines `internal_memory::live`, through the IR**:
the corpus' refinement under strong fairness. -/
theorem writeThroughCacheLiveIR :
    ElabRefinesAgree (.elab Gen.writeThroughCache memoryDeps) "live" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`write_through_cache.spock`, `live`, refines `internal_memory::live_each`, through the
IR.** -/
theorem writeThroughCacheLiveEachIR :
    ElabRefinesAgree (.elab Gen.writeThroughCache memoryDeps) "live" 1 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`vote_proof.spock`, `three_acceptors`, through the IR with the default frame** of 32
locals. -/
theorem voteProofConsensusIR32 :
    ElabRefinesAgree (.elab Gen.voteProof [("consensus", Gen.consensus)]) "three_acceptors" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-! ## Negative tests, through the IR -/

/-- **A dropped fairness is rejected through the IR, and only by the liveness half**: `ewd840`
without `weakly_fair(State::system)`. -/
theorem ewd840Unfair_rejectedIR : checkElabRefine (.elab Gen.ewd840 [("sync_termination_detection", Gen.syncTerminationDetection)]) "ring_of_3" 0
    (fun M A f => !verifyRefineIR { M with fairness := [] } A f &&
      verifyRefineIR { M with fairness := [] } { A with fairness := [] } f) = true := by
  native_decide

/-- **A dropped fairness, one of four, is rejected through the IR**: `pcr_product` without its
last (`extend`). -/
theorem pcrProductDropped_rejectedIR : checkElabRefine (.elab Gen.pcrProduct pcrDeps) "five" 0
    (fun M A f => !verifyRefineIR { M with fairness := M.fairness.dropLast } A f) = true := by
  native_decide

/-- **A wrong mapping is rejected through the IR**: the identity for `as_voting`. -/
theorem paxosIdentity_rejectedIR : checkElabRefine (.elab Gen.paxos [("voting", Gen.voting)])
    "three_acceptors" 0 (fun M A _ => !verifyRefineIR M A (.var "self")) = true := by native_decide

/-- **A liveness property of the spec that the model violates is rejected through the IR**:
`voting::main` with `next` weakly fair, where `paxos` declares no fairness. -/
theorem paxosSpecStronger_rejectedIR : checkElabRefine (.elab Gen.paxos [("voting", Gen.voting)])
    "three_acceptors" 0
    (fun M A f => !verifyRefineIR M { A with fairness := [⟨false, A.next⟩] } f) = true := by
  native_decide

/-- **A fairness action outside `next` is rejected through the IR**: `ewd840` with `next`
replaced by one that only stutters. -/
theorem ewd840Phantom_rejectedIR : checkElabRefine (.elab Gen.ewd840 [("sync_termination_detection", Gen.syncTerminationDetection)]) "ring_of_3" 0
    (fun M A f =>
      let M' := { M with next := .ret (.var "self"), deadlock := false }
      !verifyRefineIR M' { A with fairness := [] } f &&
      verifyRefineIR { M' with fairness := [] } { A with fairness := [] } f) = true := by
  native_decide

end Pipeline.Proofs.ElabRefine

#print axioms Pipeline.Proofs.ElabRefine.ewd840SyncIR
#print axioms Pipeline.Proofs.ElabRefine.barriersSixBarrierIR
#print axioms Pipeline.Proofs.ElabRefine.writeThroughCacheLiveIR
