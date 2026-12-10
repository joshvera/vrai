import Pipeline.Proofs.ElabRefineNative

/-!
# Compiled refinements of `.spock` files, through the IR

The refinements of `Proofs/ElabRefineNative`, by the IR route, each with the Typed TLA route in
the same compiled run: `ElabRefinesAgree` says that `verifyRefineIR` and `verifyRefineN` answer
the same on what `elabRefine` gives and that `ClosedRefines` holds, which is proved from the IR
route's answer. Each theorem trusts the Lean compiler and carries the one axiom `native_decide`
adds for it.

Five models of `ci/certs.txt`, of four files, do not go through the lowering (`…_tooLarge`):
one of their terms has more than `lowerCap` (2^20) nodes as a tree. `elab` unrolls a recursive function
or a fold over a sequence 64 levels deep with shared subterms, Typed TLA evaluates only the
branch taken, and the lowering has to write every branch. `vote_proof` goes through with
frames of 1,024 locals, not with the default 32.
-/

namespace Pipeline.Proofs.ElabRefine

open Pipeline.Surface
open Pipeline.IR (verifyRefineIR lowerModel fitsCap lowerCap)

/-- **`ewd840.spock`, `ring_of_3`, refines `sync_termination_detection::main`, through the IR**
(302 states; one weakly fair action a side). -/
theorem ewd840SyncIR : ElabRefinesAgree Gen.ewd840
    [("sync_termination_detection", Gen.syncTerminationDetection)] "ring_of_3" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`par_reach.spock`, `mc`, refines `reachable::main`, through the IR** (393 states; 2
weakly fair actions give the spec's 1). -/
theorem parReachReachableIR :
    ElabRefinesAgree Gen.parReach [("reachable", Gen.reachable)] "mc" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`pcr_product.spock`, `five`, refines `pcr_stages::main`, through the IR** (305 states; 4
weakly fair actions a side). -/
theorem pcrProductStagesIR : ElabRefinesAgree Gen.pcrProduct pcrDeps "five" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`pcr_stages.spock`, `five`, refines `pcr_clean::main`, through the IR** (83 states). -/
theorem pcrStagesCleanIR : ElabRefinesAgree Gen.pcrStages pcrDeps "five" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`paxos.spock`, `three_acceptors`, refines `voting::main`, through the IR** (3,921
states). -/
theorem paxosThreeAcceptorsVotingIR :
    ElabRefinesAgree Gen.paxos [("voting", Gen.voting)] "three_acceptors" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`voting.spock`, `three_ballots`, refines `consensus::main`, through the IR** (6,752
states). -/
theorem votingThreeBallotsConsensusIR :
    ElabRefinesAgree Gen.voting [("consensus", Gen.consensus)] "three_ballots" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`vote_proof.spock`, `three_acceptors`, refines `consensus::main`, through the IR** (6,962
states), with frames of 1,024 locals: the unrolled `safe_at` nests that many binders. -/
theorem voteProofConsensusIR :
    ElabRefinesAgree Gen.voteProof [("consensus", Gen.consensus)] "three_acceptors" 0 1024 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`voucher_transaction.spock`, `issue`, refines `voucher_life_cycle::main`, through the IR**
(4,199 states). -/
theorem voucherIssueLifeCycleIR : ElabRefinesAgree Gen.voucherTransaction
    [("voucher_life_cycle", Gen.voucherLifeCycle)] "issue" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`barriers.spock`, `six`, refines `barrier::main`, through the IR** (29,279 states). -/
theorem barriersSixBarrierIR :
    ElabRefinesAgree Gen.barriers [("barrier", Gen.barrier)] "six" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-! ## `ci/certs_sym.txt`, without the model's symmetry -/

/-- **`voting.spock`, `three_acceptors`, refines `consensus::main`, through the IR** (599
states). -/
theorem votingThreeAcceptorsConsensusIR :
    ElabRefinesAgree Gen.voting [("consensus", Gen.consensus)] "three_acceptors" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`german_control.spock`, `two_nodes`, refines `german_cmp_with_mutex::main`, through the
IR** (1,461 states). -/
theorem germanControlCmpIR : ElabRefinesAgree Gen.germanControl germanDeps "two_nodes" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-- **`german_data.spock`, `two_nodes`, refines `german_control::main`, through the IR** (3,390
states). -/
theorem germanDataControlIR : ElabRefinesAgree Gen.germanData germanDeps "two_nodes" 0 32 1000 :=
  elabRefinesAgree (by native_decide)

/-! ## What the lowering rejects -/

/-- The model with its mapping, or the spec, has more than `lowerCap` nodes, so
`verifyRefineIR` is false, and the Typed TLA route accepts. -/
def tooLarge (M A : Model) (f : TExpr) : Bool :=
  !(fitsCap M [f] lowerCap && fitsCap A [] lowerCap) && !verifyRefineIR M A f && verifyRefineN M A f

/-- **`tlcmc.spock`, `graph_7`, is not lowered**: its `init` is too large. -/
theorem tlcmc_tooLarge : checkElabRefine Gen.tlcmc [("mc_reachability", Gen.mcReachability)]
    "graph_7" 0 tooLarge = true := by native_decide

/-- **`scheduling_allocator.spock`, `refinement`, is not lowered**: its `next` and one of its
fairness actions are too large. -/
theorem schedulingAllocator_tooLarge :
    checkElabRefine Gen.schedulingAllocator allocatorDeps "refinement" 0 tooLarge = true := by
  native_decide

/-- **`allocator_implementation.spock`, `three_clients`, is not lowered**: its `next`, one of
its fairness actions, and its spec (`scheduling_allocator`) are too large. -/
theorem allocatorImplementation_tooLarge :
    checkElabRefine Gen.allocatorImplementation allocatorDeps "three_clients" 0 tooLarge = true := by
  native_decide

/-- **`write_through_cache.spock` is not lowered** (`two_procs`, and `live` against both
specs): its `next`, the action `serve_mem_q` and the mapping, which folds the queue with the
recursive `vmem`, are too large. So the corpus' refinement under strong fairness does not go
through the IR; `gateFairIR` and `flipRefinesIR` are the ones under strong fairness that do. -/
theorem writeThroughCache_tooLarge :
    checkElabRefine Gen.writeThroughCache memoryDeps "two_procs" 0 tooLarge = true ∧
    checkElabRefine Gen.writeThroughCache memoryDeps "live" 0 tooLarge = true ∧
    checkElabRefine Gen.writeThroughCache memoryDeps "live" 1 tooLarge = true := by native_decide

/-- **`vote_proof` is not lowered with the default frame**: 32 locals are too few. -/
theorem voteProof_frame : checkElabRefine Gen.voteProof [("consensus", Gen.consensus)]
    "three_acceptors" 0 (fun M _ f => (lowerModel M 32 [f]).isNone && (lowerModel M 1024 [f]).isSome) =
    true := by native_decide

/-! ## Negative tests, through the IR -/

/-- **A dropped fairness is rejected through the IR, and only by the liveness half**: `ewd840`
without `weakly_fair(State::system)`. -/
theorem ewd840Unfair_rejectedIR : checkElabRefine Gen.ewd840
    [("sync_termination_detection", Gen.syncTerminationDetection)] "ring_of_3" 0
    (fun M A f => !verifyRefineIR { M with fairness := [] } A f &&
      verifyRefineIR { M with fairness := [] } { A with fairness := [] } f) = true := by
  native_decide

/-- **A dropped fairness, one of four, is rejected through the IR**: `pcr_product` without its
last (`extend`). -/
theorem pcrProductDropped_rejectedIR : checkElabRefine Gen.pcrProduct pcrDeps "five" 0
    (fun M A f => !verifyRefineIR { M with fairness := M.fairness.dropLast } A f) = true := by
  native_decide

/-- **A wrong mapping is rejected through the IR**: the identity for `as_voting`. -/
theorem paxosIdentity_rejectedIR : checkElabRefine Gen.paxos [("voting", Gen.voting)]
    "three_acceptors" 0 (fun M A _ => !verifyRefineIR M A (.var "self")) = true := by native_decide

/-- **A liveness property of the spec that the model violates is rejected through the IR**:
`voting::main` with `next` weakly fair, where `paxos` declares no fairness. -/
theorem paxosSpecStronger_rejectedIR : checkElabRefine Gen.paxos [("voting", Gen.voting)]
    "three_acceptors" 0
    (fun M A f => !verifyRefineIR M { A with fairness := [⟨false, A.next⟩] } f) = true := by
  native_decide

/-- **A fairness action outside `next` is rejected through the IR**: `ewd840` with `next`
replaced by one that only stutters. -/
theorem ewd840Phantom_rejectedIR : checkElabRefine Gen.ewd840
    [("sync_termination_detection", Gen.syncTerminationDetection)] "ring_of_3" 0
    (fun M A f =>
      let M' := { M with next := .ret (.var "self"), deadlock := false }
      !verifyRefineIR M' { A with fairness := [] } f &&
      verifyRefineIR { M' with fairness := [] } { A with fairness := [] } f) = true := by
  native_decide

end Pipeline.Proofs.ElabRefine

#print axioms Pipeline.Proofs.ElabRefine.ewd840SyncIR
#print axioms Pipeline.Proofs.ElabRefine.barriersSixBarrierIR
#print axioms Pipeline.Proofs.ElabRefine.writeThroughCache_tooLarge
