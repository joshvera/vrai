import Pipeline.Surface.Verify
import Pipeline.Surface.Gen.Ewd840
import Pipeline.Surface.Gen.SyncTerminationDetection
import Pipeline.Surface.Gen.PcrProduct
import Pipeline.Surface.Gen.PcrStages
import Pipeline.Surface.Gen.PcrClean
import Pipeline.Surface.Gen.Paxos
import Pipeline.Surface.Gen.Voting
import Pipeline.Surface.Gen.Consensus
import Pipeline.Surface.Gen.VoucherTransaction
import Pipeline.Surface.Gen.VoucherLifeCycle
import Pipeline.Surface.Gen.Barriers
import Pipeline.Surface.Gen.Barrier
import Pipeline.Surface.Gen.GermanControl
import Pipeline.Surface.Gen.GermanCmpWithMutex
import Pipeline.Surface.Gen.GermanData
import Pipeline.Surface.Gen.WriteThroughCache
import Pipeline.Surface.Gen.InternalMemory
import Pipeline.Surface.Gen.SchedulingAllocator
import Pipeline.Surface.Gen.SimpleAllocator
import Pipeline.Surface.Gen.AllocatorImplementation
import Pipeline.Surface.Gen.Tlcmc
import Pipeline.Surface.Gen.McReachability
import Pipeline.Surface.Gen.VoteProof
import Pipeline.Surface.Gen.ParReach
import Pipeline.Surface.Gen.Reachable

/-!
# Compiled refinements of `.spock` files

As `Proofs/ElabRefine`, by `native_decide`: each theorem trusts the Lean compiler and carries
the one axiom `native_decide` adds for it. The state counts are `spock check`'s; a model of
A model that declares a symmetry (the last four lines of `ci/refines_expected.txt`) is checked without its symmetry, so its count is of states, not of
representatives.
-/

namespace Pipeline.Proofs.ElabRefine

open Pipeline.Surface

def pcrDeps : List (String × File) := [("pcr_stages", Gen.pcrStages), ("pcr_clean", Gen.pcrClean)]

def germanDeps : List (String × File) :=
  [("german_control", Gen.germanControl), ("german_cmp_with_mutex", Gen.germanCmpWithMutex)]

/-- **`ewd840.spock`, `ring_of_3`, refines `sync_termination_detection::main`** via
`State::as_td` (302 states): under `weakly_fair(State::system)`, the spec's
`weakly_fair(State::detect_termination)` holds of the mapped behaviour. -/
theorem ewd840Sync : ElabRefines (.elab Gen.ewd840 [("sync_termination_detection", Gen.syncTerminationDetection)]) "ring_of_3" 0 :=
  elabRefinesN (by native_decide)

/-- **`pcr_product.spock`, `five`, refines `pcr_stages::main`** via `State::as_stages` (305
states): four weakly fair actions give the spec's four. -/
theorem pcrProductStages : ElabRefines (.elab Gen.pcrProduct pcrDeps) "five" 0 :=
  elabRefinesN (by native_decide)

/-- **`pcr_stages.spock`, `five`, refines `pcr_clean::main`** via `State::as_clean` (83
states). -/
theorem pcrStagesClean : ElabRefines (.elab Gen.pcrStages pcrDeps) "five" 0 :=
  elabRefinesN (by native_decide)

/-- **`paxos.spock`, `three_acceptors`, refines `voting::main`** via `State::as_voting` (3,921
states). -/
theorem paxosThreeAcceptorsVoting :
    ElabRefines (.elab Gen.paxos [("voting", Gen.voting)]) "three_acceptors" 0 :=
  elabRefinesN (by native_decide)

/-- **`voting.spock`, `three_ballots`, refines `consensus::main`** via `State::as_consensus`
(6,752 states). -/
theorem votingThreeBallotsConsensus :
    ElabRefines (.elab Gen.voting [("consensus", Gen.consensus)]) "three_ballots" 0 :=
  elabRefinesN (by native_decide)

/-- **`voucher_transaction.spock`, `issue`, refines `voucher_life_cycle::main`** via
`State::as_life_cycle` (4,199 states). -/
theorem voucherIssueLifeCycle : ElabRefines (.elab Gen.voucherTransaction [("voucher_life_cycle", Gen.voucherLifeCycle)]) "issue" 0 :=
  elabRefinesN (by native_decide)

/-- **`barriers.spock`, `six`, refines `barrier::main`** via `State::as_barrier` (29,279
states). -/
theorem barriersSixBarrier : ElabRefines (.elab Gen.barriers [("barrier", Gen.barrier)]) "six" 0 :=
  elabRefinesN (by native_decide)

/-- **`voting.spock`, `three_acceptors`, refines `consensus::main`** (a model with a symmetry, checked without it; 599
states, 77 representatives under the model's symmetry). -/
theorem votingThreeAcceptorsConsensus :
    ElabRefines (.elab Gen.voting [("consensus", Gen.consensus)]) "three_acceptors" 0 :=
  elabRefinesN (by native_decide)

/-- **`german_control.spock`, `two_nodes`, refines `german_cmp_with_mutex::main`**
(a model with a symmetry, checked without it; 1,461 states, 735 representatives). -/
theorem germanControlCmp : ElabRefines (.elab Gen.germanControl germanDeps) "two_nodes" 0 :=
  elabRefinesN (by native_decide)

/-- **`german_data.spock`, `two_nodes`, refines `german_control::main`** (a model with a symmetry, checked without it;
3,390 states, 852 representatives). -/
theorem germanDataControl : ElabRefines (.elab Gen.germanData germanDeps) "two_nodes" 0 :=
  elabRefinesN (by native_decide)

/-! ## Sequences, recursive functions and patterns -/

def memoryDeps : List (String × File) := [("internal_memory", Gen.internalMemory)]

def allocatorDeps : List (String × File) :=
  [("scheduling_allocator", Gen.schedulingAllocator), ("simple_allocator", Gen.simpleAllocator)]

/-- **`write_through_cache.spock`, `two_procs`, refines `internal_memory::main`** via
`State::as_internal` (5,196 states). The queue to memory is a sequence, and `vmem` folds it
with a recursive function. -/
theorem writeThroughCacheInternal :
    ElabRefines (.elab Gen.writeThroughCache memoryDeps) "two_procs" 0 :=
  elabRefinesN (by native_decide)

/-- **`write_through_cache.spock`, `live`, refines `internal_memory::live`** (5,196 states):
the corpus' refinement under strong fairness. Two weakly fair and two strongly fair actions
per processor pair and `weakly_fair(State::serve_mem_q)` give the spec's
`weakly_fair(do_or_rsp(p))` for each processor. -/
theorem writeThroughCacheLive : ElabRefines (.elab Gen.writeThroughCache memoryDeps) "live" 0 :=
  elabRefinesN (by native_decide)

/-- **`write_through_cache.spock`, `live`, refines `internal_memory::live_each`**: the spec's
`do(p)` and `rsp(p)` each weakly fair. -/
theorem writeThroughCacheLiveEach : ElabRefines (.elab Gen.writeThroughCache memoryDeps) "live" 1 :=
  elabRefinesN (by native_decide)

/-- **`scheduling_allocator.spock`, `refinement`, refines `simple_allocator::main`** via
`State::as_simple` (1,690 states; 7 weakly fair actions give the spec's 6). -/
theorem schedulingAllocatorSimple :
    ElabRefines (.elab Gen.schedulingAllocator allocatorDeps) "refinement" 0 :=
  elabRefinesN (by native_decide)

/-- **`allocator_implementation.spock`, `three_clients`, refines `scheduling_allocator::main`**
via `State::as_scheduling` (17,701 states; 43 weakly fair actions give the spec's 7). 9 of the 43 (`r_req`, `r_alloc`,
`r_ret` on the empty resource set, per client) are never enabled, so 34 do any work
(`Proofs.Nonvacuity.allocatorDeadFairness`). -/
theorem allocatorImplementationScheduling :
    ElabRefines (.elab Gen.allocatorImplementation allocatorDeps) "three_clients" 0 :=
  elabRefinesN (by native_decide)

/-- **`tlcmc.spock`, `graph_7`, refines `mc_reachability::main`** via `State::as_mcr` (2,590
states), under `weakly_fair(next)` on both sides. -/
theorem tlcmcReachability :
    ElabRefines (.elab Gen.tlcmc [("mc_reachability", Gen.mcReachability)]) "graph_7" 0 :=
  elabRefinesN (by native_decide)

/-- **`vote_proof.spock`, `three_acceptors`, refines `consensus::main`** (6,962 states);
`safe_at` is recursive. -/
theorem voteProofConsensus :
    ElabRefines (.elab Gen.voteProof [("consensus", Gen.consensus)]) "three_acceptors" 0 :=
  elabRefinesN (by native_decide)

/-- **`par_reach.spock`, `mc`, refines `reachable::main`** (393 states). -/
theorem parReachReachable : ElabRefines (.elab Gen.parReach [("reachable", Gen.reachable)]) "mc" 0 :=
  elabRefinesN (by native_decide)

/-! ## Negative tests

Each runs the check on what `elabRefine` gives, with one part changed, and must be rejected. -/

/-- A dropped fairness: `ewd840` without `weakly_fair(State::system)` may stop before the
spec's `detect_termination`. -/
theorem ewd840Unfair_rejected : checkElabRefine (.elab Gen.ewd840 [("sync_termination_detection", Gen.syncTerminationDetection)]) "ring_of_3" 0
    (fun M A f => !verifyRefineN { M with fairness := [] } A f) = true := by native_decide

/-- The safety half of `ewd840Unfair_rejected` passes: the rejection is the liveness half's. -/
theorem ewd840Unfair_safe : checkElabRefine (.elab Gen.ewd840 [("sync_termination_detection", Gen.syncTerminationDetection)]) "ring_of_3" 0
    (fun M A f => verifyRefineN { M with fairness := [] } { A with fairness := [] } f) = true := by
  native_decide

/-- A dropped fairness, one of four: `pcr_product` without its last (`extend`). -/
theorem pcrProductDropped_rejected : checkElabRefine (.elab Gen.pcrProduct pcrDeps) "five" 0
    (fun M A f => !verifyRefineN { M with fairness := M.fairness.dropLast } A f) = true := by
  native_decide

/-- A liveness property of the spec that the model violates: `pcr_stages`' four actions made
strongly fair hold of `pcr_product`, but `next` strongly fair with the model's fairness
removed does not. -/
theorem pcrProductStrong : checkElabRefine (.elab Gen.pcrProduct pcrDeps) "five" 0
    (fun M A f =>
      verifyRefineN M { A with fairness := A.fairness.map fun b => { b with strong := true } } f &&
      !verifyRefineN { M with fairness := [] } { A with fairness := [⟨true, A.next⟩] } f) = true := by
  native_decide

/-- A wrong mapping: the identity for `as_voting`. -/
theorem paxosIdentity_rejected : checkElabRefine (.elab Gen.paxos [("voting", Gen.voting)])
    "three_acceptors" 0 (fun M A _ => !verifyRefineN M A (.var "self")) = true := by native_decide

/-- A liveness property of the spec that the model violates: `voting::main` with `next`
weakly fair. `paxos` declares no fairness, so it may stop. -/
theorem paxosSpecStronger_rejected : checkElabRefine (.elab Gen.paxos [("voting", Gen.voting)])
    "three_acceptors" 0
    (fun M A f => !verifyRefineN M { A with fairness := [⟨false, A.next⟩] } f) = true := by
  native_decide

/-- **Strong fairness is used on a corpus model**: `write_through_cache` `live` with its two
strongly fair actions made weakly fair does not pass. -/
theorem writeThroughCacheWeak_rejected : checkElabRefine (.elab Gen.writeThroughCache memoryDeps) "live" 0
    (fun M A f => (M.fairness.map (·.strong) == [false, false, true, true, false]) &&
      !verifyRefineN { M with fairness := M.fairness.map fun a => { a with strong := false } } A f) =
    true := by native_decide

/-- A dropped fairness: `write_through_cache` `live` without `weakly_fair(State::serve_mem_q)`. -/
theorem writeThroughCacheDropped_rejected :
    checkElabRefine (.elab Gen.writeThroughCache memoryDeps) "live" 0
      (fun M A f => !verifyRefineN { M with fairness := M.fairness.dropLast } A f) = true := by
  native_decide

/-- A fairness action outside `next`: `ewd840` with `next` replaced by one that only stutters
keeps `weakly_fair(State::system)`, which is enabled and never taken. The sub-action condition
rejects it, also against the spec without its fairness. -/
theorem ewd840Phantom_rejected : checkElabRefine (.elab Gen.ewd840 [("sync_termination_detection", Gen.syncTerminationDetection)]) "ring_of_3" 0
    (fun M A f =>
      let M' := { M with next := .ret (.var "self"), deadlock := false }
      !verifyRefineN M' { A with fairness := [] } f &&
      verifyRefineN { M' with fairness := [] } { A with fairness := [] } f) = true := by
  native_decide

end Pipeline.Proofs.ElabRefine

#print axioms Pipeline.Proofs.ElabRefine.writeThroughCacheLive
#print axioms Pipeline.Proofs.ElabRefine.ewd840Sync
#print axioms Pipeline.Proofs.ElabRefine.pcrProductStages
#print axioms Pipeline.Proofs.ElabRefine.barriersSixBarrier
