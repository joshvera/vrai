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

/-!
# Compiled refinements of `.spock` files

As `Proofs/ElabRefine`, by `native_decide`: each theorem trusts the Lean compiler and carries
the one axiom `native_decide` adds for it. The state counts are `spock check`'s; a model of
`ci/certs_sym.txt` is checked without its symmetry, so its count is of states, not of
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
theorem ewd840Sync : ElabRefines Gen.ewd840
    [("sync_termination_detection", Gen.syncTerminationDetection)] "ring_of_3" 0 :=
  elabRefinesN (by native_decide)

/-- **`pcr_product.spock`, `five`, refines `pcr_stages::main`** via `State::as_stages` (305
states): four weakly fair actions give the spec's four. -/
theorem pcrProductStages : ElabRefines Gen.pcrProduct pcrDeps "five" 0 :=
  elabRefinesN (by native_decide)

/-- **`pcr_stages.spock`, `five`, refines `pcr_clean::main`** via `State::as_clean` (83
states). -/
theorem pcrStagesClean : ElabRefines Gen.pcrStages pcrDeps "five" 0 :=
  elabRefinesN (by native_decide)

/-- **`paxos.spock`, `three_acceptors`, refines `voting::main`** via `State::as_voting` (3,921
states). -/
theorem paxosThreeAcceptorsVoting :
    ElabRefines Gen.paxos [("voting", Gen.voting)] "three_acceptors" 0 :=
  elabRefinesN (by native_decide)

/-- **`voting.spock`, `three_ballots`, refines `consensus::main`** via `State::as_consensus`
(6,752 states). -/
theorem votingThreeBallotsConsensus :
    ElabRefines Gen.voting [("consensus", Gen.consensus)] "three_ballots" 0 :=
  elabRefinesN (by native_decide)

/-- **`voucher_transaction.spock`, `issue`, refines `voucher_life_cycle::main`** via
`State::as_life_cycle` (4,199 states). -/
theorem voucherIssueLifeCycle : ElabRefines Gen.voucherTransaction
    [("voucher_life_cycle", Gen.voucherLifeCycle)] "issue" 0 :=
  elabRefinesN (by native_decide)

/-- **`barriers.spock`, `six`, refines `barrier::main`** via `State::as_barrier` (29,279
states). -/
theorem barriersSixBarrier : ElabRefines Gen.barriers [("barrier", Gen.barrier)] "six" 0 :=
  elabRefinesN (by native_decide)

/-- **`voting.spock`, `three_acceptors`, refines `consensus::main`** (`ci/certs_sym.txt`; 599
states, 77 representatives under the model's symmetry). -/
theorem votingThreeAcceptorsConsensus :
    ElabRefines Gen.voting [("consensus", Gen.consensus)] "three_acceptors" 0 :=
  elabRefinesN (by native_decide)

/-- **`german_control.spock`, `two_nodes`, refines `german_cmp_with_mutex::main`**
(`ci/certs_sym.txt`; 1,461 states, 735 representatives). -/
theorem germanControlCmp : ElabRefines Gen.germanControl germanDeps "two_nodes" 0 :=
  elabRefinesN (by native_decide)

/-- **`german_data.spock`, `two_nodes`, refines `german_control::main`** (`ci/certs_sym.txt`;
3,390 states, 852 representatives). -/
theorem germanDataControl : ElabRefines Gen.germanData germanDeps "two_nodes" 0 :=
  elabRefinesN (by native_decide)

/-! ## Negative tests

Each runs the check on what `elabRefine` gives, with one part changed, and must be rejected. -/

/-- A dropped fairness: `ewd840` without `weakly_fair(State::system)` may stop before the
spec's `detect_termination`. -/
theorem ewd840Unfair_rejected : checkElabRefine Gen.ewd840
    [("sync_termination_detection", Gen.syncTerminationDetection)] "ring_of_3" 0
    (fun M A f => !verifyRefineN { M with fairness := [] } A f) = true := by native_decide

/-- The safety half of `ewd840Unfair_rejected` passes: the rejection is the liveness half's. -/
theorem ewd840Unfair_safe : checkElabRefine Gen.ewd840
    [("sync_termination_detection", Gen.syncTerminationDetection)] "ring_of_3" 0
    (fun M A f => verifyRefineN { M with fairness := [] } { A with fairness := [] } f) = true := by
  native_decide

/-- A dropped fairness, one of four: `pcr_product` without its last (`extend`). -/
theorem pcrProductDropped_rejected : checkElabRefine Gen.pcrProduct pcrDeps "five" 0
    (fun M A f => !verifyRefineN { M with fairness := M.fairness.dropLast } A f) = true := by
  native_decide

/-- A liveness property of the spec that the model violates: `pcr_stages`' four actions made
strongly fair hold of `pcr_product`, but `next` strongly fair with the model's fairness
removed does not. -/
theorem pcrProductStrong : checkElabRefine Gen.pcrProduct pcrDeps "five" 0
    (fun M A f =>
      verifyRefineN M { A with fairness := A.fairness.map fun b => { b with strong := true } } f &&
      !verifyRefineN { M with fairness := [] } { A with fairness := [⟨true, A.next⟩] } f) = true := by
  native_decide

/-- A wrong mapping: the identity for `as_voting`. -/
theorem paxosIdentity_rejected : checkElabRefine Gen.paxos [("voting", Gen.voting)]
    "three_acceptors" 0 (fun M A _ => !verifyRefineN M A (.var "self")) = true := by native_decide

/-- A liveness property of the spec that the model violates: `voting::main` with `next`
weakly fair. `paxos` declares no fairness, so it may stop. -/
theorem paxosSpecStronger_rejected : checkElabRefine Gen.paxos [("voting", Gen.voting)]
    "three_acceptors" 0
    (fun M A f => !verifyRefineN M { A with fairness := [⟨false, A.next⟩] } f) = true := by
  native_decide

end Pipeline.Proofs.ElabRefine

#print axioms Pipeline.Proofs.ElabRefine.ewd840Sync
#print axioms Pipeline.Proofs.ElabRefine.pcrProductStages
#print axioms Pipeline.Proofs.ElabRefine.barriersSixBarrier
