import Pipeline.Paxos
import Pipeline.Proofs.PaxosTreeOne

namespace Pipeline.Paxos

theorem checkOne : checkTree (model oneAcceptor) treeOne = true := by decide +kernel

/-- **Paxos, spock's `one_acceptor`**: invariants `inv1`-`inv5` hold in every reachable state
and nothing reachable errs. -/
theorem safeOne : Safe (model oneAcceptor) := checkTree_sound _ _ checkOne

end Pipeline.Paxos
#print axioms Pipeline.Paxos.safeOne
