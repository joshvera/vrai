import Pipeline.Live
import Pipeline.TokenRing
import Pipeline.Paxos

/-!
# Compiled verdicts

`verifyN M = true` closed by `native_decide`: the search (`Std.TreeSet`) and the check run
compiled, which trusts the Lean compiler; each theorem adds one `native_decide` axiom.
-/

namespace Pipeline.Proofs

/-- Token ring, 5 nodes, 5 values (3,125 states). -/
theorem tokenRing55 : Safe (TokenRing.model 5 5) := verifyN_sound (by native_decide)

/-- Token ring, spock's `six`: 6 nodes, 6 values (46,656 states). -/
theorem tokenRing66 : Safe (TokenRing.model 6 6) := verifyN_sound (by native_decide)

/-- Paxos `three_acceptors` (MCPaxosTiny, 3,921 states). -/
theorem paxosThree : Safe (Paxos.model Paxos.threeAcceptors) := verifyN_sound (by native_decide)

/-- Token ring 5x5 stabilizes: `◇□unique_token` under `WF(next)`. -/
theorem tokenRingStab55 : Safe (TokenRing.model 5 5) ∧
    Stab (TokenRing.model 5 5) (TokenRing.uniqueToken 5 5) := verifyStabN_sound (by native_decide)

/-- Token ring, spock's `six`, stabilizes: the model's own property `stab`. -/
theorem tokenRingStab66 : Safe (TokenRing.model 6 6) ∧
    Stab (TokenRing.model 6 6) (TokenRing.uniqueToken 6 6) := verifyStabN_sound (by native_decide)

end Pipeline.Proofs

#print axioms Pipeline.Proofs.tokenRing66
#print axioms Pipeline.Proofs.paxosThree
#print axioms Pipeline.Proofs.tokenRingStab55
#print axioms Pipeline.Proofs.tokenRingStab66
