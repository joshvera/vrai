import Pipeline.Verify
import Pipeline.Paxos

/-! A long compiled run, outside the default build: `lake build Pipeline.Proofs.Big`. -/

namespace Pipeline.Proofs

/-- Paxos `three_ballots` (MCPaxosSmall, 185,369 states). -/
theorem paxosThreeBallots : Safe (Paxos.model Paxos.threeBallots) := verifyN_sound (by native_decide)

end Pipeline.Proofs

#print axioms Pipeline.Proofs.paxosThreeBallots
