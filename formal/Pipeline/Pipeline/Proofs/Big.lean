import Pipeline.IR.CheckSym
import Pipeline.Verify
import Pipeline.Paxos

/-! Long compiled runs, outside the default build: `lake build Pipeline.Proofs.Big`. -/

namespace Pipeline.Proofs

/-- Paxos `three_ballots` (MCPaxosSmall, 185,369 states). -/
theorem paxosThreeBallots : Safe (Paxos.model Paxos.threeBallots) := verifyN_sound (by native_decide)

open Pipeline.IR in
theorem paxosThreeBallotsSym_ir : verifyIRSym (Paxos.symModel Paxos.threeBallots) = true := by
  native_decide

/-- **Paxos `three_ballots` under `symmetry = [Acceptor, Value]`, on representatives**: 17,153
of its 185,369 states, the count `spock check` reports with that symmetry declared. -/
theorem paxosThreeBallotsSym : Safe (Paxos.symModel Paxos.threeBallots).closed :=
  IR.verifyIRSym_sound paxosThreeBallotsSym_ir

example : IR.repCount (Paxos.symModel Paxos.threeBallots) = 17153 := by native_decide

end Pipeline.Proofs

#print axioms Pipeline.Proofs.paxosThreeBallots
#print axioms Pipeline.Proofs.paxosThreeBallotsSym
