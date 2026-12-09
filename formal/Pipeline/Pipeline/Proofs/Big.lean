import Pipeline.Verify
import Pipeline.Paxos
import Pipeline.Surface.Verify
import Pipeline.Surface.Gen.Paxos

/-! A long compiled run, outside the default build: `lake build Pipeline.Proofs.Big`. -/

namespace Pipeline.Proofs

/-- Paxos `three_ballots` (MCPaxosSmall, 185,369 states). -/
theorem paxosThreeBallots : Safe (Paxos.model Paxos.threeBallots) := verifyN_sound (by native_decide)

/-- **`paxos.spock`, `three_ballots`** (MCPaxosSmall, 185,369 states), from the file's syntax
tree: `inv1`, `inv2`, `inv3`, `inv5` and the declared types. -/
theorem Elab.paxosThreeBallots : Surface.ElabSafe Surface.Gen.paxos "three_ballots" :=
  Surface.elabSafeN (by native_decide)

end Pipeline.Proofs

#print axioms Pipeline.Proofs.paxosThreeBallots
#print axioms Pipeline.Proofs.Elab.paxosThreeBallots
