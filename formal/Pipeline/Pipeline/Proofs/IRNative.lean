import Pipeline.IR.Check
import Pipeline.Verify
import Pipeline.TokenRing
import Pipeline.Paxos

/-!
# Verdicts through the IR, compiled

`verifyIR M = true` closed by `native_decide`, which trusts the Lean compiler and adds one axiom
per theorem. The reference evaluator (`SpockIR`) is not precompiled, so it runs interpreted.
-/

namespace Pipeline.Proofs

open Pipeline.IR

theorem tokenRing44_ir : verifyIR (TokenRing.model 4 4) = true := by native_decide

/-- Token ring 4×4 through the IR (256 states), compiled. -/
theorem tokenRing44IR : Safe (TokenRing.model 4 4) := verifyIR_sound tokenRing44_ir

theorem paxosThree_ir : verifyIR (Paxos.model Paxos.threeAcceptors) = true := by native_decide

/-- Paxos `three_acceptors` through the IR (3,921 states), compiled. -/
theorem paxosThreeIR : Safe (Paxos.model Paxos.threeAcceptors) := verifyIR_sound paxosThree_ir

/-- Both routes agree on Paxos `three_acceptors`. -/
example : verifyIR (Paxos.model Paxos.threeAcceptors) =
    verifyN (Paxos.model Paxos.threeAcceptors) := by
  native_decide

theorem tokenRing55_ir : verifyIR (TokenRing.model 5 5) = true := by native_decide

/-- Token ring 5×5 through the IR (3,125 states), compiled. -/
theorem tokenRing55IR : Safe (TokenRing.model 5 5) := verifyIR_sound tokenRing55_ir

end Pipeline.Proofs

#print axioms Pipeline.Proofs.tokenRing44IR
#print axioms Pipeline.Proofs.paxosThreeIR
