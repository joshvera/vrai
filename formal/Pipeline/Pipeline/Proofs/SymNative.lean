import Pipeline.IR.CheckSym
import Pipeline.Verify
import Pipeline.Paxos

/-!
# Verdicts on orbit representatives, compiled

`verifyIRSym S = true` closed by `native_decide`, which trusts the Lean compiler and adds one
axiom per theorem. The reference evaluator (`SpockIR`) is not precompiled, so it runs
interpreted.
-/

namespace Pipeline.Proofs

open Pipeline.IR

theorem paxosThreeSym_ir : verifyIRSym (Paxos.symModel Paxos.threeAcceptors) = true := by
  native_decide

/-- **Paxos `three_acceptors` under `symmetry = [Acceptor, Value]`, on representatives**: 443
of its 3,921 states, the count `spock check` reports with that symmetry declared. The group
has twelve renamings. -/
theorem paxosThreeSym : Safe (Paxos.symModel Paxos.threeAcceptors).closed :=
  verifyIRSym_sound paxosThreeSym_ir

/-- The representatives, and the states of the same model without reduction. -/
example : repCount (Paxos.symModel Paxos.threeAcceptors) = 443 ∧
    ((searchSorted (Paxos.symModel Paxos.threeAcceptors).closed).toOption.map List.length) =
      some 3921 := by
  native_decide

/-- The Typed TLA route, without symmetry, agrees on the closed model. -/
example : verifyN (Paxos.symModel Paxos.threeAcceptors).closed = true := by native_decide

/-- `three_acceptors` with the quorums `{a1, a2}` and `{a1, a3}`: every two intersect, and the
acceptors are not interchangeable. -/
def lopsided : Paxos.Config := { Paxos.threeAcceptors with quorums := [[0, 1], [0, 2]] }

/-- **A constant that the group does not fix is rejected**: a renaming of the acceptors moves
`Quorums`. -/
theorem paxosLopsided_rejected : verifyIRSym (Paxos.symModel lopsided) = false := by
  native_decide

/-- The same model passes with the renamings that fix `Quorums`: those of the values, and the
exchange of the second and third acceptors. -/
example : verifyIRSym { Paxos.symModel lopsided with sym := [(1, 2)] }
    ((groupTables [(1, 2)]).flatMap fun t => [t, (0, [0, 2, 1]) :: t]) = false ∧
    verifyIRSym (Paxos.symModel lopsided)
      ((groupTables [(1, 2)]).flatMap fun t => [t, (0, [0, 2, 1]) :: t]) = true := by
  native_decide

end Pipeline.Proofs

#print axioms Pipeline.Proofs.paxosThreeSym
