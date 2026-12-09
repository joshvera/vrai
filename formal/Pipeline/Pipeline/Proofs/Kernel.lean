import Pipeline.Replay
import Pipeline.Live
import Pipeline.TokenRing
import Pipeline.Paxos
import Pipeline.LostUpdate

/-!
# Kernel-checked verdicts

Each theorem is `verify M = true` (search and check in one term) closed by `decide +kernel`,
then `verifyK_sound` / `refuteB_sound` / `verifyStabK_sound` / `verifyLeadsK_sound` give the
verdict. Axioms: Lean's three.
-/

namespace Pipeline.Proofs

/-- **Dijkstra's token ring, 3 nodes, 3 values** (27 states): assumptions hold, nothing errs,
`type_ok` and `some_token` hold everywhere. -/
theorem tokenRing33 : Safe (TokenRing.model 3 3) := verifyK_sound (fuel := 100) (by decide +kernel)

/-- **Token ring, 4 nodes, 4 values** (256 states). -/
theorem tokenRing44 : Safe (TokenRing.model 4 4) := verifyK_sound (fuel := 100) (by decide +kernel)

/-- **Paxos `one_acceptor`** (25 states): `quorum_assumption`, no error, no deadlock,
`inv1`-`inv5` everywhere. -/
theorem paxosOne : Safe (Paxos.model Paxos.oneAcceptor) := verifyK_sound (fuel := 100) (by decide +kernel)

/-- **Lost update, one process**: holds (spock `one_proc`, 3 states). -/
theorem lostUpdateOne : Safe (LostUpdate.model 1) := verifyK_sound (fuel := 100) (by decide +kernel)

/-- **Lost update, two processes**: `no_lost_update` is violated (spock `two_procs`), refuted by
a trace `findBad` finds and `replay_*` checks. -/
theorem lostUpdateTwo : ¬ Safe (LostUpdate.model 2) := refuteB_sound (fuel := 100) (by decide +kernel)

/-- Negative test: the same model with the invariant dropped is not refuted. -/
example : refuteB { LostUpdate.model 2 with invs := [] } 100 = false := by decide +kernel

/-- Negative test: a model with no initial state is rejected by the check. -/
example : verifyK { TokenRing.model 3 3 with init := .any [] } 100 = false := by decide +kernel

/-- **Token ring 3x3 stabilizes** (spock's `stab`, `◇□unique_token` under `WF(next)`): every
fair behaviour ends with exactly one token for ever. -/
theorem tokenRingStab33 : Safe (TokenRing.model 3 3) ∧
    Stab (TokenRing.model 3 3) (TokenRing.uniqueToken 3 3) :=
  verifyStabK_sound (fuel := 100) (by decide +kernel)

/-- **Token ring 3x3: node 0's token moves on** (`c[0] = c[2] ~> c[0] ≠ c[2]` under `WF(next)`). -/
theorem tokenRingLeads33 : Safe (TokenRing.model 3 3) ∧
    LeadsTo (TokenRing.model 3 3) (TokenRing.atZero 3) (.not (TokenRing.atZero 3)) :=
  verifyLeadsK_sound (fuel := 100) (by decide +kernel)

/-- The token ring where node 0 may also create a token without holding one. It is safe and
never stabilizes: from a state with one token, `bump` makes a second. -/
def tokenRingMutant : Model :=
  { TokenRing.model 3 3 with next := .any [TokenRing.next 3 3, TokenRing.bump 3 3] }

/-- Negative test: the mutant passes the safety check, so the next rejection is the rank's. -/
example : verifyK tokenRingMutant 100 = true := by decide +kernel

/-- Negative test: the mutant's `◇□unique_token` is rejected. -/
example : verifyStabK tokenRingMutant (TokenRing.uniqueToken 3 3) 100 = false := by
  decide +kernel

/-- Negative test: a false property, `◇□(c[0] = 0)`, is rejected. -/
example : verifyStabK (TokenRing.model 3 3) (.eq (TokenRing.c (TokenRing.int 0)) (TokenRing.int 0))
    100 = false := by decide +kernel

/-- Negative test: a false leads-to, `unique_token ~> ¬unique_token`, is rejected. -/
example : verifyLeadsK (TokenRing.model 3 3) (TokenRing.uniqueToken 3 3)
    (.not (TokenRing.uniqueToken 3 3)) 100 = false := by decide +kernel

end Pipeline.Proofs

#print axioms Pipeline.Proofs.tokenRing44
#print axioms Pipeline.Proofs.paxosOne
#print axioms Pipeline.Proofs.lostUpdateTwo
#print axioms Pipeline.Proofs.tokenRingStab33
#print axioms Pipeline.Proofs.tokenRingLeads33
