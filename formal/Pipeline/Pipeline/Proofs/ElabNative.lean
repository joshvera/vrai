import Pipeline.Surface.Verify
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.TokenRing
import Pipeline.Surface.GenG.Paxos

/-!
# Compiled verdicts about `.spock` files

As `Proofs/Elab`, by `native_decide`: each theorem trusts the Lean compiler and carries the
one axiom `native_decide` adds for it.
-/

namespace Pipeline.Proofs.Elab

open Pipeline.Surface

/-- **`token_ring.spock`, `six`** (46,656 states): the three assumptions hold, nothing errs and
every counter stays within `0..M`. -/
theorem tokenRingSix : ElabSafe (Tr.Frontend.ofJson GenG.tokenRing) "six" := elabSafeN (by native_decide)

/-- **`token_ring.spock`, `six`, stabilizes**: its property `stab`,
`eventually(always(State::unique_token))`, under its fairness `weakly_fair(State::next)`. With
`tokenRingSix`'s conjuncts this is everything spock checks of the model. -/
theorem tokenRingSixStab : ElabStab (Tr.Frontend.ofJson GenG.tokenRing) "six" "stab" := elabStabN (by native_decide)

/-- **`paxos.spock`, `three_acceptors`** (MCPaxosTiny, 3,921 states): `inv1`, `inv2`, `inv3`,
`inv5` and the declared types. -/
theorem paxosThreeAcceptors : ElabSafe (Tr.Frontend.ofJson GenG.paxos) "three_acceptors" := elabSafeN (by native_decide)

end Pipeline.Proofs.Elab

#print axioms Pipeline.Proofs.Elab.tokenRingSix
#print axioms Pipeline.Proofs.Elab.tokenRingSixStab
#print axioms Pipeline.Proofs.Elab.paxosThreeAcceptors
