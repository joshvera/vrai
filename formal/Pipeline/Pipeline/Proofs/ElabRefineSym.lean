import Pipeline.Surface.ElabSym
import Pipeline.Surface.Gen.Paxos
import Pipeline.Surface.Gen.Voting

/-!
# Kernel-checked verdicts about `.spock` files on orbit representatives

`paxos` `one_acceptor` (`ci/refines_expected.txt`), with the symmetry its file declares: `elabRefineSym`
(`elabModelSym` for safety alone), the lowering, the search for representatives, the hints and
`checkRefineSym` in one closed term that `decide +kernel` evaluates. Axioms: Lean's three. The larger three are in
`Proofs/ElabRefineSymNative`.
-/

namespace Pipeline.Proofs.ElabRefineSym

open Pipeline.Surface
open Pipeline.IR (verifyRefineSym)

/-- **`paxos.spock`, `one_acceptor`, refines `voting::main`** under
`symmetry = [Acceptor, Value]` (25 representatives, spock's count: one acceptor and one value
have no renaming but the identity). -/
theorem paxosOneAcceptorVoting :
    ElabRefinesSym Gen.paxos [("voting", Gen.voting)] "one_acceptor" 0 :=
  elabRefinesSym (fuel := 100) (by decide +kernel)

/-- **`paxos.spock`, `one_acceptor`, is safe**, on representatives under its declared
symmetry: `elabModelSym` reads the setting that `elabModel` ignores. -/
theorem paxosOneAcceptorSafe : ElabSafeSym Gen.paxos "one_acceptor" :=
  elabSafeSym (fuel := 100) (by decide +kernel)

/-- A wrong mapping under the symmetry: the identity for `as_voting`. -/
theorem paxosIdentity_rejected : checkElabRefineSym Gen.paxos [("voting", Gen.voting)]
    "one_acceptor" 0
    (fun S => !verifyRefineSym { S with map := .var "self" } (frame := symFrame) (fuel := 100)) =
      true := by
  decide +kernel

end Pipeline.Proofs.ElabRefineSym
