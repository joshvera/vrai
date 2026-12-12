import Pipeline.Surface.ElabSym
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.Paxos

/-!
# Compiled verdicts about `.spock` files on orbit representatives

`paxos` `one_acceptor` (`ci/refines_expected.txt`), with the symmetry its file declares: the
typed translator's `symRefined` (`symModel` for safety alone) over the file's source graph, the
lowering, the search for representatives, the hints and `checkRefineSym` in one closed term
that `native_decide` evaluates. Axioms: Lean's three and that theorem's `native_decide` axiom.
The larger three are in `Proofs/ElabRefineSymNative`.
-/

namespace Pipeline.Proofs.ElabRefineSym

open Pipeline.Surface
open Pipeline.IR (verifyRefineSym)

/-- **`paxos.spock`, `one_acceptor`, refines `voting::main`** under
`symmetry = [Acceptor, Value]` (25 representatives, spock's count: one acceptor and one value
have no renaming but the identity). -/
theorem paxosOneAcceptorVoting :
    ElabRefinesSym (Tr.Frontend.ofJson GenG.paxos) "one_acceptor" 0 :=
  elabRefinesSym (fuel := 100) (by native_decide)

/-- **`paxos.spock`, `one_acceptor`, is safe**, on representatives under its declared
symmetry: `symModel` reads the setting that `meaning` ignores. -/
theorem paxosOneAcceptorSafe : ElabSafeSym (Tr.Frontend.ofJson GenG.paxos) "one_acceptor" :=
  elabSafeSym (fuel := 100) (by native_decide)

/-- A wrong mapping under the symmetry: the identity for `as_voting`. -/
theorem paxosIdentity_rejected : checkElabRefineSym (Tr.Frontend.ofJson GenG.paxos)
    "one_acceptor" 0
    (fun S => !verifyRefineSym { S with map := .var "self" } (frame := symFrame) (fuel := 100)) =
      true := by
  native_decide

end Pipeline.Proofs.ElabRefineSym
