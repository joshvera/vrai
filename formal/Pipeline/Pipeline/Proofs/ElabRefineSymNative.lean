import Pipeline.Surface.ElabSym
import Pipeline.Surface.Gen.Voting
import Pipeline.Surface.Gen.Consensus
import Pipeline.Surface.Gen.GermanControl
import Pipeline.Surface.Gen.GermanCmpWithMutex
import Pipeline.Surface.Gen.GermanData

/-!
# Refinements of `.spock` files on orbit representatives, by the compiler

The other three refinements of the models with a symmetry in `ci/refines_expected.txt`, each with the symmetry its file declares.
As `Proofs/ElabRefineSym`, by `native_decide`: each theorem trusts the Lean compiler and carries
one axiom of its own. The counts of representatives are spock's (`scripts/counts.lean` compares
them).
-/

namespace Pipeline.Proofs.ElabRefineSymNative

open Pipeline.Surface
open Pipeline.IR (verifyRefineSym)

def germanDeps : List (String × File) :=
  [("german_control", Gen.germanControl), ("german_cmp_with_mutex", Gen.germanCmpWithMutex)]

/-- **`voting.spock`, `three_acceptors`, refines `consensus::main`** on the 77 representatives
of its 599 states under `symmetry = [Acceptor, Value]`. -/
theorem votingThreeAcceptorsConsensus :
    ElabRefinesSym Gen.voting [("consensus", Gen.consensus)] "three_acceptors" 0 :=
  elabRefinesSym (fuel := 1000) (by native_decide)

/-- **`voting.spock`, `three_acceptors`, is safe**, on its 77 representatives. -/
theorem votingThreeAcceptorsSafe : ElabSafeSym Gen.voting "three_acceptors" :=
  elabSafeSym (fuel := 1000) (by native_decide)

/-- **`german_control.spock`, `two_nodes`, refines `german_cmp_with_mutex::main`** on the 735
representatives of its 1,461 states. -/
theorem germanControlCmp : ElabRefinesSym Gen.germanControl germanDeps "two_nodes" 0 :=
  elabRefinesSym (fuel := 1000) (by native_decide)

/-- **`german_data.spock`, `two_nodes`, refines `german_control::main`** on the 852
representatives of its 3,390 states. -/
theorem germanDataControl : ElabRefinesSym Gen.germanData germanDeps "two_nodes" 0 :=
  elabRefinesSym (fuel := 1000) (by native_decide)

/-! ## Negative tests -/

/-- A wrong mapping under the symmetry: the identity for `as_control`. -/
theorem germanDataIdentity_rejected : checkElabRefineSym Gen.germanData germanDeps "two_nodes" 0
    (fun S => !verifyRefineSym { S with map := .var "self" } (frame := symFrame)) = true := by
  native_decide

/-- A liveness property of the spec that the model violates: `consensus::main` with `next`
weakly fair. `voting` declares no fairness, so it may stop. -/
theorem votingSpecStronger_rejected : checkElabRefineSym Gen.voting [("consensus", Gen.consensus)]
    "three_acceptors" 0
    (fun S => !verifyRefineSym
      { S with spec := { S.spec with fairness := [⟨false, S.spec.next⟩] } } (frame := symFrame)) =
      true := by
  native_decide

end Pipeline.Proofs.ElabRefineSymNative
