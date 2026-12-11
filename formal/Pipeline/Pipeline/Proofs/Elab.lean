import Pipeline.Surface.Verify
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.Paxos
import Pipeline.Surface.GenG.LostUpdate

/-!
# Compiled verdicts about `.spock` files

The source graphs in `Surface/GenG` are `surface_ast_dump`'s, of spock's own
`specs/paxos.spock` and `specs/lost_update.spock`. Each theorem runs the typed translator
(`Tr.Frontend.ofJson`: decode, `check`, translate) and the search-and-check in one closed term
that `native_decide` evaluates. Axioms: Lean's three and that theorem's `native_decide` axiom.
-/

namespace Pipeline.Proofs.Elab

open Pipeline.Surface

/-- **`paxos.spock`, `one_acceptor`** (25 states): `quorum_assumption` holds, nothing errs, no
deadlock, the declared types and `inv2`, `inv3`, `inv4` hold everywhere. -/
theorem paxosOneAcceptor : ElabSafe (Tr.Frontend.ofJson GenG.paxos) "one_acceptor" :=
  elabSafeK (fuel := 100) (by native_decide)

/-- **`lost_update.spock`, `one_proc`** (3 states): `no_lost_update` holds. -/
theorem lostUpdateOneProc : ElabSafe (Tr.Frontend.ofJson GenG.lostUpdate) "one_proc" :=
  elabSafeK (fuel := 100) (by native_decide)

/-- **`lost_update.spock`, `two_procs`**: `no_lost_update` is violated, as spock reports. -/
theorem lostUpdateTwoProcs : ElabUnsafe (Tr.Frontend.ofJson GenG.lostUpdate) "two_procs" :=
  elabUnsafeK (fuel := 100) (by native_decide)

/-- Negative test: a model the file does not have is not verified. -/
example : checkElab (Tr.Frontend.ofJson GenG.paxos) "no_such_model" (verifyK · 100) = false := by native_decide

/-- Negative test: `two_procs` is not verified. -/
example : checkElab (Tr.Frontend.ofJson GenG.lostUpdate) "two_procs" (verifyK · 100) = false := by native_decide

end Pipeline.Proofs.Elab

#print axioms Pipeline.Proofs.Elab.paxosOneAcceptor
#print axioms Pipeline.Proofs.Elab.lostUpdateOneProc
#print axioms Pipeline.Proofs.Elab.lostUpdateTwoProcs
