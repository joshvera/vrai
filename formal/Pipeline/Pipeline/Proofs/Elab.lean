import Pipeline.Surface.Verify
import Pipeline.Surface.Gen.Paxos
import Pipeline.Surface.Gen.LostUpdate

/-!
# Kernel-checked verdicts about `.spock` files

The syntax trees in `Surface/Gen` are `ast_dump`'s, of spock's own `specs/paxos.spock` and
`specs/lost_update.spock`. Each theorem runs `elabModel` and the search-and-check in one
closed term that `decide +kernel` evaluates. Axioms: Lean's three.
-/

namespace Pipeline.Proofs.Elab

open Pipeline.Surface

/-- **`paxos.spock`, `one_acceptor`** (25 states): `quorum_assumption` holds, nothing errs, no
deadlock, the declared types and `inv2`, `inv3`, `inv4` hold everywhere. -/
theorem paxosOneAcceptor : ElabSafe (.elab Gen.paxos []) "one_acceptor" :=
  elabSafeK (fuel := 100) (by decide +kernel)

/-- **`lost_update.spock`, `one_proc`** (3 states): `no_lost_update` holds. -/
theorem lostUpdateOneProc : ElabSafe (.elab Gen.lostUpdate []) "one_proc" :=
  elabSafeK (fuel := 100) (by decide +kernel)

/-- **`lost_update.spock`, `two_procs`**: `no_lost_update` is violated, as spock reports. -/
theorem lostUpdateTwoProcs : ElabUnsafe (.elab Gen.lostUpdate []) "two_procs" :=
  elabUnsafeK (fuel := 100) (by decide +kernel)

/-- Negative test: a model the file does not have is not verified. -/
example : checkElab (.elab Gen.paxos []) "no_such_model" (verifyK · 100) = false := by decide +kernel

/-- Negative test: `two_procs` is not verified. -/
example : checkElab (.elab Gen.lostUpdate []) "two_procs" (verifyK · 100) = false := by decide +kernel

end Pipeline.Proofs.Elab

#print axioms Pipeline.Proofs.Elab.paxosOneAcceptor
#print axioms Pipeline.Proofs.Elab.lostUpdateOneProc
#print axioms Pipeline.Proofs.Elab.lostUpdateTwoProcs
