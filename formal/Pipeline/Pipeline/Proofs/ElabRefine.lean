import Pipeline.Surface.Verify
import Pipeline.Surface.Gen.IncrementLocked
import Pipeline.Surface.Gen.IncrementAbstract
import Pipeline.Surface.Gen.IncrementRacy
import Pipeline.Surface.Gen.Peterson
import Pipeline.Surface.Gen.Lock
import Pipeline.Surface.Gen.Paxos
import Pipeline.Surface.Gen.Voting

/-!
# Kernel-checked refinements of `.spock` files

Corpus refinements of `ci/certs.txt` and `ci/certs_sym.txt`, from `ast_dump`'s trees of the
model's file and of the files it uses. Each theorem runs `elabRefine`, the search, the ranks
and `checkRefine` in one closed term that `decide +kernel` evaluates. Axioms: Lean's three.
-/

namespace Pipeline.Proofs.ElabRefine

open Pipeline.Surface

def incrementDeps : List (String × File) :=
  [("increment_abstract", Gen.incrementAbstract), ("increment_racy", Gen.incrementRacy)]

/-- **`increment_locked.spock`, `two_threads`, refines `increment_abstract::main`** via
`State::as_abstract` (9 states). -/
theorem incrementLockedAbstract : ElabRefines Gen.incrementLocked incrementDeps "two_threads" 0 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- **`increment_locked.spock`, `two_threads`, refines `increment_racy::main`** via
`State::as_racy`. -/
theorem incrementLockedRacy : ElabRefines Gen.incrementLocked incrementDeps "two_threads" 1 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- **`peterson.spock`, `two_procs`, refines `lock::main`** via `State::as_lock` (42 states). -/
theorem petersonLock : ElabRefines Gen.peterson [("lock", Gen.lock)] "two_procs" 0 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- **`paxos.spock`, `one_acceptor`, refines `voting::main`** via `State::as_voting` (25
states; `ci/certs_sym.txt`: the model declares a symmetry, and this is the model without
reduction). -/
theorem paxosOneAcceptorVoting : ElabRefines Gen.paxos [("voting", Gen.voting)] "one_acceptor" 0 :=
  elabRefinesK (fuel := 100) (by decide +kernel)

/-- Negative test, a wrong mapping: `as_racy` for `as_abstract`. `checkElabRefine` runs the
check on what `elabRefine` gives, here with the two mappings exchanged. -/
example : checkElabRefine Gen.incrementLocked incrementDeps "two_threads" 0
    (fun M A _ => match elabRefine Gen.incrementLocked incrementDeps "two_threads" 1 with
      | .ok r => !verifyRefineK M A r.map 100
      | .error _ => false) = true := by decide +kernel

/-- Negative test, a spec the model does not refine: `peterson` against `lock::main` with
`next` weakly fair. `peterson` declares no fairness, so it may stop. -/
example : checkElabRefine Gen.peterson [("lock", Gen.lock)] "two_procs" 0
    (fun M A f => !verifyRefineK M { A with fairness := [⟨false, A.next⟩] } f 100) = true := by
  decide +kernel

/-- Negative test: a refinement the model does not declare is not verified. -/
example : checkElabRefine Gen.peterson [("lock", Gen.lock)] "two_procs" 1
    (verifyRefineK · · · 100) = false := by decide +kernel

end Pipeline.Proofs.ElabRefine

#print axioms Pipeline.Proofs.ElabRefine.incrementLockedAbstract
#print axioms Pipeline.Proofs.ElabRefine.incrementLockedRacy
#print axioms Pipeline.Proofs.ElabRefine.petersonLock
#print axioms Pipeline.Proofs.ElabRefine.paxosOneAcceptorVoting
