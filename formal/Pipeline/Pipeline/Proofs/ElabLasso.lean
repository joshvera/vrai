import Pipeline.Proofs.ElabRefine
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.TokenRingBump

/-!
# Compiled liveness violations of `.spock` files

As `Proofs/Elab` and `Proofs/ElabRefine`, for the verdicts spock reports as violated: each
theorem runs the typed translator, the search for a fair lasso and its check in one closed
term that `native_decide` evaluates. Axioms: Lean's three and that theorem's `native_decide`
axiom.
-/

namespace Pipeline.Proofs.ElabLasso

open Pipeline.Surface Pipeline.Proofs.ElabRefine

/-- **`ci/live/token_ring_bump.spock`, `bumped`, violates `stab`** (27 states; not corpus):
the token ring where node 0 may inject a value without holding the token has a behaviour,
weakly fair for its `next`, with more than one token infinitely often. spock reports the
property violated, with a lasso of 9 states. -/
theorem tokenRingBumped_notStab : ElabNotStab (Tr.Frontend.ofJson GenG.tokenRingBump) "bumped" "stab" :=
  elabNotStabK (fuel := 100) (by native_decide)

/-- The control: the same file's ring without `bump` stabilizes. -/
theorem tokenRingThree_stab : ElabStab (Tr.Frontend.ofJson GenG.tokenRingBump) "three" "stab" :=
  elabStabK (fuel := 100) (by native_decide)

/-- Negative tests: neither verdict is given for the other model. -/
example : checkElabStab (Tr.Frontend.ofJson GenG.tokenRingBump) "three" "stab" (refuteStabK · · 100) = false := by
  native_decide

example : checkElabStab (Tr.Frontend.ofJson GenG.tokenRingBump) "bumped" "stab" (verifyStabK · · 100) = false := by
  native_decide

/-- **`ci/fair/gate.spock`, `starved`, does not refine `gate_spec::main`** (12 states): with
`take` only weakly fair, a process can wait for ever while the other takes and frees the lock,
and the spec's strong fairness of `enter` fails on the image. spock's check fails
(`ci/refines_expected.txt`, `gate` `starved`), and `verifyRefineK` only rejects the model (`Proofs/ElabRefine`). -/
theorem gateStarved_notRefines : ElabNotRefines (Tr.Frontend.ofJson GenG.gate) "starved" 0 :=
  elabNotRefinesK (fuel := 100) (by native_decide)

/-- **`ci/fair/gate.spock`, `held`, does not refine `gate_spec::main`**: without the fairness
of `unlock`, a process can keep the lock for ever, and the spec's weak fairness of `leave`
fails on the image. -/
theorem gateHeld_notRefines : ElabNotRefines (Tr.Frontend.ofJson GenG.gate) "held" 0 :=
  elabNotRefinesK (fuel := 100) (by native_decide)

/-- Negative test: no lasso is found against `gateFair`. -/
example : checkElabRefine (Tr.Frontend.ofJson GenG.gate) "fair" 0 (refuteRefineK · · · 100) = false := by
  native_decide

end Pipeline.Proofs.ElabLasso

#print axioms Pipeline.Proofs.ElabLasso.tokenRingBumped_notStab
#print axioms Pipeline.Proofs.ElabLasso.tokenRingThree_stab
#print axioms Pipeline.Proofs.ElabLasso.gateStarved_notRefines
#print axioms Pipeline.Proofs.ElabLasso.gateHeld_notRefines
