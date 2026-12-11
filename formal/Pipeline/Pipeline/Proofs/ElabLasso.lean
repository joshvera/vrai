import Pipeline.Proofs.ElabRefine
import Pipeline.Surface.Gen.TokenRingBump

/-!
# Kernel-checked liveness violations of `.spock` files

As `Proofs/Elab` and `Proofs/ElabRefine`, for the verdicts spock reports as violated: each
theorem runs `elabFull` or `elabRefine`, the search for a fair lasso and its check in one
closed term that `decide +kernel` evaluates. Axioms: Lean's three.
-/

namespace Pipeline.Proofs.ElabLasso

open Pipeline.Surface Pipeline.Proofs.ElabRefine

/-- **`ci/live/token_ring_bump.spock`, `bumped`, violates `stab`** (27 states; not corpus):
the token ring where node 0 may inject a value without holding the token has a behaviour,
weakly fair for its `next`, with more than one token infinitely often. spock reports the
property violated, with a lasso of 9 states. -/
theorem tokenRingBumped_notStab : ElabNotStab (.elab Gen.tokenRingBump []) "bumped" "stab" :=
  elabNotStabK (fuel := 100) (by decide +kernel)

/-- The control: the same file's ring without `bump` stabilizes. -/
theorem tokenRingThree_stab : ElabStab (.elab Gen.tokenRingBump []) "three" "stab" :=
  elabStabK (fuel := 100) (by decide +kernel)

/-- Negative tests: neither verdict is given for the other model. -/
example : checkElabStab (.elab Gen.tokenRingBump []) "three" "stab" (refuteStabK · · 100) = false := by
  decide +kernel

example : checkElabStab (.elab Gen.tokenRingBump []) "bumped" "stab" (verifyStabK · · 100) = false := by
  decide +kernel

/-- **`ci/fair/gate.spock`, `starved`, does not refine `gate_spec::main`** (12 states): with
`take` only weakly fair, a process can wait for ever while the other takes and frees the lock,
and the spec's strong fairness of `enter` fails on the image. spock's check fails
(`ci/refines_expected.txt`, `gate` `starved`), and `verifyRefineK` only rejects the model (`Proofs/ElabRefine`). -/
theorem gateStarved_notRefines : ElabNotRefines (.elab Gen.gate gateDeps) "starved" 0 :=
  elabNotRefinesK (fuel := 100) (by decide +kernel)

/-- **`ci/fair/gate.spock`, `held`, does not refine `gate_spec::main`**: without the fairness
of `unlock`, a process can keep the lock for ever, and the spec's weak fairness of `leave`
fails on the image. -/
theorem gateHeld_notRefines : ElabNotRefines (.elab Gen.gate gateDeps) "held" 0 :=
  elabNotRefinesK (fuel := 100) (by decide +kernel)

/-- Negative test: no lasso is found against `gateFair`. -/
example : checkElabRefine (.elab Gen.gate gateDeps) "fair" 0 (refuteRefineK · · · 100) = false := by
  decide +kernel

end Pipeline.Proofs.ElabLasso

#print axioms Pipeline.Proofs.ElabLasso.tokenRingBumped_notStab
#print axioms Pipeline.Proofs.ElabLasso.tokenRingThree_stab
#print axioms Pipeline.Proofs.ElabLasso.gateStarved_notRefines
#print axioms Pipeline.Proofs.ElabLasso.gateHeld_notRefines
