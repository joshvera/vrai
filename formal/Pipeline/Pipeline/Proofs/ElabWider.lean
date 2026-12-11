import Pipeline.Surface.Verify
import Pipeline.Surface.Gen.MissionariesAndCannibals
import Pipeline.Surface.Gen.DiningPhilosophers
import Pipeline.Surface.Gen.SimpleMath
import Pipeline.Surface.Gen.Consensus

/-!
# Kernel-checked verdicts about models with the constructs M10 adds to `elab`

`subsets` (Typed TLA's `powerset`), `enabled` (the action read as a
predicate, `enabledOf`) and a model without states. Axioms: Lean's three.
-/

namespace Pipeline.Proofs.ElabWider

open Pipeline.Surface

/-- **`missionaries_and_cannibals.spock`, `three_each`: the invariant `solution` is violated**,
as spock reports: the puzzle has a solution. A step takes `any s in bank.subsets()`. -/
theorem missionariesThreeEach : ElabUnsafe (.elab Gen.missionariesAndCannibals []) "three_each" :=
  elabUnsafeK (fuel := 100) (by decide +kernel)

/-- **`consensus.spock`, `inductive`** (4 states): `inv` holds; a step chooses
`any chosen in { v for v: Value }.subsets()`. -/
theorem consensusInductive : ElabSafe (.elab Gen.consensus []) "inductive" :=
  elabSafeK (fuel := 100) (by decide +kernel)

/-- **`dining_philosophers.spock`, `five`** (58 states): the three assumptions and the
invariant `no_deadlock`, which is `enabled(self.next())`. -/
theorem diningPhilosophersFive : ElabSafe (.elab Gen.diningPhilosophers []) "five" :=
  elabSafeK (fuel := 100) (by decide +kernel)

/-- **`simple_math.spock`, `seven_values`**: the model has no `init` and no `next`, so no
states; its eight assumptions hold. -/
theorem simpleMathSevenValues : ElabAssumed (.elab Gen.simpleMath []) "seven_values" :=
  elabAssumed (by decide +kernel)

/-- A model without states is not `Safe`, which asks for an initial state: its verdict is
`Assumed`. -/
example : checkElab (.elab Gen.simpleMath []) "seven_values" (verifyK · 100) = false := by decide +kernel

end Pipeline.Proofs.ElabWider

#print axioms Pipeline.Proofs.ElabWider.missionariesThreeEach
#print axioms Pipeline.Proofs.ElabWider.consensusInductive
#print axioms Pipeline.Proofs.ElabWider.diningPhilosophersFive
#print axioms Pipeline.Proofs.ElabWider.simpleMathSevenValues
