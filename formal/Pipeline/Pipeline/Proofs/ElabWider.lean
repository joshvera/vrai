import Pipeline.Surface.Verify
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.MissionariesAndCannibals
import Pipeline.Surface.GenG.DiningPhilosophers
import Pipeline.Surface.GenG.SimpleMath
import Pipeline.Surface.GenG.Consensus

/-!
# Compiled verdicts about models with the constructs M10 adds to `elab`

`subsets` (Typed TLA's `powerset`), `enabled` (the action read as a
predicate, `enabledOf`) and a model without states, through the typed translator. Axioms: Lean's three and that
theorem's `native_decide` axiom.
-/

namespace Pipeline.Proofs.ElabWider

open Pipeline.Surface

/-- **`missionaries_and_cannibals.spock`, `three_each`: the invariant `solution` is violated**,
as spock reports: the puzzle has a solution. A step takes `any s in bank.subsets()`. -/
theorem missionariesThreeEach : ElabUnsafe (Tr.Frontend.ofJson GenG.missionariesAndCannibals) "three_each" :=
  elabUnsafeK (fuel := 100) (by native_decide)

/-- **`consensus.spock`, `inductive`** (4 states): `inv` holds; a step chooses
`any chosen in { v for v: Value }.subsets()`. -/
theorem consensusInductive : ElabSafe (Tr.Frontend.ofJson GenG.consensus) "inductive" :=
  elabSafeK (fuel := 100) (by native_decide)

/-- **`dining_philosophers.spock`, `five`** (58 states): the three assumptions and the
invariant `no_deadlock`, which is `enabled(self.next())`. -/
theorem diningPhilosophersFive : ElabSafe (Tr.Frontend.ofJson GenG.diningPhilosophers) "five" :=
  elabSafeK (fuel := 100) (by native_decide)

/-- **`simple_math.spock`, `seven_values`**: the model has no `init` and no `next`, so no
states; its eight assumptions hold. -/
theorem simpleMathSevenValues : ElabAssumed (Tr.Frontend.ofJson GenG.simpleMath) "seven_values" :=
  elabAssumed (by native_decide)

/-- A model without states is not `Safe`, which asks for an initial state: its verdict is
`Assumed`. -/
example : checkElab (Tr.Frontend.ofJson GenG.simpleMath) "seven_values" (verifyK · 100) = false := by native_decide

end Pipeline.Proofs.ElabWider

#print axioms Pipeline.Proofs.ElabWider.missionariesThreeEach
#print axioms Pipeline.Proofs.ElabWider.consensusInductive
#print axioms Pipeline.Proofs.ElabWider.diningPhilosophersFive
#print axioms Pipeline.Proofs.ElabWider.simpleMathSevenValues
