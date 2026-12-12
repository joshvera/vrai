import Pipeline.Surface.Verify
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.Majority

/-!
# A compiled verdict about a comprehension over a set of sequences (M10)

By `native_decide`: the theorem trusts the Lean compiler and carries the one axiom
`native_decide` adds for it.
-/

namespace Pipeline.Proofs.ElabWider

open Pipeline.Surface

/-- **`majority.spock`, `three_values`** (2,733 states): `type_ok`, `correct` and `inv`. The
initial states range over `seqs(BOUND)`, a recursive function whose step is
`{ s.push(v) for s in shorter, v: Value }`: the union, over the sequences `s`, of a
comprehension (`bigUnion`). -/
theorem majorityThreeValues : ElabSafe (Tr.Frontend.ofJson GenG.majority) "three_values" := elabSafeN (by native_decide)

end Pipeline.Proofs.ElabWider

#print axioms Pipeline.Proofs.ElabWider.majorityThreeValues
