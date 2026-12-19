import InductionInput
import InductionClaims

namespace F0029.Induction.Run
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false
-- The shared normalization set covers different connectives on each input.
set_option linter.unusedSimpArgs false

run_cmd do
  let shape ← Lean.ofExcept (Columns.skeleton (Columns.schema checked) checked.source.plan.state)
  let code ← Lean.ofExcept (Columns.claims checked (Columns.columns shape))
  Columns.elaborate code

#print axioms reads
#print axioms base
run_cmd audit ``base
end F0029.Induction.Run
