import ParametricInput
import ParametricGenerator
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline Pipeline.SymEval Parametric
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

run_cmd do
  let (code,count) ← Lean.ofExcept (generate checked false)
  Lean.logInfo m!"{count} symbolic returns"
  Columns.elaborate code

#print invariant
#print axioms base
run_cmd audit ``base
run_cmd audit ``next_eq
end F0029.Induction.Run
