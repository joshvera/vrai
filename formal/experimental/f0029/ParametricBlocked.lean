import ParametricWitness
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline Parametric
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

-- The same proposed prefix executes cleanly. Only the last edge is absent.
theorem blocked :
    isTraceB target.model history.tail = true ∧ target.clean history.tail = true ∧
    observed target (.map before) = true ∧ (target.source.successors (.map before)).2 = false ∧
    ¬ target.source.follows (.map before) (.map after) ∧
    failsAt target 0 (.map before) (.map after) = false ∧
    replayInv target.model history (target.source.index 0) = false ∧
    replayErr target.model history = false := by
  unfold Source.follows
  decide +kernel

#print axioms blocked
run_cmd audit ``blocked
end F0029.Induction.Run
