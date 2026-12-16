import Probe

namespace Probe273
open Pipeline.Surface

private def changed : Row :=
  { expected with model := { expected.model with deadlock := false } }

theorem outerControls :
    (Except.error "refused" : Except String Row).isOk = false ∧
    (Except.ok changed : Except String Row).isOk = true ∧
    validate changed "S::safe" = .error "model" := by
  exact ⟨rfl, rfl, rfl⟩
#print axioms outerControls

-- Inspect only the constructor. The payload still needs the full equality in Kernel.lean.
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
theorem outerOk : (project literal).isOk = true := by rfl
#print axioms outerOk
end Probe273
