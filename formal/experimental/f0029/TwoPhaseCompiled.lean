import TwoPhaseInput

/- P4 only. Keep the compiler-based comparison out of every kernel path. -/
namespace F0029.TwoPhase
open Pipeline

theorem compiled : Safe checked.model ∧ checked.source.safe := by
  have ok : verifyN checked.model = true := by native_decide
  have safe := verifyN_sound ok
  exact ⟨safe, checked.safe_iff.mp safe⟩

#print axioms compiled
end F0029.TwoPhase
