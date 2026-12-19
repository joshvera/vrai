import TwoPhaseInput

namespace F0029.TwoPhase
open Machine Pipeline

/- P2 keeps the original kernel theorem and the structural search. -/
set_option maxHeartbeats 16000000 in
theorem kernelBaseline :
    produce graph "three_rms" = some checked ∧
    checked.model.Typed checked.source.plan.state.core ∧
    checked.source.frame.header.labels.map (·.text) = ["r1","r2","r3"] ∧
    checked.source.frame.header.invs.map Frame.Ref.key = [("State","consistent")] ∧
    checked.source.index 0 = 0 ∧ checked.model.invs.length = 1 ∧ checked.model.deadlock = true ∧
    Safe checked.model ∧ checked.source.safe := by
  have ok : verifyK checked.model 32 = true := by decide +kernel
  obtain ⟨a,b,c,d,e,f,g⟩ := prepared
  exact ⟨a,b,c,d,e,f,g,checked.verified ok⟩

#print axioms kernelBaseline
end F0029.TwoPhase
