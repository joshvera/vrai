import TwoPhaseChunks

namespace F0029.TwoPhase
open Machine Pipeline

theorem three_rms :
    produce graph "three_rms" = some checked ∧
    checked.model.Typed checked.source.plan.state.core ∧
    checked.source.frame.header.labels.map (·.text) = ["r1","r2","r3"] ∧
    checked.source.frame.header.invs.map Frame.Ref.key = [("State","consistent")] ∧
    checked.source.index 0 = 0 ∧ checked.model.invs.length = 1 ∧ checked.model.deadlock = true ∧
    Safe checked.model ∧ checked.source.safe := by
  obtain ⟨a,b,c,d,e,f,g⟩ := prepared
  exact ⟨a,b,c,d,e,f,g,chunked⟩

#print axioms three_rms
end F0029.TwoPhase
