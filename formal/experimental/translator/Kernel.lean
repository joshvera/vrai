import Probe

namespace Probe273
open Pipeline.Surface

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
theorem concrete : project literal = .ok expected := by rfl

theorem certified :
    ∃ t, Tr.accept literal "demo" = .ok t ∧ identify literal t = .ok ("S::safe", ReplayE.inv) ∧
      t.model.M = ReplayE.scalarModel ∧ Replayed t.model.M :=
  of_projection (Tr.accept literal "demo") (identify literal) (fun t => t.model.M) concrete

#print axioms concrete
#print axioms certified
end Probe273
