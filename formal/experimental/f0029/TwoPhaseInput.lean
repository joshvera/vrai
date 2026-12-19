import ModelVerdicts
import SurfaceQuote
import AtomInputs

namespace F0029.TwoPhase
open Machine TypedTLA Pipeline

elab "two_phase_input%" : term => quoteGraph AtomInputs.twoPhase

def graph : _root_.Surface.Graph := two_phase_input%

set_option maxHeartbeats 2000000 in
def checked : Checked graph "three_rms" :=
  (produce graph "three_rms").get (by decide +kernel)

/-- P1 stops before evaluating the transition system. -/
theorem prepared :
    produce graph "three_rms" = some checked ∧
    checked.model.Typed checked.source.plan.state.core ∧
    checked.source.frame.header.labels.map (·.text) = ["r1","r2","r3"] ∧
    checked.source.frame.header.invs.map Frame.Ref.key = [("State","consistent")] ∧
    checked.source.index 0 = 0 ∧ checked.model.invs.length = 1 ∧ checked.model.deadlock = true := by
  exact ⟨produce_complete checked, checked.typed, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

#guard checked.model.plain && checked.model.invs.length == 1 && checked.model.deadlock
#print axioms prepared
end F0029.TwoPhase
