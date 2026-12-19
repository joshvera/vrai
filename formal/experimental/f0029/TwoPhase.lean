import ModelVerdicts
import SurfaceQuote
import AtomInputs

namespace F0029.TwoPhase
open Machine TypedTLA Pipeline

elab "two_phase_input%" : term => quoteGraph AtomInputs.twoPhase

def graph : _root_.Surface.Graph := two_phase_input%

#guard (produce graph "three_rms").isSome
#guard (produce graph "three_rms").any fun c =>
  verifyK c.model 32 && (SearchK.search c.model 32).toList.length == 288

set_option maxHeartbeats 2000000 in
def checked : Checked graph "three_rms" :=
  (produce graph "three_rms").get (by decide +kernel)

set_option maxHeartbeats 16000000 in
theorem three_rms :
    produce graph "three_rms" = some checked ∧
    checked.model.Typed checked.source.plan.state.core ∧
    checked.source.frame.header.labels.map (·.text) = ["r1","r2","r3"] ∧
    checked.source.frame.header.invs.map Frame.Ref.key = [("State","consistent")] ∧
    checked.source.index 0 = 0 ∧ checked.model.invs.length = 1 ∧ checked.model.deadlock = true ∧
    Safe checked.model ∧ checked.source.safe := by
  have ok : verifyK checked.model 32 = true := by decide +kernel
  exact ⟨produce_complete checked, checked.typed, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, checked.verified ok⟩

#print axioms three_rms
end F0029.TwoPhase
