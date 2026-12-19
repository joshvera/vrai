import ModelVerdicts
import SurfaceQuote
import AtomInputs

namespace F0029.Commit
open Machine TypedTLA Pipeline

elab "commit_input%" : term => quoteGraph AtomInputs.tcommit

def graph : _root_.Surface.Graph := commit_input%

#guard (produce graph "three_rms").any fun c =>
  verifyK c.model 64 && (SearchK.search c.model 64).toList.length == 34

def checked : Checked graph "three_rms" :=
  (produce graph "three_rms").get (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem three_rms :
    produce graph "three_rms" = some checked ∧
    checked.model.Typed checked.source.plan.state.core ∧
    checked.source.frame.header.labels.map (·.text) = ["r1","r2","r3"] ∧
    checked.source.frame.header.invs.map Frame.Ref.key = [("State","consistent")] ∧
    checked.source.index 0 = 0 ∧ checked.model.invs.length = 1 ∧ checked.model.deadlock = false ∧
    Safe checked.model ∧ checked.source.safe := by
  have ok : verifyK checked.model 64 = true := by decide +kernel
  exact ⟨produce_complete checked, checked.typed, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, checked.verified ok⟩

#print axioms three_rms
end F0029.Commit
