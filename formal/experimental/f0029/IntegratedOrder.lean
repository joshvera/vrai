import Integrated

namespace F0029.Integrated
open Machine Pipeline TypedTLA

elab "less_seven%" : term => quoteGraph IntegratedInput.less7
elab "less_eight%" : term => quoteGraph IntegratedInput.less8

def seven : _root_.Surface.Graph := less_seven%
def eight : _root_.Surface.Graph := less_eight%

#guard (produce seven "checked").isSome
#guard (produce eight "checked").isSome

set_option maxHeartbeats 3000000

def strict : Checked seven "checked" := (produce seven "checked").get (by decide +kernel)
def loose : Checked eight "checked" := (produce eight "checked").get (by decide +kernel)

-- Both operands are applications of the same declaration. The left
-- instance returns Nat, widened to Int before the strict comparison.
theorem below_eight :
    Selected loose ∧ Safe loose.model ∧ loose.source.safe ∧
    (∀ v, Reachable loose.source.starts loose.source.follows v ↔ v ∈ path) := by
  have ok : verifyK loose.model 32 = true := by decide +kernel
  refine ⟨⟨produce_complete loose, loose.typed, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    (loose.verified ok).1, (loose.verified ok).2, loose.exact_reach (tr := path) ok ?_ ?_⟩ <;>
    decide +kernel

theorem equal_boundary :
    Selected strict ∧ findBad strict.model 32 = path ∧ strict.Violation path 0 ∧
    replayErr strict.model path = false ∧
    strict.source.observations (state 7 7 true) = [.ok (.bool false)] := by
  refine ⟨⟨produce_complete strict, strict.typed, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    strict.violation (i := 0) ?_ ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms below_eight
#print axioms equal_boundary

end F0029.Integrated
