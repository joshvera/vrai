import Induction

namespace F0029.Induction.Run
open Machine TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

elab "inductionInput%" : term => do
  return Lean.toExpr (← input)

def request : _root_.Surface.Graph × String := inductionInput%
def checked : Checked request.1 request.2 :=
  (produce request.1 request.2).get (by decide +kernel)

theorem selected : request.1.models.contains request.2 = true := by decide +kernel
theorem initialized : startsOK checked = true := by decide +kernel

#eval show IO Unit from do
  let refs := checked.source.frame.header.invs.map Frame.Ref.key
  IO.println s!"assertions {refs}, generated {checked.source.index 0}, deadlock {checked.source.frame.header.deadlock}"

#print axioms initialized
end F0029.Induction.Run
