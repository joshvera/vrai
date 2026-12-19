import FiniteFiles

/- Regression check only. A failing verifier invocation by itself could
also be a resource failure. Prove rejection on a ready model. -/
namespace F0029.Finite.Reject
open Machine

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

elab "rejectedInput%" : term => do
  let (_,g,name) ← input
  return Lean.toExpr (g,name,← candidate)

def data : _root_.Surface.Graph × String × Candidate := rejectedInput%

def checked : Checked data.1 data.2.1 :=
  (produce data.1 data.2.1).get (by decide +kernel)

theorem rejected : ready checked = true ∧ accepts checked data.2.2 = false := by
  decide +kernel

#print axioms rejected
end F0029.Finite.Reject
