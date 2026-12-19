import DriverInput
import InductionSteps
import ParametricGenerator

/- Shape diagnostics only. Neither a proposal nor a failed tactic proves safety. -/
namespace F0029.Driver
open Machine Induction Lean

def supported (g : _root_.Surface.Graph) (name family : String) : Except String Json := do
  let some v := views g name | throw "selected model or inductive list"
  let some _ := produce v.requested name | throw "requested model frame, declarations or typing"
  let some c := produce v.strengthened name | throw "strengthening resolution or typing"
  -- Applicability belongs to the selected strategy. A failed start on
  -- the anchor cannot discharge or mask a family prerequisite.
  if family.isEmpty then
    let row ← Columns.stateColumns c
    let _ ← Columns.claims c row
    let _ ← Columns.actions true c
    let _ ← Columns.actions false c
  else
    unless v.auxiliary.isEmpty do throw "additional family strengthening"
    let .ok h := Frame.select g name | throw "family header"
    unless h.carrier.text == family && h.more.isEmpty && !h.deadlock do
      throw "expected the sole atom carrier and deadlock disabled"
    let labels := h.labels.map (·.text)
    let stem := ((labels.headD "").dropEnd 1).toString
    unless labels == (List.range labels.length).map (fun i => stem ++ (i+1).repr) do
      throw "expected numbered labels starting at 1"
    let _ ← Parametric.generate c false
    let _ ← Parametric.generate c true
  if !startsOK c then
    return Json.mkObj [("outcome",.str "inconclusive"),("reason",.str "initialization: load, starts or predicate")]
  return Json.mkObj [("outcome",.str "candidate")]

def probe : IO Unit := do
  let (g,name) ← input
  let result := match supported g name (← IO.FS.readFile "family") with
    | .ok r => r
    | .error e => Json.mkObj [("outcome",.str "unsupported"),("reason",.str e)]
  IO.FS.writeFile "proposal.json" result.compress

#eval probe
end F0029.Driver
