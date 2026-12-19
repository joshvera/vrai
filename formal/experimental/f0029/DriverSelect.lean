import DriverInput
import Pipeline.SymEval

/- Installed as InductionSelect only in a fresh driver work directory.
The pilot induction templates consume the strengthened graph as usual. -/
namespace F0029.Induction.Run
open Machine Driver

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

elab "driverGraph%" : term => do
  return Lean.toExpr (← input)

def raw : _root_.Surface.Graph × String := driverGraph%
def subjects : Views := (views raw.1 raw.2).get (by decide +kernel)
def request := (subjects.strengthened,raw.2)
def checked : Checked request.1 request.2 :=
  (produce request.1 request.2).get (by decide +kernel)
def target : Checked subjects.requested raw.2 :=
  (produce subjects.requested raw.2).get (by decide +kernel)

theorem selected : request.1.models.contains request.2 = true := by decide +kernel
theorem exactGoals : checked.source.frame.header.invs =
    target.source.frame.header.invs ++ subjects.auxiliary := by kernel_rfl

theorem transfer (h : Result checked) : Result target := by
  apply projectResult target checked (by decide +kernel) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) _ h
  intro v
  refine ⟨(checked.source.observations v).drop target.source.checks.length, ?_⟩
  kernel_rfl

open Lean in
def summary : Json :=
  let scope := target.source.frame.header
  Json.mkObj [("entry",toJson raw.1.entry),("selection",toJson raw.2),
    ("deadlock",toJson target.model.deadlock),("generated",toJson (target.source.index 0)),
    ("invariants",toJson (scope.invs.map Frame.Ref.key)),
    ("inductive",toJson (subjects.auxiliary.map Frame.Ref.key)),
    ("assumptions",toJson (scope.assumptions.refs.map (·.id.text)))]

run_cmd audit ``selected
run_cmd audit ``exactGoals
run_cmd audit ``transfer
end F0029.Induction.Run
