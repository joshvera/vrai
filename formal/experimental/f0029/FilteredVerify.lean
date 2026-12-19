import FiniteFiles
import FilteredVerdict
import Lean.Util.CollectAxioms

/- A separate opt-in leaf. Neither search nor a model-specific proof
is available here. The constraint list belongs to the original graph. -/
namespace F0029.Finite.Filtered.Run
open Machine
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

elab "filteredGraph%" : term => do
  let (_,g,_) ← input
  return Lean.toExpr g

elab "filteredName%" : term => do
  let (_,_,name) ← input
  return Lean.toExpr name

elab "filteredCandidate%" : term => do
  return Lean.toExpr (← candidate)

def graph : _root_.Surface.Graph := filteredGraph%
def selection : String := filteredName%
def claim : Candidate := filteredCandidate%
def checked : Constrained graph selection :=
  (produceConstrained graph selection).get (by decide +kernel)

theorem verified : graph.models.contains selection = true ∧ CertifiedFiltered checked claim :=
  ⟨by decide +kernel, certifyFiltered _ _ (by decide +kernel) (by decide +kernel)⟩

#print axioms verified

open Lean in
def summary : Json :=
  let scope := checked.source.base.frame.header
  let result := match claim with
    | .closure t => [("candidate",Json.str "closure"), ("entries",toJson t.toList.length)]
    | .failure why tr => [("candidate",Json.str "failure"), ("failure",toJson why),
        ("traceStates",toJson tr.length)]
  Json.mkObj ([("entry",toJson graph.entry),("selection",toJson selection),
    ("scope",.str "finite safety"),("deadlock",toJson checked.model.deadlock),
    ("generated",toJson (checked.source.base.index 0)),
    ("constraints",toJson (checked.source.input.filters.refs.map Frame.Ref.key)),
    ("invariants",toJson (scope.invs.map Frame.Ref.key)),
    ("assumptions",toJson (scope.assumptions.refs.map (·.id.text)))] ++ result)

run_cmd do
  let axs ← Lean.collectAxioms ``verified
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "unchecked proof or unapproved axiom in filtered verification"
  IO.FS.writeFile "claim.json" summary.compress

end F0029.Finite.Filtered.Run
