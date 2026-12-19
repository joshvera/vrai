import FiniteFiles
import Lean.Util.CollectAxioms

/- Independent of search. The recipe accepts the summary only on a
successful kernel check, using fresh files for each invocation. -/
namespace F0029.Finite.Run
open Machine Pipeline TypedTLA

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

elab "finiteGraph%" : term => do
  let (_,g,_) ← input
  return Lean.toExpr g

elab "finiteSelection%" : term => do
  let (_,_,name) ← input
  return Lean.toExpr name

elab "finiteProposal%" : term => do
  return Lean.toExpr (← candidate)

def graph : _root_.Surface.Graph := finiteGraph%
def selection : String := finiteSelection%
def claim : Candidate := finiteProposal%

def checked : Checked graph selection :=
  (produce graph selection).get (by decide +kernel)

def tree : VTree := match claim with
  | .closure t => t
  | .failure .. => .leaf

elab "verify_candidate" : tactic => do
  match claim with
  | .closure t =>
    Lean.Elab.Tactic.evalTactic (← `(tactic| change checkTree checked.model tree = true))
    Certificate.certify checked.model t
  | .failure .. => Lean.Elab.Tactic.evalTactic (← `(tactic| decide +kernel))

theorem verified : graph.models.contains selection = true ∧ Certified checked claim := by
  refine ⟨by decide +kernel, certify _ _ (by decide +kernel) ?_⟩
  verify_candidate

#print axioms verified

open Lean in
def summary : Json :=
  let scope := checked.source.frame.header
  let result := match claim with
    | .closure t => [("candidate",Json.str "closure"), ("entries",toJson t.toList.length)]
    | .failure why tr => [("candidate",Json.str "failure"), ("failure",toJson why),
        ("traceStates",toJson tr.length)]
  Json.mkObj ([("entry",toJson graph.entry),("selection",toJson selection),
    ("scope",.str "finite safety"),("deadlock",toJson checked.model.deadlock),
    ("generated",toJson (checked.source.index 0)),
    ("invariants",toJson (scope.invs.map Frame.Ref.key)),
    ("assumptions",toJson (scope.assumptions.refs.map (·.id.text)))] ++ result)

-- A failed command need not stop elaboration of later commands.
-- Only the outer runner may report a verdict after the process exits.
run_cmd do
  let axs ← Lean.collectAxioms ``verified
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "unchecked proof or unapproved axiom in finite verification"
  IO.FS.writeFile "claim.json" summary.compress
end F0029.Finite.Run
