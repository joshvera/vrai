import ParametricInput
import FiniteFiles

/- Check a finite path on the member of the requested family at exactly
the supplied positive size. The artifact still binds the original AST. -/
namespace F0029.Induction.Run
open Machine
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

elab "familySize%" : term => do
  let some n := (← IO.FS.readFile "size").toNat?
    | throwError "invalid family size"
  return Lean.toExpr n

elab "familyTrace%" : term => do
  return Lean.toExpr (← F0029.Finite.candidate)

def width : Nat := familySize%
theorem positive : 0 < width := by decide +kernel
def member := instanceAtSize width positive
def witness : F0029.Finite.Candidate := familyTrace%

theorem inputExact : request = raw := by kernel_rfl

theorem verified : member.source.size = width ∧ Exact member ∧
    (graphAt width).models.contains request.2 = true ∧
    F0029.Finite.Certified member witness ∧
    (match witness with | .failure .. => True | .closure _ => False) :=
  ⟨instanceSize width positive, exactAt width positive, selectedAt width,
    F0029.Finite.certify _ _ (by decide +kernel) (by decide +kernel), by trivial⟩

#print axioms verified

open Lean in
def familyClaim : Json :=
  let scope := member.source.frame.header
  match witness with
  | .closure _ => .null
  | .failure why tr => Json.mkObj [
      ("entry",toJson raw.1.entry), ("selection",toJson raw.2),
      ("scope",.str "finite safety"), ("carrier",toJson header.carrier.text),
      ("size",toJson width), ("deadlock",toJson member.model.deadlock),
      ("generated",toJson (member.source.index 0)),
      ("invariants",toJson (scope.invs.map Frame.Ref.key)),
      ("assumptions",toJson (scope.assumptions.refs.map (·.id.text))),
      ("candidate",.str "failure"), ("failure",toJson why), ("traceStates",toJson tr.length)]

run_cmd do
  audit ``inputExact
  audit ``verified
  audit ``original
  audit ``fresh
  IO.FS.writeFile "claim.json" familyClaim.compress

end F0029.Induction.Run
