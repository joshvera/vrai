import Lean
import Surface.Json
import Pipeline.Surface.Tr.RecordChoice.Admission

/-! F0019 / #248. Check the certificate against the freshly exported graph.
Evaluation here is a regression control, not a proof of preservation. -/
namespace Pipeline.Surface.Tr.RecordChoice.Controls
open _root_.Surface TypedTLA

private def audited : List Lean.Name := [
  ``Num.sound, ``Writes.sound, ``Call.sound, ``Arm.sound, ``choices, ``unresolved,
  ``Ranges.generated, ``Invariant.sound, ``Input.full, ``complete]

#eval show Lean.CoreM Unit from do
  for name in audited do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {audited.length} record choice axiom reports"

private def check (g : _root_.Surface.Graph) (reversed : Bool) : Except String Unit := do
  let st ← Front.run g "die_hard"
  let some input := derive st | throw "no record choice derivation"
  let expected := if reversed then ["small","big"] else ["big","small"]
  unless [input.plan.a.field,input.plan.b.field] == expected && input.steps.length == 6 &&
      input.plan.safe.key == "State::not_solved" do throw "unexpected plan"
  let sites := st.resAt.toList.filterMap fun (k,r) =>
    match r with
    | .fn "min" => some k
    | _ => none
  unless sites.length == 2 do throw "expected two helper references"
  for site in sites do
    let missing := { st with resAt := st.resAt.erase site }
    if (derive missing).isSome then throw "accepted unresolved helper"
  let t ← accept g "die_hard"
  let m := t.model.M
  unless t.invNames == [typesName,"not_solved"] && t.ignored.isEmpty && t.propErrs.isEmpty &&
      m.init == input.target.init && m.next == input.target.next && m.invs == input.target.invs do
    throw "model differs from derived actions or predicates"
  let [bounds,user] := m.invs | throw "invariant count"
  let jug := fun (big small : Int) =>
    if reversed then Val.pair (.int small) (.int big) else Val.pair (.int big) (.int small)
  unless m.evA (fun _ => none) m.init == ([jug 0 0],false) do throw "initial state"
  -- Check all six ordered results at every point in the declared domain.
  for i in [:6] do
    for j in [:4] do
      let b := Int.ofNat i
      let s := Int.ofNat j
      let env := Pipeline.Model.env (jug b s)
      let big := min (b+s) 5
      let small := min (b+s) 3
      let next := [jug b 3,jug 5 s,jug b 0,jug 0 s,jug big (b+s-big),jug (b+s-small) small]
      unless m.evA env m.next == (next,false) do throw s!"successors at {b},{s}"
      unless m.ev env bounds == .ok (.bool true) && m.ev env user == .ok (.bool (b != 4)) do
        throw s!"predicate at {b},{s}"
  for v in [jug (-1) 0,jug 6 0,jug 0 (-1),jug 0 4] do
    unless m.ev (Pipeline.Model.env v) bounds == .ok (.bool false) do throw "lost a range bound"
  let mut state := jug 0 0
  for next in [jug 5 0,jug 2 3,jug 2 0,jug 0 2,jug 5 2,jug 4 3] do
    let env := Pipeline.Model.env state
    unless m.ev env user == .ok (.bool true) && (m.evA env m.next).1.contains next do
      throw "broken counterexample"
    state := next
  unless m.ev (Pipeline.Model.env state) user == .ok (.bool false) do
    throw "lost not_solved violation"

def observe (g : _root_.Surface.Graph) : Except String Unit := do
  check g false
  let [file] := g.files | throw "unexpected imports"
  let .struct decl :: rest := file.ast.items | throw "missing State declaration"
  -- Leave constructor order, spread overrides and helper arguments untouched.
  let ast := { file.ast with items := .struct { decl with fields := decl.fields.reverse } :: rest }
  check { g with files := [{ file with ast }] } true

end Pipeline.Surface.Tr.RecordChoice.Controls

def main : List String → IO Unit
  | [graphs] => do
    let mut hits := 0
    for line in ← IO.FS.lines graphs do
      let g ← IO.ofExcept (Lean.Json.parse line >>= _root_.Surface.decodeGraph)
      if g.entry == "specs/die_hard.spock" then
        IO.ofExcept (Pipeline.Surface.Tr.RecordChoice.Controls.observe g)
        hits := hits + 1
    unless hits == 1 do throw <| IO.userError s!"expected one die_hard graph, got {hits}"
    IO.println "die_hard passed in both field orders, 24 states each, two missing resolutions rejected each, not_solved violated at (4,3)"
  | _ => throw <| IO.userError "expected parser graphs"
