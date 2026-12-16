import Lean.Util.CollectAxioms
import Surface.Json
import Pipeline.Surface.Tr.Whole.Records.AtomExample
import Pipeline.Surface.Tr.Whole.Records.BindingChecks

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.AtomControls
open _root_.Surface
open AtomChoice
open BindingChecks

#eval show Lean.CoreM Unit from do
  let audited := [``completeOfReadings,``complete,``Atoms.Tables.meaning,``Atoms.Meaning.binder,
    ``Atoms.lookup,``Atoms.readings,``Atoms.ignored,``atomsComplete,``Sites.layout,``Sites.generated,
    ``Sites.construct,``Sites.initBlock,``Sites.initial,``AtomChoice.sound,``Sites.covered,
    ``Checked.frame,``Checked.valid,``Checked.translated,``AtomChoice.shape,
    ``Atoms.rejectsMissing,``Atoms.rejectsConstant,``Atoms.rejectsPermutation,``Atoms.rejectsType,
    ``Atoms.rejectsIndex,``rejectsBinder,``rejectsTruncated]
  for thm in audited do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{thm} depends on {ax}"
  IO.println s!"Verified {audited.length} atom axiom reports"

private def binderOK (st : Check.St) :=
  (cx st).patTyRec 0 ⟨96,97⟩ == some (.def_ 0)

private def observe (q : Bool) : Except String Unit := do
  let st ← Front.run graph (name q)
  let p := input st q
  let ds := bindings q
  let some ⟨"Cell",.struct [⟨"mark",.def_ 0⟩]⟩ := st.types[2]? | throw "Cell layout"
  let some (.local_ "x") := (inside st).resAtRec 0 ⟨120,121⟩ | throw "chosen value"
  unless agrees st file (model q) && plain st && inventory file st ds &&
      (Atoms.requests st.model.entries).map encModelEntry == p.entries.map encModelEntry &&
      st.stateTy == some (.def_ 2) && st.typeUnits[2]? == some 0 && binderOK st &&
      (inside st).tyAtRec 0 ⟨107,123⟩ == some (.def_ 2) && (refs p).all (installed st) &&
      st.atoms.get? "shared" == some [(0,1),(1,0)] do throw "atom checker tables"

  let missing := {st with model := {st.model with entries := st.model.entries.tail}}
  let d := color q
  let a :: b :: rest := d.values | throw "expected two or more labels"
  let swapped := {d with values := b :: a :: rest}
  -- Keep cardinality, positions, and the reverse index consistent with the
  -- mutation. Only the original type slot can expose this stale label order.
  let perm := [peer q,swapped]
  let reverse := {st with atoms := st.atoms.insert "red" [(0,1)] |>.insert "shared" [(0,0),(1,0)]}
  let wrong := {st with names := st.names.insert "Color" (.def_ 1)}
  let stale := {st with patTy := st.patTy.insert (0,96,97) (.def_ 1)}
  if inventory file missing ds || tables wrong ds || tables reverse ds || tables reverse perm ||
      binderOK stale then throw "accepted missing binding, wrong type, index, label order or binder"
  unless (Atoms.domain (Φ := .empty) (Γ := AtomChoice.Closed) d).e ==
      (Atoms.domain (Φ := .empty) (Γ := AtomChoice.Closed) swapped).e do throw "permutation changed cardinality"

  let t ← accept graph (name q)
  unless t.model.M.init == (action q).a && t.model.M.init != (action (!q)).a &&
      t.invNames == ["yes","yes"] && t.model.M.deadlock == !q && t.ignored.isEmpty do
    throw "wrong choice domain, returned field, predicates or deadlock"

#eval show IO Unit from do
  for q in [false,true] do IO.ofExcept (observe q)
  IO.println "Checked atom choices and rejected missing binding, wrong type, index, label permutation, stale binder and truncated domain"

private def shapeOK (st : Check.St) : Bool := Id.run do
  let some (.def_ id) := st.stateTy | return false
  let some ⟨_,.struct [⟨_,.def_ tid⟩]⟩ := st.types[id]? | return false
  let some ⟨_,.atoms _⟩ := st.types[tid]? | return false
  return true

/-- Reproduce the inline first refusal before removing *only* checked atom
declarations from the request view. Keep the complete recording state. -/
private def bucket (g : Graph) (m : String) : Except String String := do
  if (select? g m).isSome then return "named"
  let some f := g.files.head? | throw "missing entry"
  let [mo] := modelsNamed f m | throw "missing model"
  unless f.path == g.entry && g.models.contains m && (references mo).isEmpty do
    throw "entry or reference"
  let keys := mo.entries.map Check.modelKey
  if mo.base.isSome || keys.count "set init" != 1 || keys.count "set next" != 1 then
    return "outside"
  let st ← Front.run g m
  unless agrees st f mo do return "outside"
  let optional := ["set constraints","set invariants","set deadlock"]
  let expected := ["set init","set next"] ++ optional.filter (fun k => keys.contains k)
  if keys == expected && settingsOK g st mo.entries then return "inline"
  let some firstExtra := keys.find? (fun k => !expected.contains k) | return "outside"
  unless firstExtra.startsWith "atoms " do return "outside"
  unless domains st f do return "atom tables"
  let rest := Atoms.requests mo.entries
  let remaining := rest.map Check.modelKey
  if let some extra := remaining.find? (fun k => !expected.contains k) then
    return if extra.startsWith "const " then "constants" else extra
  if remaining != expected then return "order"
  unless settingsOK g st rest do return "context or sites"
  if shapeOK st then return "body review"
  return "record shape"

-- WholeModelTest has already checked this exact graph stream against the inventory.
def run (graphs fixture : String) : IO Unit := do
  let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile fixture) >>= decodeGraph)
  unless encGraph parsed == encGraph graph do throw <| IO.userError "whole_atoms.spock drift"
  let mut counts : Std.TreeMap String Nat := {}
  let mut total := 0
  for line in ← IO.FS.lines graphs do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in g.models do
      let why ← IO.ofExcept (bucket g m)
      counts := counts.insert why (counts.getD why 0 + 1)
      total := total + 1
      if why == "record shape" || why == "body review" then
        IO.println s!"Atom candidate {g.entry} {m} ({why})"
  for (why,n) in counts.toList do IO.println s!"Atom census {why}: {n}"
  let named := counts.getD "named" 0
  let inlineCount := counts.getD "inline" 0
  let firstAtoms := total - named - inlineCount - counts.getD "outside" 0
  unless total == 264 && named == 47 && inlineCount == 6 && firstAtoms == 75 &&
      counts.getD "constants" 0 == 55 && counts.getD "record shape" 0 == 8 &&
      counts.getD "body review" 0 == 0 do throw <| IO.userError "review changed atom coverage"
  IO.println "61/264 reached record checks (47 named + 6 inline + 8 atoms), 0/8 match the atom choice layout"

end Pipeline.Surface.Tr.Fragment.Whole.Records.AtomControls

def main : List String → IO Unit
  | [graphs,fixture] => Pipeline.Surface.Tr.Fragment.Whole.Records.AtomControls.run graphs fixture
  | _ => throw <| IO.userError "expected graphs and atom fixture"
