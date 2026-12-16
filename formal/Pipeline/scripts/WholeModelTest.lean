import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Actions

namespace Pipeline.Surface.Tr.Fragment.Whole.Controls

private def audited : List Lean.Name := [
  ``Valid.inventory, ``Valid.assemble, ``initial, ``complete, ``Action.sound, ``scalarModel]

#eval show Lean.CoreM Unit from do
  for name in audited do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    IO.println s!"{name}: {axioms.toList}"
  IO.println s!"Verified {audited.length} whole-model axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Controls
