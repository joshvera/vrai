import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.ThreeData.Census

namespace Pipeline.Surface.Tr.ThreeData

private def audited : List Lean.Name := [
  ``Tables.domain, ``Tables.init, ``Tables.step, ``Tables.generated, ``Tables.fair,
  ``Tables.expanded, ``Tables.reads, ``Tables.layout, ``Tables.paths, ``Tables.behavior,
  ``Tables.built, ``Tables.model, ``Tables.full, ``complete, ``batch]

#eval show Lean.CoreM Unit from do
  for name in audited do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {audited.length} three-data axiom reports"

end Pipeline.Surface.Tr.ThreeData

def main : List String → IO Unit
  | [graphs,inventory] => Pipeline.Surface.Tr.ThreeData.census graphs inventory
  | _ => throw <| IO.userError "expected parser graphs and translation-gaps inventory"
