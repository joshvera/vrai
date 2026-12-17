import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyQuantSound

/-! F0019, #440. These five results depend on the whole-model imports.
Keep them in the same gate as the independent collection cases. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant

#eval show Lean.CoreM Unit from do
  let names := [``domainInconclusive, ``actionChildren, ``bindingChildren,
    ``expressionChildren, ``soundOfChildren]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} quantifier integration axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
