import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyQuant

/-! F0019, #440. Audit the completed quantifier proofs independently of
the open induction in WholeBodyQuantOpen. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant

#eval show Lean.CoreM Unit from do
  let names := [
    ``domainInconclusive, ``binderBudget, ``boolDomain, ``rangeValue,
    ``quantNil, ``anyBlock, ``anyEmpty, ``noUnion,
    ``noQuantFuel, ``noAnyFuel, ``noPickFuel, ``emptySetElements,
    ``emptyMapEntries, ``armsRun, ``anyBlockRun, ``branchesCons,
    ``anyArms, ``scopeBinders, ``bindersRun, ``bindersCons,
    ``bindersInduction, ``booleanRun, ``anyNotValue, ``booleanNotStep,
    ``selectedTrace, ``choiceSuffix, ``guardOperand, ``anyVisit,
    ``selfAvailable, ``noMissingSelf, ``noBoolBlockAtInt, ``noBoolResultAtInt,
    ``noBoolActionAtInt]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} quantifier axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
