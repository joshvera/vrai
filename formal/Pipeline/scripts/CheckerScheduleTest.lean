import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.CheckerLemmas

/-! Audit the schedule and the three results consumed by the family proofs. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory

private def audited : List Lean.Name := [
  ``Growth.unchanged, ``Growth.trans, ``Growth.register, ``Account.grow, ``Account.pop,
  ``drain, ``queueAccount, ``queueStable, ``phases, ``ordinaryFold, ``Phases.finishAccount,
  ``coverageOfAccount, ``declarationOfAccount, ``Phases.stable, ``recordingStartOfStable,
  ``callableCoverage, ``declarationPreservation, ``resolvedInputStability]

#eval show Lean.CoreM Unit from do
  for name in audited do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {audited.length} checker schedule axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
