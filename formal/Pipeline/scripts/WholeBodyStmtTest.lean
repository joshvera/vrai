import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyStmt

/-! Check the statement induction and its regressions on the built module. -/
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt

#eval show Lean.CoreM Unit from do
  let proofs := [
    ``valueNil, ``actionNil, ``returnSelf, ``guardCons, ``actionIf, ``actionBlock,
    ``returnStruct, ``stateResult, ``stepsCons, ``blockRun, ``stepBlockRun, ``valuesCons,
    ``stepsInduction, ``valuesInduction, ``unannotatedRun, ``valueName, ``valueIf,
    ``valueBlock, ``guardRun, ``scopeExtend, ``entryUnique, ``noOtherReplay, ``wrapValue,
    ``wrapAction, ``handlesTerm, ``noBoolAsInt, ``noBoolToIntReturn, ``receiverPresent,
    ``valueSuffix, ``actionSuffix, ``annotatedTail, ``rhsRun, ``letTerm, ``valuePattern,
    ``valueInduction, ``ordinary, ``stepName, ``stepPattern, ``stepMatch, ``stepBound,
    ``binaryDraw, ``stepDraw, ``actionInduction]
  for thm in proofs do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on {ax}"
  IO.println s!"Verified {proofs.length} statement axiom reports"
