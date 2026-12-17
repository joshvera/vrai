import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyExpr

/-! Keep the proved parts of the expression induction independent of
the local, incomplete case split. -/
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr

open Surface in
example (q : Quant) (bs : List Binder) (b : Block) (sp : Span) :
    Ordinary (.mk (.quant q bs b) sp) ↔ q = .choose ∨ q = .sum := by
  cases q <;> simp [Ordinary,Expr.k]

#eval show Lean.CoreM Unit from do
  let proofs := [
    ``innerRun, ``expectedResult, ``traceExpr, ``stepValue, ``traceHead, ``traceSuffixes,
    ``traceBlock, ``checkedExpressions, ``expectedRun, ``boolValue, ``intValue,
    ``narrowedValue, ``suffixedValue, ``receiver, ``localRead, ``negation, ``intAt,
    ``interval, ``intervalRun, ``bodyInduction, ``checkedBool, ``checkedInt, ``selfRun,
    ``ExprReached.selfPresent, ``rootTrace, ``entryFrame, ``Frame.transport,
    ``checkedReached, ``Trace.boolLayout, ``Trace.intLayout, ``logicRun, ``notRun,
    ``Descent.child, ``boolAt, ``logicTerm, ``Descent.logic, ``Descent.intervalTerm,
    ``Descent.notTerm, ``Descent.binaryLogic, ``lexicalRead, ``intRun, ``bitRun,
    ``bitsLayout, ``negativeRun, ``negativeLayout, ``Trace.bitLayout, ``integerTerm,
    ``suffixTerm, ``bvArgument, ``Descent.negativeTerm, ``layoutMore, ``tupleRun,
    ``tupleLayout, ``layoutCons, ``Descent.items, ``Descent.tupleTerm, ``flattenedLeft,
    ``scalarRhs, ``pairRun, ``Trace.scalarEq, ``scalarLayout, ``siteLayout, ``scalarRun,
    ``scalarRead, ``numericScalar, ``Descent.scalarChild, ``Descent.scalarPair,
    ``scalarBinary, ``Descent.scalarTerm]
  for thm in proofs do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on {ax}"
  IO.println s!"Verified {proofs.length} expression axiom reports"
