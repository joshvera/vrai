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
    ``scalarBinary, ``Descent.scalarTerm, ``Trace.scalarExpected, ``arithmeticValues,
    ``arithmeticRun]
  for thm in proofs do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on {ax}"
  IO.println s!"Verified {proofs.length} expression axiom reports"

namespace ScalarPairs
open Surface Pipeline.Surface.Tr

private def start : Check.St := { units := #[default], model := default, record := true }

private def pair (op : BinaryOp) (left right : ExprKind) : Expr :=
  .mk (.binary op (.mk left ⟨1,4⟩) (.mk right ⟨7,10⟩)) ⟨1,10⟩

private def checkPair (op : BinaryOp) (left right : ExprKind) (operand output : Check.Ty)
    (target : TypedTLA.Ty) : IO Unit := do
  let e := pair op left right
  let (v,st) ← IO.ofExcept (((Check.expr e none).run start).mapError (·.msg))
  unless v.ty == output && st.tyAt.get? (0,1,4) == some operand &&
      st.tyAt.get? (0,7,10) == some operand do
    throw <| IO.userError s!"wrong recorded operand or result type for {repr op}"
  let cx : Cx := { st, unit := 0, fn := "pair" }
  let result ← IO.ofExcept (tr 4 .empty (fun _ => none) cx e)
  unless result.ty == target do throw <| IO.userError s!"wrong translated type for {repr op}"

#eval show IO Unit from do
  let byte := Check.Ty.bv false 8
  for op in [BinaryOp.lt, .gt, .ge] do
    checkPair op (.int 0) (.int 1) .int .bool .bool
    checkPair op (.int 0) (.bitVec "1u8") byte .bool .bool
    checkPair op (.bitVec "1u8") (.int 0) byte .bool .bool
  for op in [BinaryOp.xor, .shl, .shr] do
    checkPair op (.int 0) (.bitVec "1u8") byte byte (.bv .unsigned .w8)
    checkPair op (.bitVec "1u8") (.int 0) byte byte (.bv .unsigned .w8)
  for other in ["1i8", "1u16"] do
    let e := pair .xor (.bitVec "0u8") (.bitVec other)
    if let .ok _ := (Check.expr e none).run start then
      throw <| IO.userError s!"checker accepted 0u8 xor {other}"
  IO.println "Checked scalar comparisons, shifts and xor in both operand orders"

end ScalarPairs
