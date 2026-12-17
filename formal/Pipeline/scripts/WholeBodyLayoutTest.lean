import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutSound

/-! F0019, #440. Exercise the layout construction with no expression
translation hypothesis for literal bounds. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout

theorem nestedRange {c : BodyLimits.ScanCx} {lo hi : String} :
    Path c 4 (.map .bool (.map .int (.option (.range lo hi)))) 1 (.range lo hi) :=
  .child (.child (.child .here rfl .value) rfl .value) rfl .option

theorem literalResult {p : Input} {rs : BodyLimits.RequestRoots p.st}
    (request : BodySound.Selected p rs)
    (shape : Front.lay p.st Front.layDepth rs.state = some p.S)
    (endpoints : ForEndpoints (BodyLimits.stateScope p.st rs.initial.unit) 400 rs.state IntLiteral) :
    ∃ gen, LayoutResult p gen :=
  result request shape (literals endpoints)

#eval show Lean.CoreM Unit from do
  let names := [
    ``nothing, ``Reads.variable, ``Stable.here, ``Stable.less,
    ``Below.key, ``Below.outer, ``Stable.bound, ``Stable.payload,
    ``Reads.project, ``conjunction, ``batch, ``fields,
    ``product, ``natural, ``seqElements, ``distinctSeqNames,
    ``full, ``atSelf, ``setCheck, ``optionCheck,
    ``sequenceCheck, ``mapCheck, ``buildRows, ``branch,
    ``variant, ``FieldOf.scanned, ``Path.scanned, ``Path.structFields,
    ``Path.positive, ``Path.bound, ``Path.builds, ``Stable.state,
    ``generatedCheck, ``IntLiteral.value, ``Remaining.values, ``literals,
    ``Path.term, ``Path.range, ``construct, ``casesOfScan,
    ``result, ``families, ``nestedRange, ``literalResult]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} generated layout axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
