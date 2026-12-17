import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyRecordConstructors
import Pipeline.Surface.Tr.Whole.Records.BodyRecordGuards

/-! F0019, #440. Audit the records lemmas and both induction principles. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords

#eval show Lean.CoreM Unit from do
  let names := [
    ``committedVisit, ``emptyTuple, ``tupleCons, ``emptyRecord,
    ``nullaryAt, ``constructorPath, ``component, ``storedField,
    ``boundChild, ``rangeField, ``wildcard, ``namePattern,
    ``boolPattern, ``intPattern, ``fixedPattern, ``noFields,
    ``binderWild, ``binderName, ``valueEnd, ``actionEnd,
    ``actionCons, ``guardPattern, ``expandAt, ``subCons,
    ``patternInduction, ``bodyInduction, ``letWild, ``letEmpty,
    ``freshRead, ``injectAt, ``payloadSlot, ``Arguments.tuple,
    ``positional, ``inferredSome, ``genericNullary, ``rowPayload, ``namedVariant,
    ``LiteralTree.lookups, ``GuardReads.cases]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} records and matches axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
