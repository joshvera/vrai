import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyRecordConstructors
import Pipeline.Surface.Tr.Whole.Records.BodyRecordGuards
import Pipeline.Surface.Tr.Whole.Records.BodyRecordActions
import Pipeline.Surface.Tr.Whole.Records.BodyRecordBounds
import Pipeline.Surface.Tr.Whole.Records.BodyRecordLets
import Pipeline.Surface.Tr.Whole.Records.BodyRecordRows
import Pipeline.Surface.Tr.Whole.Records.BodyRecordFlat

/-! F0019, #440. Audit the records lemmas and both induction principles. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords

open _root_.Surface

-- Neither a nested tuple nor its literals require a constructor table.
example (c : Cx) (d : Nat) (b : Check.St) (s : Span) (t : Check.Ty) :
    BodyStmt.Guard.Lookups c d b
      (.mk (.tuple [.mk .wild s, .mk (.tuple [.mk (.int 3) s, .mk (.bool true) s]) s]) s) t := by
  apply LiteralTree.lookups
  apply LiteralTree.tuple
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact .wild
  apply LiteralTree.tuple
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact .int
  · exact .bool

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
    ``LiteralTree.lookups, ``GuardReads.cases, ``stepMatch, ``ArmRuns.origins,
    ``armPattern, ``orderedActions, ``sequentialStep, ``boundWrite,
    ``checkedBounds, ``scannedRange, ``noComponents, ``predicatePlan,
    ``Short.slot, ``suppliedRow, ``flatStep]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} records and matches axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
