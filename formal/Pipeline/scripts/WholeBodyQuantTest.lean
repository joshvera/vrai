import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyQuantValues
import Pipeline.Surface.Tr.Whole.Records.BodyQuantBinders
import Pipeline.Surface.Tr.Whole.Records.BodyQuantQuote
import Pipeline.Surface.Tr.Whole.Records.BodyQuantActions
import Pipeline.Surface.Tr.Whole.Records.BodyQuantSets
import Pipeline.Surface.Tr.Whole.Records.BodyQuantKeys
import Pipeline.Surface.Tr.Whole.Records.BodyQuantProbe

/-! F0019, #440. Audit the quantifier and set lemmas, including the
shadowing regression, independently of the remaining family obligations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA

/-- An ordinary any binder reuses the target of an outer integer local.
Both suffix environments now expose Bool at that name. -/
theorem anyShadowsInt {Γ Δ : TyEnv} {c : Cx} (x : _root_.Surface.Ident)
    (path pos : Span) (k : Nat) (outer : Γ (c.name x.text) = some .int)
    (ext : BodyEntry.Extends Γ Δ) :
    bindPat (Φ := .empty) k c (.mk (.path ⟨[x],path⟩) pos) .bool .bool =
      .ok (c.name x.text, [], c.bind x.text) ∧
    BodyEntry.Extends (Γ.extend (c.name x.text) .bool) (Δ.extend (c.name x.text) .bool) ∧
    (Δ.extend (c.name x.text) .bool) (c.name x.text) = some .bool ∧
    ¬ BodyEntry.Extends Γ (Δ.extend (c.name x.text) .bool) := by
  refine ⟨rfl, extendBinder (Φ := .empty) ext (c.name x.text) .bool [], ?_, ?_⟩
  · simp [TyEnv.extend]
  · intro old
    have wrong := old _ _ outer
    simp [TyEnv.extend] at wrong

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
    ``noBoolActionAtInt, ``extendBinder, ``LocalBinders.frame, ``anyShadowsInt,
    ``LocalBinders.advance, ``elements, ``moreValue, ``setLiteral,
    ``emptyBracesMap, ``entries, ``mapLiteral, ``interval,
    ``bitMembership, ``setMembership, ``rangeMembership, ``containsKey,
    ``mapsValue, ``DomainChild.term, ``recordedBound, ``rangeDomain,
    ``LocalBinders.enter, ``walkBinders, ``nameBinding, ``quantNameBinding,
    ``nameRun, ``checkedName, ``quantify, ``boolean,
    ``choose, ``mapOfName, ``sum, ``closedCount,
    ``emptyLeaf, ``random, ``picks, ``mapsChild,
    ``oneOf, ``anyBinders, ``anyStep, ``setRun,
    ``setLayout, ``finalBinder, ``singleSet, ``keyFields,
    ``keyFrame, ``keyBody, ``literalProbe, ``probeRun,
    ``membership, ``declaredContains]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} quantifier axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
