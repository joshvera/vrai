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
receiver and shadowing regressions, independently of the remaining family obligations. -/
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

private def boolBinder (x : _root_.Surface.Ident) (pos : Span) : SBinder :=
  .mk (.mk (.path ⟨[x],pos⟩) pos) (.type (.mk (.path ⟨[⟨"Bool",pos⟩],pos⟩ []) pos)) pos

/-- The old child premise could demand this impossible post-frame.
The receiver is Int before the Boolean write, even at an empty prefix. -/
theorem anyRejectsCapture {Γ Δ : TyEnv} {c parent : Cx} {s m : Check.St}
    (x : _root_.Surface.Ident) (pos : Span) (k : Nat)
    (frame : BodyStmt.Frame s Γ c) (has : s.body.hasSelf = true)
    (layout : Front.lay c.st Front.layDepth s.body.selfTy = some .int)
    (aliasing : c.self = some (c.name x.text))
    (write : (Check.bind x.text .bool).run s = .ok ((),m)) :
    Γ (c.name x.text) = some .int ∧
    ¬ BodyStmt.Frame m (Γ.extend (c.name x.text) .bool) (c.bind x.text) ∧
    ¬ AnyPrefix .empty Δ parent [boolBinder x pos] (k+1) (k+1) Γ c [boolBinder x pos] := by
  refine ⟨?_,?_,fun path => path.separate.1 x.text aliasing⟩
  · obtain ⟨y,τ,recv,ty,hit⟩ := frame.scope.receiver has
    cases Option.some.inj (aliasing.symm.trans recv)
    cases Option.some.inj (layout.symm.trans ty)
    exact hit
  · intro post
    cases write
    obtain ⟨y,τ,recv,ty,hit⟩ := post.scope.receiver has
    cases Option.some.inj (aliasing.symm.trans recv)
    cases Option.some.inj (layout.symm.trans ty)
    simp [TyEnv.extend] at hit

/-- The very same write reaches the body when x shadows a local.
Its target becomes Bool and self still reads the distinct Int slot. -/
theorem anyReachesShadow {Γ : TyEnv} {c : Cx} {s m : Check.St} {y : Var}
    (x : _root_.Surface.Ident) (pos : Span) (k : Nat)
    (frame : BodyStmt.Frame s Γ c) (sep : BodyStmt.Separate c)
    (recv : c.self = some y) (slot : Γ y = some .int)
    (outer : Γ (c.name x.text) = some .int)
    (read : c.patTyRec c.unit pos = some .bool)
    (write : (Check.bind x.text .bool).run s = .ok ((),m)) :
    AnyPrefix .empty Γ c [boolBinder x pos] (k+3) (k+2)
      (Γ.extend (c.name x.text) .bool) (c.bind x.text) [] ∧
    BodyStmt.Frame m (Γ.extend (c.name x.text) .bool) (c.bind x.text) ∧
    (Γ.extend (c.name x.text) .bool) (c.name x.text) = some .bool ∧
    (Γ.extend (c.name x.text) .bool) y = some .int := by
  obtain ⟨bind,_,localRead,_⟩ := anyShadowsInt (Δ := Γ) x pos pos (k+3) outer (fun _ _ h => h)
  refine ⟨?_,frame.afterChoice sep (fun _ _ => rfl) write rfl,localRead,?_⟩
  · have dom : DomainChild (k+2) .empty Γ c pos
        (.type (.mk (.path ⟨[⟨"Bool",pos⟩],pos⟩ []) pos)) .bool .bool :=
      ⟨read,_,boolDomain⟩
    exact AnyPrefix.ordinary (.start sep) rfl dom bind True.intro (sep.bind x.text)
  · have ne : y ≠ c.name x.text := fun eq => sep.1 x.text (recv.trans (congrArg some eq))
    simp [TyEnv.extend,ne,slot]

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
    ``AnyPrefix.separate, ``anyNameBinding, ``anyRejectsCapture, ``anyReachesShadow,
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
