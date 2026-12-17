import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoots
import Pipeline.Surface.Tr.Whole.Records.BodyFamilySound

/-! F0019, #440. Discharge the statement fields of the shared family
composition at the selected roots. Use the expression induction for
ordinary returns, predicates, guards and matching scrutinees. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound

/-- The recording checker starts every visited block in ordinary mode.
This also covers specialized bodies in either pending queue. -/
theorem checkedModes : Modes where
  recording := recordingAtEntry
  ordinary := by
    intro g m st w i p pos
    have eq := BodyHistory.Pass.modesAt pos
    rw [BodyHistory.recordingStartOfStable (w := w) (BodyHistory.resolvedInputStability w)] at eq
    exact congrArg Prod.snd eq
  head := by
    intro step d stmt b m run ordinary
    exact (BodyStmt.headEffect run).staticOnly.trans ordinary

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (RequestRoots)
open BodySound (checkedModes Expressions GuardCases PendingStep Remainder)
open BodyHistory

variable {st : St} {rs : RequestRoots st} {S : Ty}

/-- The scanner supplies the raw read. Only its identity with the
uncoerced scrutinee type is a recording obligation. -/
theorem guardCases (selected : BodyLimits.roots st = .ok rs)
    (expr : Expressions rs)
    (read : GuardTypeAt rs) : GuardCases rs where
  recorded := by
    intro d b p e s xs tail n Γ c v u here run
    obtain ⟨_,raw,hit,_⟩ := here.matchRead selected
    have eq := read here run hit
    unfold Cx.checkTy at hit
    cases h : c.tyAtRec c.unit e.sp with
    | none => rw [h] at hit; contradiction
    | some t => rw [h] at hit; cases hit; rw [eq]
  pattern := by
    intro d b p e s xs tail n Γ c v u pat a missing m σ here run _ checked miss layout
    have same := missingState miss
    subst m
    obtain ⟨_,raw,hit,scan⟩ := here.matchRead selected
    rw [read here run hit] at scan
    have keep := (expr.cases here).stable (.guardLet here) run
    have after := (checkedModes.expressionFrame selected here).transport keep
    have frame : Frame u Γ c :=
      ⟨after.unit,after.owner,here.frame.active,after.recording,after.scope⟩
    rw [← here.finalState] at layout
    obtain ⟨r,matched,test,ready,owner,scope⟩ :=
      Guard.matching (Φ := .empty) (a := scanCx c) frame here.path.separate
        here.path.spare rfl rfl (constructorReads selected read here run checked) checked miss layout scan
    refine ⟨fun _ => ⟨r,matched,ready,test⟩,?_⟩
    intro other translated
    have eq := Except.ok.inj (translated.symm.trans matched)
    subst other
    exact patternPost here.finalState ((patternCaller .empty (n+1)).1 _ _ _ _ _ _ matched)
      frame (((Pass.step d).patternAt _ _ _).run checked) owner scope

/-- Only the branches outside the ordinary return case need statement
children. The statement induction assembles the conditional chains. -/
def PendingChildren (rs : RequestRoots st) (S : Ty) : Prop :=
  ∀ {b e z n Γ c σ},
    ActionReached rs (checkDepth-1) rs.state b [] e z n Γ c (Alg.act .empty S) (Out.top S) →
    PendingStep (checkDepth-2) b e → Front.lay st Front.layDepth rs.state = some σ →
    TailChildren Γ c (Alg.act .empty S) (Out.top S) rs.state σ (checkDepth-2) n b z e

theorem remainder (selected : BodyLimits.roots st = .ok rs)
    (expr : Expressions rs) (laws : LetLookups rs) (rhs : RhsChildren rs .empty)
    (result : ∀ e v z, ResultRead rs (checkDepth-1) (some .bool) e v z .bool)
    (binding : ActionLetChildren rs (Alg.act .empty S))
    (read : GuardTypeAt rs) (step : PendingChildren rs S) :
    Remainder rs S where
  values e v z := valueBindings selected laws rhs (result e v z)
  actions _ _ := actionLets selected laws rhs binding
  guards := guardCases selected expr read
  step := by
    intro b e z n Γ c here pending
    exact here.translateTail (d := checkDepth-2) selected (fun _ layout => step here pending layout)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
