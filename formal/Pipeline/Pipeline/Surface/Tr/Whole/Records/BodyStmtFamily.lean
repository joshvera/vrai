import Pipeline.Surface.Tr.Whole.Records.BodyStmtTailCases
import Pipeline.Surface.Tr.Whole.Records.BodyStmtMeet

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
    exact congrArg (fun f => f.2.1) eq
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

private theorem suffixBound {tail step d b xs n Γ c}
    (path : StmtPath rs tail step d b xs n Γ c) : n ≤ if step then 999 else 998 := by
  induction path with
  | root => exact Nat.le_refl _
  | suffix _ _ _ ih => omega

theorem firstLetPath {d b p e s xs tail n Γ c}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs false d b (.let_ p none e s :: xs) tail n Γ c)
    (full : 998 ≤ n) : BodyExpr.ValuePath rs c d b e none (n-1) := by
  obtain ⟨g,m,hc⟩ := here.checked
  cases here.path with
  | root entry body =>
    obtain ⟨a,graph,replay,_⟩ := selectedEntries hc selected entry.requested
    obtain ⟨_,_,first,_,_,_,_,enter,_⟩ := entry.block
    obtain ⟨_,_,second,_,_,_,_,again,_⟩ := replay.block
    cases Except.ok.inj (first.atEntry.symm.trans second.atEntry)
    cases Except.ok.inj (enter.symm.trans again)
    exact .root hc graph (.firstLet body)
  | @suffix _ _ _ stmt _ _ cost _ _ _ _ parent _ move =>
    have bound := suffixBound parent
    have positive : 1 ≤ cost := by
      simpa [move.cost] using BodyLimits.length_le_cost false [stmt]
    simp only [Bool.false_eq_true,↓reduceIte] at bound
    omega

/-- A first unannotated predicate binding is already an expression
root. The remaining sites use the child selected by the recorded conversion. -/
def OtherRhs (rs : RequestRoots st) : Prop :=
  ∀ {step d b p ann e s xs tail j Γ c w z v u σ},
    StmtReached rs step (if step then d+1 else d) b (.let_ p ann e s :: xs)
      tail (if step then j+2 else j+1) Γ c →
    BeforeRhs (p := p) step d b ann e w z →
    (Check.exprAt d e w).run z = .ok (v,u) →
    BodyExpr.Frame st z Γ c → TypeWrite.Survives c u e.sp →
    BodyLimits.Scanned 1000 (scanCx c) (rhsFuel j w) (.value e) →
    Front.lay st Front.layDepth v.ty = some σ →
    (step = true ∨ ann ≠ none ∨ j < 997) →
    ¬ BodyExpr.ValuePath rs c d z e w (rhsFuel j w) →
    RhsWork (rhsFuel j w) Γ c d z e w v u σ

theorem rhsChildren (selected : BodyLimits.roots st = .ok rs) (expr : Expressions rs)
    (other : OtherRhs rs) : RhsChildren rs .empty where
  term := by
    intro step d b p ann e s xs tail j Γ c w z v u here start run seen
    have frame := (checkedModes.expressionFrame selected here).transport start.preserves
    have slot := here.rhsSlot selected start run
    obtain ⟨visit,σ,layout,finish⟩ := rhsChecked (Φ := .empty) (Γ := Γ) run frame.recording slot seen
    rw [here.finalState] at layout
    refine ⟨σ,layout,finish ?_,(frame.transport (BodyExpr.exprPreserves run)).scope⟩
    by_cases path : BodyExpr.ValuePath rs c d z e w (rhsFuel j w)
    · exact ((expr.cases here).atVisit selected here.scan path frame run layout).1
    refine rhsValue ⟨here.frame.active,here.path.entryFresh⟩ here.path.unmet
      run frame slot visit layout (here.rhsTables selected start run) (here.rhsSlots selected start run)
      (Want.separated selected here start run)
      (other here start run frame slot visit layout ?_ path)
    cases step
    · by_cases annNone : ann = none
      · subst ann
        by_cases short : j < 997
        · exact .inr (.inr short)
        change Except.ok (none,b) = Except.ok (w,z) at start
        cases start
        exact False.elim (path (firstLetPath selected here (by simp; omega)))
      · exact .inr (.inl annNone)
    · exact .inl rfl

/-- The scanner supplies the read. The committed check at the
uncoerced scrutinee slot gives its exact type before the pattern. -/
theorem guardCases (selected : BodyLimits.roots st = .ok rs)
    (expr : Expressions rs) : GuardCases rs where
  recorded := by
    intro d b p e s xs tail n Γ c v u here run
    obtain ⟨_,raw,hit,_⟩ := here.matchRead selected
    have eq := GuardStorage.read (guardStorage selected) here run hit
    unfold Cx.checkTy at hit
    cases h : c.tyAtRec c.unit e.sp with
    | none => rw [h] at hit; contradiction
    | some t => rw [h] at hit; cases hit; rw [eq]
  pattern := by
    intro d b p e s xs tail n Γ c v u pat a missing m σ here run _ checked miss layout
    have same := missingState miss
    subst m
    obtain ⟨_,raw,hit,scan⟩ := here.matchRead selected
    rw [GuardStorage.read (guardStorage selected) here run hit] at scan
    have keep := (expr.cases here).stable (.guardLet here) run
    have after := (checkedModes.expressionFrame selected here).transport keep
    have frame : Frame u Γ c :=
      ⟨after.unit,after.owner,here.frame.active,after.recording,after.scope⟩
    rw [← here.finalState] at layout
    obtain ⟨r,matched,test,ready,owner,scope⟩ :=
      Guard.matching (Φ := .empty) (a := scanCx c) frame here.path.separate
        here.path.spare rfl rfl (constructorReads selected here run checked) checked miss layout scan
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

theorem pendingChildren (selected : BodyLimits.roots st = .ok rs)
    (forks : Branches.Forks rs S) (leaves : Branches.Leaves rs S) : PendingChildren rs S := by
  intro b e z n Γ c σ here pending layout
  exact Branches.tail (d := checkDepth-2) checkedModes selected forks leaves here pending layout

theorem remainder (selected : BodyLimits.roots st = .ok rs)
    (expr : Expressions rs) (rhs : RhsChildren rs .empty)
    (binding : ActionLetChildren rs (Alg.act .empty S))
    (step : PendingChildren rs S) :
    Remainder rs S where
  values _ _ _ := valueBindings selected rhs
  actions _ _ := actionLets selected rhs binding
  guards := guardCases selected expr
  step := by
    intro b e z n Γ c here pending
    exact here.translateTail (d := checkDepth-2) selected (fun _ layout => step here pending layout)

/-- Build both let obligations from the expression and call children.
Range and set literal counts use children at their actual translation depth. -/
theorem statementCases (selected : BodyLimits.roots st = .ok rs)
    (expr : Expressions rs) (rhs : OtherRhs rs) (choices : Picks.Expressions rs .empty)
    (observe : Picks.KeyChildren rs .empty) (calls : Invoke.Cases rs (Alg.act .empty S))
    (forks : Branches.Forks rs S) (leaves : Branches.Leaves rs S) : Remainder rs S :=
  remainder selected expr (rhsChildren selected expr rhs)
    (actionLetChildren selected (invocations selected calls) choices (Picks.observations observe))
    (pendingChildren selected forks leaves)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
