import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleSpec

/-! F0019, #440. A refinement reads the spec's behavior and fairness
in its home unit. Registration and the map check use the caller's unit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp : Span} {j : Nat}

-- Model metadata and type allocation leave the recording and source
-- fields untouched. Keep the successful modification in the interval.
scoped macro "stmt_preserve_metadata" : tactic => `(tactic| (
  intro b x z run live
  refine ⟨?_,unchanged run ?_⟩
  · cases run
    refine ⟨⟨live.1.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,live.1.mode⟩,?_⟩
    intro pos tables
    have q := live.2 pos tables
    exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩
  · cases run
    rfl))

theorem behavior {settings : Slots.Entries} (tables : Tables (site c sp) c.st)
    (src : Good ((site c sp).home j) settings) (owner name) :
    Walk c sp j (Check.behavior settings owner name) :=
  Walk.lift (Pass.Safe.behavior _ _ _) ((modelChecks tables j).behavior src owner name)

open BodyHistory.Pass in
theorem refinement (tables : Tables (site c sp) c.st) (r : _root_.Surface.Refinement) (ty) :
    Walk c sp j (Check.refinement r ty) := by
  refine ⟨Pass.Safe.refinement _ _,?_⟩
  intro s x t run nd reg live
  unfold Check.refinement at run
  obtain ⟨⟨item,u⟩,_,find,tail⟩ := bindRun run
  obtain ⟨rfl,src⟩ := findSpec tables live find
  obtain ⟨settings,_,read,rest⟩ := bindRun tail
  obtain ⟨rfl,values⟩ := specSettings src read
  refine Walk.steps ?_ rest nd reg live
  apply Walk.bind (Walk.inUnit (behavior tables values "spec" item.name))
  rintro ⟨ik,nk,high⟩
  apply Walk.read (by checker_effect)
  intro current _
  split
  case' isTrue =>
    apply Walk.bind (Walk.qualify r.map)
    intro key
    apply Walk.bind
    · apply Walk.lift (by checker_effect)
      stmt_preserve_metadata
    intro _
  all_goals
    apply Walk.bind (Walk.inUnit (countedFairness tables values high))
    intro nf
    apply Walk.read (by checker_effect)
    intro last _
    apply Walk.bind (Walk.qualify r.map)
    intro key
    dsimp only
    split
    case' h_1 =>
      split
      · exact Walk.ret _
    all_goals
      apply Walk.impossible
      intro _ _ _ run
      obtain ⟨_,_,_,bad⟩ := bindRun run
      contradiction

theorem refinements (tables : Tables (site c sp) c.st) (rs ty info) :
    Walk c sp j (BodyRecords.refinementLoop rs ty info) := by
  unfold BodyRecords.refinementLoop
  apply Walk.loop
  intro r _ acc
  apply Walk.bind (refinement tables r ty)
  rintro ⟨props,steps⟩
  exact Walk.ret _

open BodyHistory.Pass in
theorem finish (tables : Tables (site c sp) c.st) (rs ty info)
    (settings : Slots.Entries) (noSt) :
    Walk c sp j (do
      let out ← BodyRecords.refinementLoop rs ty info
      if let some v := settings.lookup "expect" then
        let x ← Check.expectSetting v out noSt
        modify fun s => { s with expect := x }
      pure out) := by
  apply Walk.bind (refinements tables rs ty info)
  intro out
  split
  · apply Walk.bind (Walk.lift (Pass.Safe.expectSetting _ _ _)
      (atSite (BodyExpr.Ordinary.modelExpectation _ _ _)))
    intro x
    apply Walk.bind
    · apply Walk.lift (by checker_effect)
      stmt_preserve_metadata
    intro _
    exact Walk.ret _
  · exact Walk.ret _

theorem suffix {settings : Slots.Entries} {choice : BodyRecords.SpecChoice}
    (tables : Tables (site c sp) c.st)
    (src : Good ((site c sp).home j) settings)
    (selected : Good ((site c sp).home j) choice) (rs ty noSt info) :
    Walk c sp j (BodyRecords.modelSuffix settings choice rs ty noSt info) := by
  unfold BodyRecords.modelSuffix
  dsimp only
  split
  case' h_1 v found =>
    apply Walk.bind (properties tables (Good.lookup src v found) ty info)
    intro next
  all_goals
    split
    · rename_i ss unit item
      have values : Good ((site c sp).home unit) ss := selected.unsome.1
      apply Walk.bind (Walk.inUnit (fairnessList tables values ty))
      intro _
      exact finish tables rs ty _ settings noSt
    · apply Walk.bind (fairnessLoop tables src ty)
      intro _
      exact finish tables rs ty _ settings noSt

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
