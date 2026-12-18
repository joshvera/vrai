import Pipeline.Surface.Tr.Whole.Records.CheckerIndexDecl
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {k : Extent}

theorem Safe.stateFormulaAt n t sp : Safe k (Check.stateFormulaAt n t sp) := by
  induction n generalizing t k <;> rw [Check.stateFormulaAt.eq_def] <;> dsimp only <;> checker_index

theorem Safe.historyPredicateAt n t sp : Safe k (Check.historyPredicateAt n t sp) := by
  induction n generalizing t k <;> rw [Check.historyPredicateAt.eq_def] <;> dsimp only <;> checker_index

theorem Safe.stateFormula a b : Safe k (Check.stateFormula a b) := by
  unfold Check.stateFormula
  checker_index

theorem Safe.historyPredicate a b : Safe k (Check.historyPredicate a b) := by
  unfold Check.historyPredicate
  checker_index

theorem Safe.branchingOp a b c : Safe k (Check.branchingOp a b c) := by
  unfold Check.branchingOp
  checker_index

theorem Safe.captures a : Safe k (Check.captures a) := by
  unfold Check.captures
  checker_index

theorem Safe.liftFn a b c d e (_c : Good k c) (_d : Good k d) : Safe k (Check.liftFn a b c d e) := by
  unfold Check.liftFn
  checker_index

theorem Safe.liftAction a b c (_c : Good k c) : Safe k (Check.liftAction a b c) := by
  unfold Check.liftAction
  checker_index

structure Formula (n : Nat) : Prop where
  fairnessInAt : ∀ {k} a b c, Good k b → Safe k (Check.fairnessInAt n a b c)
  temporalAt : ∀ {k} a b c d e, Good k b → Safe k (Check.temporalAt n a b c d e)
  fairAt : ∀ {k} a b c, Good k b → Safe k (Check.fairAt n a b c)

private theorem advance_fairnessInAt {n} (_ih : Formula n) a b c (_b : Good k b) : Safe k (Check.fairnessInAt (n+1) a b c) := by
  rw [Check.fairnessInAt.eq_def]
  dsimp only
  checker_index

private theorem advance_temporalAt {n} (_ih : Formula n) a b c d e (_b : Good k b) : Safe k (Check.temporalAt (n+1) a b c d e) := by
  rw [Check.temporalAt.eq_def]
  dsimp only
  checker_index

private theorem advance_fairAt {n} (_ih : Formula n) a b c (_b : Good k b) : Safe k (Check.fairAt (n+1) a b c) := by
  rw [Check.fairAt.eq_def]
  dsimp only
  checker_index

private theorem formula (n : Nat) : Formula n := by
  induction n with
  | zero => constructor <;> intros <;> first
      | (rw [Check.fairnessInAt.eq_def]; dsimp only; checker_index)
      | (rw [Check.temporalAt.eq_def]; dsimp only; checker_index)
      | (rw [Check.fairAt.eq_def]; dsimp only; checker_index)
  | succ n ih => exact ⟨advance_fairnessInAt ih,advance_temporalAt ih,advance_fairAt ih⟩

theorem Safe.fairnessIn a b c (_b : Good k b) : Safe k (Check.fairnessIn a b c) :=
  (formula checkDepth).fairnessInAt a b c _b

theorem Safe.temporal a b c d e (_b : Good k b) : Safe k (Check.temporal a b c d e) :=
  (formula checkDepth).temporalAt a b c d e _b

theorem Safe.fair a b c (_b : Good k b) : Safe k (Check.fair a b c) :=
  (formula checkDepth).fairAt a b c _b

theorem Safe.callable a b : Safe k (Check.callable a b) := by
  unfold Check.callable
  checker_index

theorem Safe.findSpec a : Safe k (Check.findSpec a) := by
  unfold Check.findSpec
  checker_index

theorem Safe.specSettings a b : Safe k (Check.specSettings a b) := by
  unfold Check.specSettings
  checker_index

theorem Safe.behavior a b c : Safe k (Check.behavior a b c) := by
  unfold Check.behavior
  checker_index

theorem Safe.reached a : Safe k (Check.reached a) := by
  unfold Check.reached
  checker_index

theorem Safe.actionsOf a b c d e (_d : Good k d) : Safe k (Check.actionsOf a b c d e) := by
  unfold Check.actionsOf
  checker_index

theorem Safe.expectSetting a b c : Safe k (Check.expectSetting a b c) := by
  unfold Check.expectSetting
  checker_index

theorem Safe.refinement a b (_b : Good k b) : Safe k (Check.refinement a b) := by
  unfold Check.refinement
  checker_index

theorem Safe.noStates a b : Safe k (Check.noStates a b) := by
  unfold Check.noStates
  simp only [pure_bind]
  checker_index

theorem Safe.lowerModel a : Safe k (Check.lowerModel a) := by
  unfold Check.lowerModel
  checker_index

theorem recordingInitial (st : St) :
    State (extent (BodyEntry.recordingStart st)) (BodyEntry.recordingStart st) := by
  constructor
  case getters => simp [GetterIndex,Pass.Getters,BodyEntry.recordingStart]
  all_goals first
    | rfl
    | exact Owned.quiet rfl rfl
    | exact Good.nil
    | exact Good.none
    | exact Good.fresh
    | exact Good.toArray Good.nil
    | (intro k; simp only [BodyEntry.recordingStart,Std.HashMap.get?_empty]; exact Good.none)
    | (intro k v hit; simp [BodyEntry.recordingStart] at hit)

/-- The index at the exact entry to ordinary header registration. -/
theorem registrationInput {s a b c d : St}
    (types : Check.declareTypes.run (BodyEntry.recordingStart s) = .ok ((),a))
    (consts : (Check.declareConsts false).run a = .ok ((),b))
    (givens : Check.checkGivens.run b = .ok ((),c))
    (defs : Check.defineTypes.run c = .ok ((),d)) : State (extent d) d := by
  obtain ⟨_,ia,_⟩ := Safe.declareTypes (Extent.refl _) (recordingInitial s) types
  obtain ⟨_,ib,_⟩ := Safe.declareConsts _ (Extent.refl _) ia consts
  obtain ⟨_,ic,_⟩ := Safe.checkGivens (Extent.refl _) ib givens
  have owners : Pass.Owners (BodyEntry.recordingStart s) :=
    ⟨rfl,by intro name i hit; simp [BodyEntry.recordingStart] at hit⟩
  exact definitionIndices
    (Pass.definitionFills defs (Pass.beforeDefinition owners types consts givens)).2 ic

/-- The registration environment comes from this recording's type
definitions. No bound or header is recovered from a second body run. -/

theorem registrationEnv {s a b c d : St}
    (types : Check.declareTypes.run (BodyEntry.recordingStart s) = .ok ((),a))
    (consts : (Check.declareConsts false).run a = .ok ((),b))
    (givens : Check.checkGivens.run b = .ok ((),c))
    (defs : Check.defineTypes.run c = .ok ((),d)) : HeaderEnv d := by
  have init := Pass.Safe.declareTypes _ (.refl _) types
  have front := (Pass.Safe.checkGivens.progress givens).trans (Pass.Safe.defineTypes _ (.refl _) defs)
  have same := ((init.toEffect.trans (Pass.installConstants consts).1).trans front.toEffect).input
  refine ⟨d,?_,.refl _⟩
  rw [show BodyEntry.recordingStart d = BodyEntry.recordingStart s from sameInput same]
  unfold beforeHeaders
  rw [StateT.run_bind,types,okBind,StateT.run_bind,consts,okBind,StateT.run_bind,givens,okBind]
  exact defs

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
