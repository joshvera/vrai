import Pipeline.Surface.Tr.Whole.Records.BodyStmtTagStep

/-! F0019, #440. Thread constructor names from the empty input table through
both drains of pending instances and model lowering. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
open _root_.Surface
open _root_.Surface.Check (M)
open BodyExpr.Lexical (Keeps)

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

theorem Safe.pushType {row} (valid : Kind row.kind) :
    Keeps Valid (Check.pushType row) := by
  intro s pre v t run
  cases run
  exact pre.push (row := row) valid rfl

tag_leaf modelHasInductive
tag_leaf declareTypeName a b
tag_leaf givenType a
tag_leaf givenConst a
tag_leaf declareGeneric a b

/- Reservations are empty structs, empty variants or atom rows. -/
open Lean Elab Tactic in
local elab "tag_reserve" : tactic => do
  let g ← getMainGoal
  BodyExpr.Lexical.preserveProof ((``Valid).getPrefix ++ `Safe) (fun goal => do
    if (← observing? goal.assumption).isSome then return
    if (← observing? (goal.applyConst ``True.intro)).isSome then return
    let [] ← goal.applyConst ``List.nodup_nil | throwError "unexpected reserved kind") g
  replaceMainGoal []

theorem Safe.declareTypes : Keeps Valid Check.declareTypes := by
  unfold Check.declareTypes
  tag_reserve

theorem Safe.stepBranch a b : Keeps Valid (Check.stepBranch a b) := (step _).stepBranchAt a b
theorem Safe.names a b : Keeps Valid (Check.names a b) := (step _).namesAt a b
theorem Safe.binders a b : Keeps Valid (Check.binders a b) := (step _).bindersAt a b
theorem Safe.constTy a b : Keeps Valid (Check.constTy a b) := (step _).constTyAt a b
theorem Safe.expr a b : Keeps Valid (Check.expr a b) := (step _).exprAt a b
theorem Safe.block a b : Keeps Valid (Check.block a b) := (step _).blockAt a b
theorem Safe.stepBlock a b : Keeps Valid (Check.stepBlock a b) := (step _).stepBlockAt a b
theorem Safe.instGeneric a b c : Keeps Valid (Check.instGeneric a b c) := (step _).instGenericAt a b c
theorem Safe.ensureMono a : Keeps Valid (Check.ensureMono a) := (step _).ensureMonoAt a

theorem Safe.collect {f : M Unit} (h : Keeps Valid f) : Keeps Valid (Check.collect f) := by
  unfold Check.collect; tag_effect

tag_leaf checkGivens
tag_leaf declareSpecs
tag_leaf declareConsts a
tag_leaf defineConsts
tag_leaf builtinHead a
tag_leaf monoImpl a
tag_leaf fnItems
tag_leaf callableKey a b c
tag_leaf declareCallables
tag_leaf declareDerived
tag_leaf resultParts a

theorem Safe.resultStmt a b : Keeps Valid (Check.resultStmt a b) := by
  have prev := step checkDepth
  unfold Check.resultStmt; tag_effect

tag_leaf resultBlock a b
tag_leaf fnBlock a b
tag_leaf defineCallable a b c
tag_leaf defineMono a
tag_leaf drainPending
tag_leaf defineCallables
tag_leaf firstError a
tag_leaf markRecursion

theorem Safe.stateFormulaAt n t sp : Keeps Valid (Check.stateFormulaAt n t sp) := by
  induction n generalizing t sp <;> tag_step

tag_leaf stateFormula a b

theorem Safe.historyPredicateAt n t sp : Keeps Valid (Check.historyPredicateAt n t sp) := by
  induction n generalizing t sp <;> tag_step

tag_leaf historyPredicate a b
tag_leaf branchingOp a b c
tag_leaf captures a
tag_leaf liftFn a b c d e
tag_leaf liftAction a b c

private theorem formulas (n : Nat) :
    (∀ e state d, Keeps Valid (Check.fairnessInAt n e state d)) ∧
    (∀ e state d around changes, Keeps Valid (Check.temporalAt n e state d around changes)) ∧
    (∀ e state d, Keeps Valid (Check.fairAt n e state d)) := by
  induction n with
  | zero => refine ⟨?_,?_,?_⟩ <;> intros <;> tag_step
  | succ n ih =>
    obtain ⟨fairness,temporal,fair⟩ := ih
    refine ⟨?_,?_,?_⟩ <;> intros <;> tag_step

theorem Safe.fairnessIn a b c : Keeps Valid (Check.fairnessIn a b c) := (formulas _).1 a b c
theorem Safe.temporal a b c d e : Keeps Valid (Check.temporal a b c d e) :=
  (formulas _).2.1 a b c d e
theorem Safe.fair a b c : Keeps Valid (Check.fair a b c) := (formulas _).2.2 a b c

tag_leaf callable a b
tag_leaf findSpec a
tag_leaf specSettings a b
tag_leaf behavior a b c
tag_leaf reached a
tag_leaf actionsOf a b c d e
tag_leaf expectSetting a b c
tag_leaf refinement a b
theorem Safe.noStates a b : Keeps Valid (Check.noStates a b) := by
  unfold Check.noStates
  tag_reserve

tag_leaf lowerModel experimental
tag_leaf run experimental

/-- Recorded input starts with no rows. Final effects metadata keeps
the table produced by the successful checker, including pending jobs. -/
theorem checked {g model st} (ok : Check.checkModel g model true = .ok st) : Valid st := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory ok
  have init : Valid w.source := by
    rw [BodyHistory.recordingStartOfStable (w := w) (BodyHistory.resolvedInputStability w)]
    intro i row hit
    change (#[] : Array Check.TypeDef)[i]? = some row at hit
    simp at hit
  rw [w.output]
  change Valid w.final
  exact Safe.run false init w.run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
