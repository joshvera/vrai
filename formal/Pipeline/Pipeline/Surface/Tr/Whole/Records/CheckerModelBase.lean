import Pipeline.Surface.Tr.Whole.Records.CheckerExpr

/-! Apply the checker effect rules to both kinds of visits, the
temporal checker, model references and the non-callable setup passes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem Safe.modelHasInductive : Safe (Check.modelHasInductive) := by
  unfold Check.modelHasInductive
  checker_effect

theorem Safe.declareTypeName a b : ∀ r, From false r (Check.declareTypeName a b) := by
  unfold Check.declareTypeName
  checker_effect

theorem Safe.pushType a : Safe (Check.pushType a) := by
  intro b r s pre v t h
  cases h
  apply pre.trans
  refine ⟨.same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl,rfl,.same rfl rfl,id,
    (fun _ => ⟨rfl,rfl,rfl,rfl,?_,?_,fun _ _ => rfl,fun _ _ h => h⟩),.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl,fun _ => .same rfl⟩
  · simp
  · intro i h
    exact (Array.getElem?_push_lt h).trans (Array.getElem?_eq_getElem h).symm

theorem Safe.givenType a : Safe (Check.givenType a) := by
  unfold Check.givenType
  checker_effect

theorem Safe.givenConst a : Safe (Check.givenConst a) := by
  unfold Check.givenConst
  checker_effect

theorem Safe.declareGeneric a b : Safe (Check.declareGeneric a b) := by
  unfold Check.declareGeneric
  checker_effect

theorem Safe.declareTypes : ∀ r, From false r (Check.declareTypes) := by
  unfold Check.declareTypes
  checker_effect

theorem Safe.checkGivens : Safe (Check.checkGivens) := by
  unfold Check.checkGivens
  checker_effect

theorem Safe.declareSpecs : Safe (Check.declareSpecs) := by
  unfold Check.declareSpecs
  checker_effect

theorem Safe.fields a : Safe (Check.fields a) := by
  unfold Check.fields
  checker_effect

theorem Safe.setKind a b : ∀ r, From false r (Check.setKind a b) := by
  unfold Check.setKind
  checker_effect

theorem Safe.defineTypes : ∀ r, From false r (Check.defineTypes) := by
  unfold Check.defineTypes
  checker_effect

theorem Safe.defineConsts : Safe (Check.defineConsts) := by
  unfold Check.defineConsts
  checker_effect

theorem Safe.builtinHead a : Safe (Check.builtinHead a) := by
  unfold Check.builtinHead
  checker_effect

theorem Safe.monoImpl a : Safe (Check.monoImpl a) := by
  unfold Check.monoImpl
  checker_effect

theorem Safe.fnItems : Safe (Check.fnItems) := by
  unfold Check.fnItems
  checker_effect

theorem Safe.callableKey a b c : Safe (Check.callableKey a b c) := by
  unfold Check.callableKey
  checker_effect

theorem Safe.declareDerived : Safe (Check.declareDerived) := by
  intro b r
  unfold Check.declareDerived
  apply read
  intro start _
  apply seq _ (fun _ => ret)
  apply loop
  intro u _
  apply seq _ (fun _ => ret)
  apply underUnit
  apply seq (Safe.unit _ _)
  intro file
  apply seq _ (fun _ => ret)
  apply loop
  intro item _
  split
  case h_2 => exact ret
  split
  · exact ret
  apply read
  intro st _
  apply seq (Safe.q _ _ _)
  intro k
  split
  case h_2 => exact ret
  apply seq _ (fun _ => ret)
  apply loop
  intro d _
  dsimp only
  split
  · intro _ _ _ _ h; obtain ⟨_,_,bad,_⟩ := bindRun h; contradiction
  apply seq (Safe.callableKey _ _ _ _ _)
  intro key
  intro s pre v t run
  obtain ⟨_,_,query,check⟩ := bindRun run
  cases query
  split at check
  case h_2 => obtain ⟨_,_,bad,_⟩ := bindRun check; contradiction
  rename_i ps ty found
  cases check
  apply pre.trans
  refine ⟨.same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl,rfl,.same rfl rfl,id,
    (fun _ => .same rfl rfl rfl rfl rfl rfl rfl),.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl,
    ⟨List.subset_append_left _ _,?_⟩,.same rfl rfl rfl,fun _ => .same rfl⟩
  intro _ known o n k t mem
  rcases List.mem_append.mp mem with old | added
  · exact known old
  cases List.mem_singleton.mp added
  exact ⟨ps,found⟩

theorem Safe.resultParts a : Safe (Check.resultParts a) := by
  unfold Check.resultParts
  checker_effect

theorem Safe.fnBlock a b : Safe (Check.fnBlock a b) := by
  have step := Pass.step checkDepth
  unfold Check.fnBlock Check.resultBlock Check.resultStmt
  checker_effect

theorem Safe.defineCallable a b c : Safe (Check.defineCallable a b c) := by
  unfold Check.defineCallable
  checker_effect

theorem Safe.defineMono a : Safe (Check.defineMono a) := by
  unfold Check.defineMono
  checker_effect

theorem Safe.job (j : Job) : Safe j.check := by
  cases j with
  | ordinary u h => obtain ⟨o,i,f⟩ := h; unfold Job.check; checker_effect
  | instanceOf mb => unfold Job.check; checker_effect

theorem Safe.stateFormulaAt n t sp : Safe (Check.stateFormulaAt n t sp) := by
  induction n generalizing t <;> rw [Check.stateFormulaAt.eq_def] <;> dsimp only <;> checker_effect

theorem Safe.historyPredicateAt n t sp : Safe (Check.historyPredicateAt n t sp) := by
  induction n generalizing t <;> rw [Check.historyPredicateAt.eq_def] <;> dsimp only <;> checker_effect

theorem Safe.stateFormula a b : Safe (Check.stateFormula a b) := by
  unfold Check.stateFormula
  checker_effect

theorem Safe.historyPredicate a b : Safe (Check.historyPredicate a b) := by
  unfold Check.historyPredicate
  checker_effect

theorem Safe.branchingOp a b c : Safe (Check.branchingOp a b c) := by
  unfold Check.branchingOp
  checker_effect

theorem Safe.captures a : Safe (Check.captures a) := by
  unfold Check.captures
  checker_effect

theorem Safe.liftFn a b c d e : Safe (Check.liftFn a b c d e) := by
  unfold Check.liftFn
  checker_effect

theorem Safe.liftAction a b c : Safe (Check.liftAction a b c) := by
  unfold Check.liftAction
  checker_effect

structure Formula (n : Nat) : Prop where
  fairnessInAt : ∀ a b c, Safe (Check.fairnessInAt n a b c)
  temporalAt : ∀ a b c d e, Safe (Check.temporalAt n a b c d e)
  fairAt : ∀ a b c, Safe (Check.fairAt n a b c)

private theorem advance_fairnessInAt {n} (_ih : Formula n) a b c : Safe (Check.fairnessInAt (n+1) a b c) := by
  rw [Check.fairnessInAt.eq_def]
  dsimp only
  checker_effect

private theorem advance_temporalAt {n} (_ih : Formula n) a b c d e : Safe (Check.temporalAt (n+1) a b c d e) := by
  rw [Check.temporalAt.eq_def]
  dsimp only
  checker_effect

private theorem advance_fairAt {n} (_ih : Formula n) a b c : Safe (Check.fairAt (n+1) a b c) := by
  rw [Check.fairAt.eq_def]
  dsimp only
  checker_effect

private theorem formula (n : Nat) : Formula n := by
  induction n with
  | zero => constructor <;> intros <;> first
      | (rw [Check.fairnessInAt.eq_def]; dsimp only; checker_effect)
      | (rw [Check.temporalAt.eq_def]; dsimp only; checker_effect)
      | (rw [Check.fairAt.eq_def]; dsimp only; checker_effect)
  | succ n ih => exact ⟨advance_fairnessInAt ih,advance_temporalAt ih,advance_fairAt ih⟩

theorem Safe.fairnessIn a b c : Safe (Check.fairnessIn a b c) :=
  (formula checkDepth).fairnessInAt a b c

theorem Safe.temporal a b c d e : Safe (Check.temporal a b c d e) :=
  (formula checkDepth).temporalAt a b c d e

theorem Safe.fair a b c : Safe (Check.fair a b c) :=
  (formula checkDepth).fairAt a b c

theorem Safe.callable a b : Safe (Check.callable a b) := by
  unfold Check.callable
  checker_effect

theorem Safe.findSpec a : Safe (Check.findSpec a) := by
  unfold Check.findSpec
  checker_effect

theorem Safe.specSettings a b : Safe (Check.specSettings a b) := by
  unfold Check.specSettings
  checker_effect

theorem Safe.behavior a b c : Safe (Check.behavior a b c) := by
  unfold Check.behavior
  checker_effect

theorem Safe.reached a : Safe (Check.reached a) := by
  unfold Check.reached
  checker_effect

theorem Safe.actionsOf a b c d e : Safe (Check.actionsOf a b c d e) := by
  unfold Check.actionsOf
  checker_effect

theorem Safe.expectSetting a b c : Safe (Check.expectSetting a b c) := by
  unfold Check.expectSetting
  checker_effect

theorem Safe.refinement a b : Safe (Check.refinement a b) := by
  unfold Check.refinement
  checker_effect

theorem Safe.noStates a b : Safe (Check.noStates a b) := by
  unfold Check.noStates
  checker_effect


end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
