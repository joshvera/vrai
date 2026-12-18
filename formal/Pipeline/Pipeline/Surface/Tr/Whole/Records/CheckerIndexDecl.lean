import Pipeline.Surface.Tr.Whole.Records.CheckerIndexHeaders
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {k : Extent}

theorem Safe.modelHasInductive : Safe k (Check.modelHasInductive) := by
  unfold Check.modelHasInductive
  checker_index

theorem Safe.declareTypeName a b (_b : Good k b) : Safe k (Check.declareTypeName a b) := by
  unfold Check.declareTypeName
  checker_index

theorem Safe.givenType a : Safe k (Check.givenType a) := by
  unfold Check.givenType
  checker_index

theorem Safe.givenConst a : Safe k (Check.givenConst a) := by
  unfold Check.givenConst
  checker_index

theorem Safe.declareGeneric a b : Safe k (Check.declareGeneric a b) := by
  unfold Check.declareGeneric
  checker_index

theorem Safe.declareTypes : Safe k (Check.declareTypes) := by
  unfold Check.declareTypes
  checker_index

theorem Safe.checkGivens : Safe k (Check.checkGivens) := by
  unfold Check.checkGivens
  checker_index

theorem Safe.declareSpecs : Safe k (Check.declareSpecs) := by
  unfold Check.declareSpecs
  checker_index

theorem Safe.fields a : Safe k (Check.fields a) := by
  unfold Check.fields
  checker_index

theorem Safe.setKind a b (_b : Good k b) : Safe k (Check.setKind a b) := by
  unfold Check.setKind
  apply modifyState
  intro s h hs
  exact ⟨by simp only [extent,Array.size_modify]; rfl,by checker_index⟩

theorem Safe.defineTypes : Safe k (Check.defineTypes) := by
  unfold Check.defineTypes
  checker_index

theorem Safe.declareConsts a : Safe k (Check.declareConsts a) := by
  unfold Check.declareConsts
  checker_index

theorem Safe.defineConsts : Safe k (Check.defineConsts) := by
  unfold Check.defineConsts
  checker_index

theorem Safe.builtinHead a : Safe k (Check.builtinHead a) := by
  unfold Check.builtinHead
  checker_index

theorem Safe.monoImpl a : Safe k (Check.monoImpl a) := by
  unfold Check.monoImpl
  checker_index

theorem Safe.fnItems : Safe k (Check.fnItems) := by
  unfold Check.fnItems
  checker_index

theorem Safe.callableKey a b c : Safe k (Check.callableKey a b c) := by
  unfold Check.callableKey
  checker_index

theorem Safe.declareCallables {s t : St} (env : HeaderEnv s) (valid : State (extent s) s)
    (run : Check.declareCallables.run s = .ok ((),t)) :
    extent s ≤ extent t ∧ State (extent t) t := by
  have interval := ordinaryHeaders env valid run
  exact ⟨interval.growth,interval.valid⟩

theorem Safe.declareDerived : Safe k (Check.declareDerived) := by
  unfold Check.declareDerived
  apply read
  intro start _ _
  apply seq _ (by checker_index)
  apply loop (by checker_index) (by checker_index)
  intro u _ _ _ _ _
  apply seq _ (by checker_index)
  apply Safe.inUnit
  intro _ _
  apply seq Safe.unit
  intro file _ _ _
  apply seq _ (by checker_index)
  apply loop (by checker_index) (by checker_index)
  intro item _ _ _ _ _
  split
  case h_2 => checker_index
  split
  · checker_index
  apply read
  intro st _ _
  apply seq (Safe.q _)
  intro k _ _ _
  split
  case h_2 => checker_index
  apply seq _ (by checker_index)
  apply loop (by checker_index) (by checker_index)
  intro d _ _ _ _ _
  dsimp only
  split
  · intro _ _ _ _ _ h; obtain ⟨_,_,bad,_⟩ := bindRun h; contradiction
  apply seq (Safe.callableKey _ _ _)
  intro key _ _ _
  -- The signature read and the row insertion use exactly the same state.
  intro s le valid v t run
  obtain ⟨_,_,query,check⟩ := bindRun run
  cases query
  split at check
  case h_2 => obtain ⟨_,_,bad,_⟩ := bindRun check; contradiction
  rename_i ps ty found
  cases check
  refine ⟨le,?_,by checker_index⟩
  apply Indexed.mk
  all_goals first | exact GetterIndex.append valid.getters found | checker_index

theorem Safe.resultParts a : Safe k (Check.resultParts a) := by
  unfold Check.resultParts
  checker_index

theorem Safe.fnBlock a b (_b : Good k b) : Safe k (Check.fnBlock a b) := by
  have step := Index.step checkDepth
  unfold Check.fnBlock Check.resultBlock Check.resultStmt
  checker_index

theorem Safe.defineMono a (_a : Good k a) : Safe k (Check.defineMono a) := by
  unfold Check.defineMono
  checker_index

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
