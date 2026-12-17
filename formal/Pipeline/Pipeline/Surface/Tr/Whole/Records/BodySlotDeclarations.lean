import Pipeline.Surface.Tr.Whole.Records.BodySlotModel
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {k : Focus} {u : Nat}

theorem Safe.modelHasInductive : Safe k (Check.modelHasInductive) := by
  unfold Check.modelHasInductive
  checker_slots

theorem Safe.declareTypeName a b (_b : Good k b) : Safe k (Check.declareTypeName a b) := by
  unfold Check.declareTypeName
  checker_slots

section
attribute [local instance] aliasAt exprAt settingAt

theorem Safe.givenType a : Safe k (Check.givenType a) := by
  unfold Check.givenType
  checker_slots

theorem Safe.givenConst a : Safe k (Check.givenConst a) := by
  unfold Check.givenConst
  checker_slots

theorem Safe.declareGeneric a b : Safe k (Check.declareGeneric a b) := by
  unfold Check.declareGeneric
  checker_slots

theorem Safe.declareTypes : Safe (k.home 0) (Check.declareTypes) := by
  unfold Check.declareTypes
  checker_slots

end

theorem Safe.checkGivens : Safe (k.home 0) (Check.checkGivens) := by
  unfold Check.checkGivens
  checker_slots

theorem Safe.declareSpecs : Safe (k.home 0) (Check.declareSpecs) := by
  unfold Check.declareSpecs
  checker_slots

theorem Safe.fields a (_a : Good k a) : Safe k (Check.fields a) := by
  unfold Check.fields
  checker_slots

theorem Safe.setKind a b : Safe k (Check.setKind a b) := by
  unfold Check.setKind
  checker_slots

theorem Safe.defineTypes : Safe (k.home 0) (Check.defineTypes) := by
  unfold Check.defineTypes
  checker_slots

section
attribute [local instance] exprAt

theorem Safe.declareConsts a : Safe (k.home 0) (Check.declareConsts a) := by
  unfold Check.declareConsts
  checker_slots

end

theorem Safe.defineConsts : Safe (k.home 0) (Check.defineConsts) := by
  unfold Check.defineConsts
  checker_slots

theorem Safe.builtinHead a : Safe k (Check.builtinHead a) := by
  unfold Check.builtinHead
  checker_slots

theorem Safe.monoImpl a : Safe k (Check.monoImpl a) := by
  unfold Check.monoImpl
  checker_slots

theorem Safe.fnItems : Safe (k.home u) (Check.fnItems) := by
  unfold Check.fnItems
  checker_slots

theorem Safe.callableKey a b c : Safe k (Check.callableKey a b c) := by
  unfold Check.callableKey
  checker_slots

attribute [local instance] Good.opaqueReturns in
theorem Safe.declareCallables : Safe (k.home 0) Check.declareCallables := by
  unfold Check.declareCallables
  checker_slots

theorem Safe.declareDerived : Safe (k.home 0) (Check.declareDerived) := by
  unfold Check.declareDerived
  checker_slots

theorem Safe.declarations (k : Focus) : Safe (k.home 0) BodyHistory.declarations := by
  unfold BodyHistory.declarations
  checker_slots

theorem Safe.model (k : Focus) : Safe (k.home 0) (Check.inUnit 0 (Check.lowerModel false)) := by
  checker_slots

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
