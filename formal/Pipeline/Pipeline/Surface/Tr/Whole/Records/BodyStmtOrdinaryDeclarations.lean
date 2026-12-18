import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryModel

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open BodyHistory (bindRun bindResult okBind)
open BodyHistory.Slots (Mode)
open _root_.Surface.Check (St M)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {k : Focus} {u : Nat}

theorem Safe.modelHasInductive : Safe k (Check.modelHasInductive) := by
  unfold Check.modelHasInductive
  ordinary_writes

theorem Safe.declareTypeName a b (_b : Good k b) : Safe k (Check.declareTypeName a b) := by
  unfold Check.declareTypeName
  ordinary_writes

section
attribute [local instance] aliasAt exprAt settingAt

theorem Safe.givenType a : Safe k (Check.givenType a) := by
  unfold Check.givenType
  ordinary_writes

theorem Safe.givenConst a : Safe k (Check.givenConst a) := by
  unfold Check.givenConst
  ordinary_writes

theorem Safe.declareGeneric a b : Safe k (Check.declareGeneric a b) := by
  unfold Check.declareGeneric
  ordinary_writes

theorem Safe.declareTypes : Safe (k.home 0) (Check.declareTypes) := by
  unfold Check.declareTypes
  ordinary_writes

end

theorem Safe.checkGivens : Safe (k.home 0) (Check.checkGivens) := by
  unfold Check.checkGivens
  ordinary_writes

theorem Safe.declareSpecs : Safe (k.home 0) (Check.declareSpecs) := by
  unfold Check.declareSpecs
  ordinary_writes

theorem Safe.fields a (_a : Good k a) : Safe k (Check.fields a) := by
  unfold Check.fields
  ordinary_writes

theorem Safe.setKind a b : Safe k (Check.setKind a b) := by
  unfold Check.setKind
  ordinary_writes

theorem Safe.defineTypes : Safe (k.home 0) (Check.defineTypes) := by
  unfold Check.defineTypes
  ordinary_writes

section
attribute [local instance] exprAt

theorem Safe.declareConsts a : Safe (k.home 0) (Check.declareConsts a) := by
  unfold Check.declareConsts
  ordinary_writes

end

theorem Safe.defineConsts : Safe (k.home 0) (Check.defineConsts) := by
  unfold Check.defineConsts
  ordinary_writes

theorem Safe.builtinHead a : Safe k (Check.builtinHead a) := by
  unfold Check.builtinHead
  ordinary_writes

theorem Safe.monoImpl a : Safe k (Check.monoImpl a) := by
  unfold Check.monoImpl
  ordinary_writes

theorem Safe.fnItems : Safe (k.home u) (Check.fnItems) := by
  unfold Check.fnItems
  ordinary_writes

theorem Safe.callableKey a b c : Safe k (Check.callableKey a b c) := by
  unfold Check.callableKey
  ordinary_writes

attribute [local instance] Good.opaqueReturns in
theorem Safe.declareCallables : Safe (k.home 0) Check.declareCallables := by
  unfold Check.declareCallables
  ordinary_writes

theorem Safe.declareDerived : Safe (k.home 0) (Check.declareDerived) := by
  unfold Check.declareDerived
  ordinary_writes

theorem Safe.declarations (k : Focus) : Safe (k.home 0) BodyHistory.declarations := by
  unfold BodyHistory.declarations
  ordinary_writes

theorem Safe.model (k : Focus) : Safe (k.home 0) (Check.inUnit 0 (Check.lowerModel false)) := by
  ordinary_writes

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
