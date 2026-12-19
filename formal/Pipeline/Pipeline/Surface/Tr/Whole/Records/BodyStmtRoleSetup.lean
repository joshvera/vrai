import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleHeaders

/-! F0019, #440. Registration reserves names and signatures. Only type
definitions, callable signatures and constant definitions can check
expressions during declaration setup. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Registration
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory BodyHistory.Slots
open BodyExpr.Lexical (Keeps)

variable {c : Cx} {sp : Span} {s t : St}

section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

variable {base : St}
-- Before specs are installed, an earlier lookup can use only the files.
local notation "Same" => Keeps (fun z =>
  (z.patternRoles,z.specs) = (base.patternRoles,base.specs))

open Lean Elab Tactic in
local elab "keep_roles" : tactic => do
  let g ← getMainGoal
  BodyExpr.Lexical.preserveProof ((``site).getPrefix ++ `Registration ++ `SameRoles)
    (fun goal => goal.assumption) g
  replaceMainGoal []

theorem SameRoles.inUnit {α : Type} {u} {f : M α} (work : Same f) :
    Same (Check.inUnit u f) := by
  unfold Check.inUnit
  keep_roles

theorem SameRoles.unit : Same (Check.unit) := by
  unfold Check.unit
  keep_roles

theorem SameRoles.q a : Same (Check.q a) := by
  unfold Check.q
  keep_roles

theorem SameRoles.scopedPath a : Same (Check.scopedPath a) := by
  unfold Check.scopedPath
  keep_roles

theorem SameRoles.qualify a : Same (Check.qualify a) := by
  unfold Check.qualify
  keep_roles

theorem SameRoles.modelHasInductive : Same (Check.modelHasInductive) := by
  unfold Check.modelHasInductive
  keep_roles

theorem SameRoles.declareTypeName a b : Same (Check.declareTypeName a b) := by
  unfold Check.declareTypeName
  keep_roles

theorem SameRoles.pushType a : Same (Check.pushType a) := by
  unfold Check.pushType
  keep_roles

theorem SameRoles.givenType a : Same (Check.givenType a) := by
  unfold Check.givenType
  keep_roles

theorem SameRoles.givenConst a : Same (Check.givenConst a) := by
  unfold Check.givenConst
  keep_roles

theorem SameRoles.declareGeneric a b : Same (Check.declareGeneric a b) := by
  unfold Check.declareGeneric
  keep_roles

theorem SameRoles.declareTypes : Same (Check.declareTypes) := by
  unfold Check.declareTypes
  keep_roles

theorem SameRoles.declareConsts a : Same (Check.declareConsts a) := by
  unfold Check.declareConsts
  keep_roles

theorem givenState : Keeps (fun z => z = base) Check.checkGivens := by
  unfold Check.checkGivens
  keep_roles

theorem SameRoles.callableKey a b c : Same (Check.callableKey a b c) := by
  unfold Check.callableKey
  keep_roles

theorem SameRoles.declareDerived : Same (Check.declareDerived) := by
  unfold Check.declareDerived
  keep_roles

theorem SameRoles.declareSpecs : Keeps (fun z => z.patternRoles = base.patternRoles)
    Check.declareSpecs := by
  unfold Check.declareSpecs
  keep_roles

end

/-- The prefix before any range bound or signature can be visited. -/
theorem reserved {a b}
    (types : Check.declareTypes.run s = .ok ((),a))
    (consts : (Check.declareConsts false).run a = .ok ((),b))
    (givens : Check.checkGivens.run b = .ok ((),t)) : Interval c sp s t :=
  .seq (unchanged types (congrArg Prod.fst (SameRoles.declareTypes rfl types)))
    (.seq (unchanged consts (congrArg Prod.fst (SameRoles.declareConsts false rfl consts)))
      (unchanged givens (congrArg St.patternRoles (givenState rfl givens))))

/-- Derived fields and specs are installed between signatures and values. -/
theorem installed {a} (derived : Check.declareDerived.run s = .ok ((),a))
    (specs : Check.declareSpecs.run a = .ok ((),t)) : Interval c sp s t :=
  .seq (unchanged derived (congrArg Prod.fst (SameRoles.declareDerived rfl derived)))
    (unchanged specs (SameRoles.declareSpecs rfl specs))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Registration
