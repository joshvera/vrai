import Pipeline.Surface.Tr.Whole.Records.BodySlotNodes
import Pipeline.Surface.Tr.Whole.Records.BodySlotStmt
import Pipeline.Surface.Tr.Whole.Records.BodySlotExpr
import Pipeline.Surface.Tr.Whole.Records.BodySlotGeneric

/-! Disjoint expressions preserve a selected recording at every checker depth. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem step (n : Nat) : Step n := by
  induction n with
  | zero =>
    constructor
    · intros; rw [Check.tyAt.eq_1]; checker_slots
    · intros; rw [Check.namedTypeAt.eq_1]; checker_slots
    · intros; rw [Check.bareAliasStepAt.eq_1]; checker_slots
    · intros; rw [Check.typeNamedAt.eq_1]; checker_slots
    · intros; rw [Check.boundConstAt.eq_1]; checker_slots
    · intros; rw [Check.constTyAt.eq_1]; checker_slots
    · intros; rw [Check.exprAt.eq_1]; checker_slots
    · intros; rw [Check.exprInnerAt.eq_1]; checker_slots
    · intros; rw [Check.exprBodyAt.eq_1]; checker_slots
    · intros; rw [Check.sameTypeAt.eq_1]; checker_slots
    · intros; rw [Check.pathExprAt.eq_1]; checker_slots
    · intros; rw [Check.resolveCtorAt.eq_1]; checker_slots
    · intros; rw [Check.structExprAt.eq_1]; checker_slots
    · intros; rw [Check.callArgsAt.eq_1]; checker_slots
    · intros; rw [Check.callExprAt.eq_1]; checker_slots
    · intros; rw [Check.defKey?At.eq_1]; checker_slots
    · intros; rw [Check.methodExprAt.eq_1]; checker_slots
    · intros; rw [Check.binaryAt.eq_1]; checker_slots
    · intros; rw [Check.defaultBinaryAt.eq_1]; checker_slots
    · intros; rw [Check.typedChainAt.eq_1]; checker_slots
    · intros; rw [Check.binaryValuesAt.eq_1]; checker_slots
    · intros; rw [Check.pairAt.eq_1]; checker_slots
    · intros; rw [Check.pairRhsAt.eq_1]; checker_slots
    · intros; rw [Check.ifExprAt.eq_1]; checker_slots
    · intros; rw [Check.blockAt.eq_1]; checker_slots
    · intros; rw [Check.letPatternAt.eq_1]; checker_slots
    · intros; rw [Check.domainWantAt.eq_1]; checker_slots
    · intros; rw [Check.valueDomainAt.eq_1]; checker_slots
    · intros; rw [Check.bindersAt.eq_1]; checker_slots
    · intros; rw [Check.namesAt.eq_1]; checker_slots
    · intros; rw [Check.mapOfAt.eq_1]; checker_slots
    · intros; rw [Check.patternAt.eq_1]; checker_slots
    · intros; rw [Check.actionCallAt.eq_1]; checker_slots
    · intros; rw [Check.stepBlockAt.eq_1]; checker_slots
    · intros; rw [Check.stepStmtAt.eq_1]; checker_slots
    · intros; rw [Check.stepBranchAt.eq_1]; checker_slots
    · intros; rw [Check.stepAt.eq_1]; checker_slots
    · intros; rw [Check.instGenericAt.eq_1]; checker_slots
    · intros; rw [Check.instTysAt.eq_1]; checker_slots
    · intros; rw [Check.matchPatAt.eq_1]; checker_slots
    · intros; rw [Check.declareMonoAt.eq_1]; checker_slots
    · intros; rw [Check.stampImplAt.eq_1]; checker_slots
    · intros; rw [Check.ensureMonoAt.eq_1]; checker_slots
    · intros; rw [Check.pureMethodAt.eq_1]; checker_slots
    · intros; rw [Check.selfCallAt.eq_1]; checker_slots
  | succ n prev =>
    exact ⟨advance_tyAt prev,
      advance_namedTypeAt prev,
      advance_bareAliasStepAt prev,
      advance_typeNamedAt prev,
      advance_boundConstAt prev,
      advance_constTyAt prev,
      advance_exprAt prev,
      advance_exprInnerAt prev,
      advance_exprBodyAt prev,
      advance_sameTypeAt prev,
      advance_pathExprAt prev,
      advance_resolveCtorAt prev,
      advance_structExprAt prev,
      advance_callArgsAt prev,
      advance_callExprAt prev,
      advance_defKey?At prev,
      advance_methodExprAt prev,
      advance_binaryAt prev,
      advance_defaultBinaryAt prev,
      advance_typedChainAt prev,
      advance_binaryValuesAt prev,
      advance_pairAt prev,
      advance_pairRhsAt prev,
      advance_ifExprAt prev,
      advance_blockAt prev,
      advance_letPatternAt prev,
      advance_domainWantAt prev,
      advance_valueDomainAt prev,
      advance_bindersAt prev,
      advance_namesAt prev,
      advance_mapOfAt prev,
      advance_patternAt prev,
      advance_actionCallAt prev,
      advance_stepBlockAt prev,
      advance_stepStmtAt prev,
      advance_stepBranchAt prev,
      advance_stepAt prev,
      advance_instGenericAt prev,
      advance_instTysAt prev,
      advance_matchPatAt prev,
      advance_declareMonoAt prev,
      advance_stampImplAt prev,
      advance_ensureMonoAt prev,
      advance_pureMethodAt prev,
      advance_selfCallAt prev⟩

variable {ρ : SlotRole}
variable {k : FocusFor ρ}

theorem Safe.ty a (_a : Good k a) :
    Safe k (Check.ty a) :=
  (step checkDepth).tyAt a _a

theorem Safe.namedType a :
    Safe k (Check.namedType a) :=
  (step checkDepth).namedTypeAt a

theorem Safe.constTy a b :
    Safe k (Check.constTy a b) :=
  (step checkDepth).constTyAt a b

theorem Safe.expr a b (_a : Good k a) :
    Safe k (Check.expr a b) :=
  (step checkDepth).exprAt a b _a

theorem Safe.block a b (_a : Good k a) :
    Safe k (Check.block a b) :=
  (step checkDepth).blockAt a b _a

theorem Safe.fnBlock a b (_a : Good k a) : Safe k (Check.fnBlock a b) := by
  have h := step checkDepth
  unfold Check.fnBlock Check.resultBlock Check.resultStmt
  checker_slots

theorem Safe.names a b (_a : Good k a) :
    Safe k (Check.names a b) :=
  (step checkDepth).namesAt a b _a

theorem Safe.stepBlock a b (_a : Good k a) :
    Safe k (Check.stepBlock a b) :=
  (step checkDepth).stepBlockAt a b _a

theorem Safe.stepBranch a b (_a : Good k a) :
    Safe k (Check.stepBranch a b) :=
  (step checkDepth).stepBranchAt a b _a

theorem Safe.instGeneric a b c (_b : Good k b) :
    Safe k (Check.instGeneric a b c) :=
  (step checkDepth).instGenericAt a b c _b

theorem Safe.ensureMono a :
    Safe k (Check.ensureMono a) :=
  (step checkDepth).ensureMonoAt a


end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
