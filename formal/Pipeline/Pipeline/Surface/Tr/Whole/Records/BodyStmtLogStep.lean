import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogCore

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
open _root_.Surface

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem step (n : Nat) : Step n := by
  induction n with
  | zero =>
    constructor
    · intros; rw [Check.tyAt.eq_1]; check_log
    · intros; rw [Check.namedTypeAt.eq_1]; check_log
    · intros; rw [Check.bareAliasStepAt.eq_1]; check_log
    · intros; rw [Check.typeNamedAt.eq_1]; check_log
    · intros; rw [Check.boundConstAt.eq_1]; check_log
    · intros; rw [Check.constTyAt.eq_1]; check_log
    · intros; rw [Check.exprAt.eq_1]; check_log
    · intros; rw [Check.exprInnerAt.eq_1]; check_log
    · intros; rw [Check.exprBodyAt.eq_1]; check_log
    · intros; rw [Check.sameTypeAt.eq_1]; check_log
    · intros; rw [Check.pathExprAt.eq_1]; check_log
    · intros; rw [Check.resolveCtorAt.eq_1]; check_log
    · intros; rw [Check.structExprAt.eq_1]; check_log
    · intros; rw [Check.callArgsAt.eq_1]; check_log
    · intros; rw [Check.callExprAt.eq_1]; check_log
    · intros; rw [Check.defKey?At.eq_1]; check_log
    · intros; rw [Check.methodExprAt.eq_1]; check_log
    · intros; rw [Check.binaryAt.eq_1]; check_log
    · intros; rw [Check.defaultBinaryAt.eq_1]; check_log
    · intros; rw [Check.typedChainAt.eq_1]; check_log
    · intros; rw [Check.binaryValuesAt.eq_1]; check_log
    · intros; rw [Check.pairAt.eq_1]; check_log
    · intros; rw [Check.pairRhsAt.eq_1]; check_log
    · intros; rw [Check.ifExprAt.eq_1]; check_log
    · intros; rw [Check.blockAt.eq_1]; check_log
    · intros; rw [Check.letPatternAt.eq_1]; check_log
    · intros; rw [Check.domainWantAt.eq_1]; check_log
    · intros; rw [Check.valueDomainAt.eq_1]; check_log
    · intros; rw [Check.bindersAt.eq_1]; check_log
    · intros; rw [Check.namesAt.eq_1]; check_log
    · intros; rw [Check.mapOfAt.eq_1]; check_log
    · intros; rw [Check.patternAt.eq_1]; check_log
    · intros; rw [Check.actionCallAt.eq_1]; check_log
    · intros; rw [Check.stepBlockAt.eq_1]; check_log
    · intros; rw [Check.stepStmtAt.eq_1]; check_log
    · intros; rw [Check.stepBranchAt.eq_1]; check_log
    · intros; rw [Check.stepAt.eq_1]; check_log
    · intros; rw [Check.instGenericAt.eq_1]; check_log
    · intros; rw [Check.instTysAt.eq_1]; check_log
    · intros; rw [Check.matchPatAt.eq_1]; check_log
    · intros; rw [Check.declareMonoAt.eq_1]; check_log
    · intros; rw [Check.stampImplAt.eq_1]; check_log
    · intros; rw [Check.ensureMonoAt.eq_1]; check_log
    · intros; rw [Check.pureMethodAt.eq_1]; check_log
    · intros; rw [Check.selfCallAt.eq_1]; check_log
  | succ n ih =>
    constructor
    · exact advance_tyAt ih
    · exact advance_namedTypeAt ih
    · exact advance_bareAliasStepAt ih
    · exact advance_typeNamedAt ih
    · exact advance_boundConstAt ih
    · exact advance_constTyAt ih
    · exact advance_exprAt ih
    · exact advance_exprInnerAt ih
    · exact advance_exprBodyAt ih
    · exact advance_sameTypeAt ih
    · exact advance_pathExprAt ih
    · exact advance_resolveCtorAt ih
    · exact advance_structExprAt ih
    · exact advance_callArgsAt ih
    · exact advance_callExprAt ih
    · exact advance_defKey?At ih
    · exact advance_methodExprAt ih
    · exact advance_binaryAt ih
    · exact advance_defaultBinaryAt ih
    · exact advance_typedChainAt ih
    · exact advance_binaryValuesAt ih
    · intros; rw [Check.pairAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.pairRhsAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.ifExprAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.blockAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.letPatternAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.domainWantAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.valueDomainAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.bindersAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.namesAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.mapOfAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.patternAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.actionCallAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.stepBlockAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.stepStmtAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.stepBranchAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.stepAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.instGenericAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.instTysAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.matchPatAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.declareMonoAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.stampImplAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.ensureMonoAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.pureMethodAt.eq_def]; dsimp -zeta only; check_log
    · intros; rw [Check.selfCallAt.eq_def]; dsimp -zeta only; check_log

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
