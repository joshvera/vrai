import Pipeline.Surface.Tr.Whole.Records.BodyBoundStatements

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem advance_instGenericAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c (_b : Good k b) :
    Safe key k (Check.instGenericAt (n+1) a b c) := by
  rw [Check.instGenericAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_instTysAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c :
    Safe key k (Check.instTysAt (n+1) a b c) := by
  rw [Check.instTysAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_matchPatAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c d e (_c : Good (k.home a) c) :
    Safe key k (Check.matchPatAt (n+1) a b c d e) := by
  rw [Check.matchPatAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_declareMonoAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c (_c : Good k c) :
    Safe key k (Check.declareMonoAt (n+1) a b c) := by
  rw [Check.declareMonoAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_stampImplAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c d (_b : Good (k.home a) b) :
    Safe key k (Check.stampImplAt (n+1) a b c d) := by
  rw [Check.stampImplAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_ensureMonoAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a :
    Safe key k (Check.ensureMonoAt (n+1) a) := by
  rw [Check.ensureMonoAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_pureMethodAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b :
    Safe key k (Check.pureMethodAt (n+1) a b) := by
  rw [Check.pureMethodAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_selfCallAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c d e (_d : Good k d) :
    Safe key k (Check.selfCallAt (n+1) a b c d e) := by
  rw [Check.selfCallAt.eq_def]
  try dsimp -zeta only
  bound_flow

/-- The bound table invariant holds at every recursion depth, including
checks under type annotations, pattern binders and action suffixes. -/
theorem step (n : Nat) : Step n := by
  induction n with
  | zero =>
    constructor
    · intros; rw [Check.tyAt.eq_1]; bound_flow
    · intros; rw [Check.namedTypeAt.eq_1]; bound_flow
    · intros; rw [Check.bareAliasStepAt.eq_1]; bound_flow
    · intros; rw [Check.typeNamedAt.eq_1]; bound_flow
    · intros; rw [Check.boundConstAt.eq_1]; bound_flow
    · intros; rw [Check.constTyAt.eq_1]; bound_flow
    · intros; rw [Check.exprAt.eq_1]; bound_flow
    · intros; rw [Check.exprInnerAt.eq_1]; bound_flow
    · intros; rw [Check.exprBodyAt.eq_1]; bound_flow
    · intros; rw [Check.sameTypeAt.eq_1]; bound_flow
    · intros; rw [Check.pathExprAt.eq_1]; bound_flow
    · intros; rw [Check.resolveCtorAt.eq_1]; bound_flow
    · intros; rw [Check.structExprAt.eq_1]; bound_flow
    · intros; rw [Check.callArgsAt.eq_1]; bound_flow
    · intros; rw [Check.callExprAt.eq_1]; bound_flow
    · intros; rw [Check.defKey?At.eq_1]; bound_flow
    · intros; rw [Check.methodExprAt.eq_1]; bound_flow
    · intros; rw [Check.binaryAt.eq_1]; bound_flow
    · intros; rw [Check.defaultBinaryAt.eq_1]; bound_flow
    · intros; rw [Check.typedChainAt.eq_1]; bound_flow
    · intros; rw [Check.binaryValuesAt.eq_1]; bound_flow
    · intros; rw [Check.pairAt.eq_1]; bound_flow
    · intros; rw [Check.pairRhsAt.eq_1]; bound_flow
    · intros; rw [Check.ifExprAt.eq_1]; bound_flow
    · intros; rw [Check.blockAt.eq_1]; bound_flow
    · intros; rw [Check.letPatternAt.eq_1]; bound_flow
    · intros; rw [Check.domainWantAt.eq_1]; bound_flow
    · intros; rw [Check.valueDomainAt.eq_1]; bound_flow
    · intros; rw [Check.bindersAt.eq_1]; bound_flow
    · intros; rw [Check.namesAt.eq_1]; bound_flow
    · intros; rw [Check.mapOfAt.eq_1]; bound_flow
    · intros; rw [Check.patternAt.eq_1]; bound_flow
    · intros; rw [Check.actionCallAt.eq_1]; bound_flow
    · intros; rw [Check.stepBlockAt.eq_1]; bound_flow
    · intros; rw [Check.stepStmtAt.eq_1]; bound_flow
    · intros; rw [Check.stepBranchAt.eq_1]; bound_flow
    · intros; rw [Check.stepAt.eq_1]; bound_flow
    · intros; rw [Check.instGenericAt.eq_1]; bound_flow
    · intros; rw [Check.instTysAt.eq_1]; bound_flow
    · intros; rw [Check.matchPatAt.eq_1]; bound_flow
    · intros; rw [Check.declareMonoAt.eq_1]; bound_flow
    · intros; rw [Check.stampImplAt.eq_1]; bound_flow
    · intros; rw [Check.ensureMonoAt.eq_1]; bound_flow
    · intros; rw [Check.pureMethodAt.eq_1]; bound_flow
    · intros; rw [Check.selfCallAt.eq_1]; bound_flow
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

variable {ρ : SlotRole} {key : String} {k : FocusFor ρ}

theorem Safe.ty a (_a : Good k a) :
    Safe key k (Check.ty a) :=
  (step checkDepth).tyAt a _a

theorem Safe.namedType a :
    Safe key k (Check.namedType a) :=
  (step checkDepth).namedTypeAt a

theorem Safe.constTy a b :
    Safe key k (Check.constTy a b) :=
  (step checkDepth).constTyAt a b

theorem Safe.expr a b (_a : Good k a) :
    Safe key k (Check.expr a b) :=
  (step checkDepth).exprAt a b _a

theorem Safe.block a b (_a : Good k a) :
    Safe key k (Check.block a b) :=
  (step checkDepth).blockAt a b _a

theorem Safe.fnBlock a b (_a : Good k a) : Safe key k (Check.fnBlock a b) := by
  have h := step checkDepth
  unfold Check.fnBlock Check.resultBlock Check.resultStmt
  bound_flow

theorem Safe.names a b (_a : Good k a) :
    Safe key k (Check.names a b) :=
  (step checkDepth).namesAt a b _a

theorem Safe.stepBlock a b (_a : Good k a) :
    Safe key k (Check.stepBlock a b) :=
  (step checkDepth).stepBlockAt a b _a

theorem Safe.stepBranch a b (_a : Good k a) :
    Safe key k (Check.stepBranch a b) :=
  (step checkDepth).stepBranchAt a b _a

theorem Safe.instGeneric a b c (_b : Good k b) :
    Safe key k (Check.instGeneric a b c) :=
  (step checkDepth).instGenericAt a b c _b

theorem Safe.ensureMono a :
    Safe key k (Check.ensureMono a) :=
  (step checkDepth).ensureMonoAt a

theorem Safe.checkBlock {ρ : SlotRole} {k : FocusFor ρ} {f : FnItem} {sig : Signature} (good : Good k f.body) :
    Safe key k (BodyHistory.checkBlock sig f) := by
  unfold BodyHistory.checkBlock
  split
  · exact Safe.stepBlock _ _ good
  · exact seq (Safe.fnBlock _ _ good) (fun _ _ => ret trivial)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
