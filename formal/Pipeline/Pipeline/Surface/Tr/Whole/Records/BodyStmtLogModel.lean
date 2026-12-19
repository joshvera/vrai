import Pipeline.Surface.Tr.Whole.Records.BodyStmtDerived
import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogStep

/-! F0019, #440. Neither declarations nor the model pass can install
a resolution under another callable's recording key. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem Safe.ty a : Safe (Check.ty a) :=
  (step checkDepth).tyAt a

theorem Safe.namedType a : Safe (Check.namedType a) :=
  (step checkDepth).namedTypeAt a

theorem Safe.constTy a b : Safe (Check.constTy a b) :=
  (step checkDepth).constTyAt a b

theorem Safe.expr a b : Safe (Check.expr a b) :=
  (step checkDepth).exprAt a b

theorem Safe.block a b : Safe (Check.block a b) :=
  (step checkDepth).blockAt a b

theorem Safe.stepBlock a b : Safe (Check.stepBlock a b) :=
  (step checkDepth).stepBlockAt a b

theorem Safe.ensureMono a : Safe (Check.ensureMono a) :=
  (step checkDepth).ensureMonoAt a

theorem Safe.names a b : Safe (Check.names a b) :=
  (step checkDepth).namesAt a b

theorem Safe.stepBranch a b : Safe (Check.stepBranch a b) :=
  (step checkDepth).stepBranchAt a b

theorem Safe.instGeneric a b c : Safe (Check.instGeneric a b c) :=
  (step checkDepth).instGenericAt a b c

theorem Safe.modelHasInductive : Safe (Check.modelHasInductive) := by unfold Check.modelHasInductive; check_log

theorem Safe.declareTypeName a b : ∀ r, From false r (Check.declareTypeName a b) := by unfold Check.declareTypeName; check_log


theorem Safe.pushType a : Safe (Check.pushType a) := by unfold Check.pushType; check_log

theorem Safe.givenType a : Safe (Check.givenType a) := by unfold Check.givenType; check_log

theorem Safe.givenConst a : Safe (Check.givenConst a) := by unfold Check.givenConst; check_log

theorem Safe.declareGeneric a b : Safe (Check.declareGeneric a b) := by unfold Check.declareGeneric; check_log

theorem Safe.declareTypes : ∀ r, From false r (Check.declareTypes) := by unfold Check.declareTypes; check_log

theorem Safe.checkGivens : Safe (Check.checkGivens) := by unfold Check.checkGivens; check_log

private theorem insertSpec {s : St} {u key spec}
    (mem : _root_.Surface.Item.spec spec ∈ s.units[u]!.file.items)
    (miss : ¬ s.specs.contains key = true) :
    available {s with specs := s.specs.insert key (spec,u)} = available s := by
  funext i x
  apply propext
  constructor
  · rintro (src | ⟨name,hit⟩)
    · exact .inl src
    dsimp only at hit
    rw [Std.HashMap.get?_insert] at hit
    split at hit
    · cases hit; exact .inl mem
    · exact .inr ⟨name,hit⟩
  · rintro (src | ⟨name,hit⟩)
    · exact .inl src
    refine .inr ⟨name,?_⟩
    dsimp only
    rw [Std.HashMap.get?_insert]
    split
    · rename_i eq
      have same := eq_of_beq eq
      subst name
      rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?,hit] at miss
      contradiction
    · exact hit

theorem Safe.declareSpecs : Safe Check.declareSpecs := by
  intro locked r s prior v z run
  unfold Check.declareSpecs at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,_,loop,last⟩ := bindRun run
  cases last
  refine forMembers (P := Progress locked r) loop prior ?_
  intro u _ _ a _ z h check
  obtain ⟨_,_,read,next⟩ := bindRun check
  cases read
  obtain ⟨_,_,items,last⟩ := bindRun next
  cases last
  suffices Progress locked r z ∧ z.units = a.units from this.1
  refine forMembers (P := fun b => Progress locked r b ∧ b.units = a.units) items ⟨h,rfl⟩ ?_
  intro item mem _ b _ _ pre one
  cases item <;> dsimp only at one <;> try (cases one; exact pre)
  case spec decl =>
    obtain ⟨_,_,read,next⟩ := bindRun one
    cases read
    split at next
    · contradiction
    rename_i miss
    obtain ⟨_,_,put,last⟩ := bindRun next
    cases put
    cases last
    refine ⟨pre.1.trans (sameFields ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl),pre.2⟩
    have src : _root_.Surface.Item.spec decl ∈ b.units[u]!.file.items := by
      rw [pre.2]; exact mem
    simp only [indexes,insertSpec src miss]


theorem Safe.fields a : Safe (Check.fields a) := by unfold Check.fields; check_log

theorem Safe.setKind a b : Safe (Check.setKind a b) := by unfold Check.setKind; check_log

theorem Safe.defineTypes : Safe (Check.defineTypes) := by unfold Check.defineTypes; check_log

theorem Safe.declareConsts a : ∀ r, From false r (Check.declareConsts a) := by unfold Check.declareConsts; check_log

theorem Safe.defineConsts : Safe (Check.defineConsts) := by unfold Check.defineConsts; check_log

theorem Safe.builtinHead a : Safe (Check.builtinHead a) := by unfold Check.builtinHead; check_log

theorem Safe.monoImpl a : Safe (Check.monoImpl a) := by unfold Check.monoImpl; check_log

theorem Safe.fnItems : Safe (Check.fnItems) := by unfold Check.fnItems; check_log

theorem Safe.callableKey a b c : Safe (Check.callableKey a b c) := by unfold Check.callableKey; check_log

theorem Safe.resultParts a : Safe (Check.resultParts a) := by unfold Check.resultParts; check_log

theorem Safe.fnBlock a b : Safe (Check.fnBlock a b) := by
  have ih := step checkDepth
  unfold Check.fnBlock Check.resultBlock Check.resultStmt
  check_log

theorem Safe.stateFormulaAt n t sp : Safe (Check.stateFormulaAt n t sp) := by
  induction n generalizing t <;> rw [Check.stateFormulaAt.eq_def] <;> dsimp only <;> check_log

theorem Safe.historyPredicateAt n t sp : Safe (Check.historyPredicateAt n t sp) := by
  induction n generalizing t <;> rw [Check.historyPredicateAt.eq_def] <;> dsimp only <;> check_log

theorem Safe.stateFormula a b : Safe (Check.stateFormula a b) := by unfold Check.stateFormula; check_log

theorem Safe.historyPredicate a b : Safe (Check.historyPredicate a b) := by unfold Check.historyPredicate; check_log

theorem Safe.branchingOp a b c : Safe (Check.branchingOp a b c) := by unfold Check.branchingOp; check_log

theorem Safe.captures a : Safe (Check.captures a) := by unfold Check.captures; check_log

theorem Safe.liftFn a b c d e : Safe (Check.liftFn a b c d e) := by unfold Check.liftFn; check_log

theorem Safe.liftAction a b c : Safe (Check.liftAction a b c) := by unfold Check.liftAction; check_log

structure Formula (n : Nat) : Prop where
  fairnessInAt : ∀ a b c, Safe (Check.fairnessInAt n a b c)
  temporalAt : ∀ a b c d e, Safe (Check.temporalAt n a b c d e)
  fairAt : ∀ a b c, Safe (Check.fairAt n a b c)

private theorem advance_fairnessInAt {n} (_ih : Formula n) a b c : Safe (Check.fairnessInAt (n+1) a b c) := by
  rw [Check.fairnessInAt.eq_def]
  dsimp only
  check_log

private theorem advance_temporalAt {n} (_ih : Formula n) a b c d e : Safe (Check.temporalAt (n+1) a b c d e) := by
  rw [Check.temporalAt.eq_def]
  dsimp only
  check_log

private theorem advance_fairAt {n} (_ih : Formula n) a b c : Safe (Check.fairAt (n+1) a b c) := by
  rw [Check.fairAt.eq_def]
  dsimp only
  check_log

private theorem formula (n : Nat) : Formula n := by
  induction n with
  | zero => constructor <;> intros <;> first
      | (rw [Check.fairnessInAt.eq_def]; dsimp only; check_log)
      | (rw [Check.temporalAt.eq_def]; dsimp only; check_log)
      | (rw [Check.fairAt.eq_def]; dsimp only; check_log)
  | succ n ih => exact ⟨advance_fairnessInAt ih,advance_temporalAt ih,advance_fairAt ih⟩

theorem Safe.fairnessIn a b c : Safe (Check.fairnessIn a b c) :=
  (formula checkDepth).fairnessInAt a b c

theorem Safe.temporal a b c d e : Safe (Check.temporal a b c d e) :=
  (formula checkDepth).temporalAt a b c d e

theorem Safe.fair a b c : Safe (Check.fair a b c) :=
  (formula checkDepth).fairAt a b c

theorem Safe.callable a b : Safe (Check.callable a b) := by unfold Check.callable; check_log

theorem Safe.findSpec a : Safe (Check.findSpec a) := by unfold Check.findSpec; check_log

theorem Safe.specSettings a b : Safe (Check.specSettings a b) := by unfold Check.specSettings; check_log

theorem Safe.behavior a b c : Safe (Check.behavior a b c) := by unfold Check.behavior; check_log

theorem Safe.reached a : Safe (Check.reached a) := by unfold Check.reached; check_log

theorem Safe.actionsOf a b c d e : Safe (Check.actionsOf a b c d e) := by unfold Check.actionsOf; check_log

theorem Safe.expectSetting a b c : Safe (Check.expectSetting a b c) := by unfold Check.expectSetting; check_log

theorem Safe.refinement a b : Safe (Check.refinement a b) := by unfold Check.refinement; check_log

theorem Safe.noStates a b : Safe (Check.noStates a b) := by unfold Check.noStates; check_log



theorem Safe.declareCallables : ∀ r, From false r Check.declareCallables := by
  unfold Check.declareCallables
  check_log

theorem RegisteredFields.later {s t : St} (h : RegisteredFields s) (post : History true s t) :
    RegisteredFields t := by
  have tables := post.tables
  simp only [indexes,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at tables
  unfold RegisteredFields
  rw [post.derived,tables.1.2.2.1]
  exact h

/-- Split the only writer out of the setup. The other log components
progress across the whole setup, independently of the new rows. -/
theorem declarationLog {s a b c d e f y t : St} {out}
    (start : s.derived = [])
    (types : Check.declareTypes.run s = .ok ((),a))
    (consts : (Check.declareConsts false).run a = .ok ((),b))
    (givens : Check.checkGivens.run b = .ok ((),c))
    (defs : Check.defineTypes.run c = .ok ((),d))
    (calls : Check.declareCallables.run d = .ok ((),e))
    (derived : Check.declareDerived.run e = .ok ((),f))
    (specs : Check.declareSpecs.run f = .ok ((),y))
    (finish : Check.defineConsts.run y = .ok (out,t)) :
    Progress false {s with derived := t.derived} t ∧ RegisteredFields t ∧ Registry.Keep e t := by
  have pre := Safe.declareCallables s
    (Safe.defineTypes false s (Safe.checkGivens false s
      (Safe.declareConsts false s (Safe.declareTypes s (.refl _) types) consts) givens) defs) calls
  obtain ⟨eq,rows⟩ := declareFields derived (by
    unfold RegisteredFields
    rw [pre.derived,start]
    simp)
  have post := (Safe.declareSpecs.run specs).trans (Safe.defineConsts.run finish)
  refine ⟨?_,rows.later post.toHistory,?_⟩
  · rw [post.derived]
    have middle : Progress false {s with derived := f.derived} f := by
      conv => rhs; rw [eq]
      exact ⟨⟨rfl,pre.ops,pre.clean,pre.mono,pre.instances,pre.constants,pre.ordinary⟩,
        pre.mode,pre.subst,pre.self,pre.other,by simp⟩
    exact Safe.defineConsts false _ (Safe.declareSpecs false _ middle specs) finish
  · apply Registry.Keep.trans _ (post.origins rfl)
    conv => rhs; rw [eq]
    exact .same rfl rfl rfl

theorem Safe.lowerModel a : Safe (Check.lowerModel a) := by
  unfold Check.lowerModel
  check_log

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
