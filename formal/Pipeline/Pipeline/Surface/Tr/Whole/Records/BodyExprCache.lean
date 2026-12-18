import Pipeline.Surface.Tr.Whole.Records.BodyExprRegistry
import Pipeline.Surface.Tr.Whole.Records.BodyConstantVisits

/-! F0019, #440. A constant's type is cached once. A declaration can
demand a different constant, including recursively through an expression
in a range bound. Protect one previously populated key through those
checks using the lexical checker's preservation traversal. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.ConstantCache
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
open Lexical (Keeps seq)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def Has (key : String) (ty : Check.Ty) (a : St) : Prop :=
  a.constTys.get? key = some ty

open Lean Elab Tactic in
elab "constant_cache_effect" : tactic => do
  let g ← getMainGoal
  Lexical.preserveProof ((``Has).getPrefix ++ `Safe) (fun goal => goal.assumption) g
  replaceMainGoal []

section
variable {key : String} {ty : Check.Ty}
local notation "Retains" => Keeps (Has key ty)

theorem Safe.bind {name t plain} : Retains (Check.bind name t plain) := by
  unfold Check.bind; constant_cache_effect

theorem Safe.enter : Retains Check.enter := by
  unfold Check.enter; constant_cache_effect

theorem Safe.leave : Retains Check.leave := by
  unfold Check.leave; constant_cache_effect

variable {α : Type} {f : M α}

theorem Safe.scope (h : Retains f) : Retains (Check.scope f) := by
  unfold Check.scope; constant_cache_effect

theorem Safe.inUnit {u} (h : Retains f) : Retains (Check.inUnit u f) := by
  unfold Check.inUnit; constant_cache_effect

theorem Safe.withBody {b} (h : Retains f) : Retains (Check.withBody b f) := by
  unfold Check.withBody; constant_cache_effect

theorem Safe.withSelfTy {t} (h : Retains f) : Retains (Check.withSelfTy t f) := by
  unfold Check.withSelfTy; constant_cache_effect

theorem Safe.withSubst {sub} (h : Retains f) : Retains (Check.withSubst sub f) := by
  unfold Check.withSubst; constant_cache_effect

theorem Safe.inDeclaration {u sub} (h : Retains f) : Retains (Check.inDeclaration u sub f) := by
  unfold Check.inDeclaration; constant_cache_effect

theorem Safe.discard {α : Type} {f : M α} (h : Retains f) : Retains (discard f) :=
  seq h fun _ => Lexical.ret

theorem Safe.unit : Retains (Check.unit) := by unfold Check.unit; constant_cache_effect

theorem Safe.noteRes a b : Retains (Check.noteRes a b) := by unfold Check.noteRes; constant_cache_effect

theorem Safe.notePat a b : Retains (Check.notePat a b) := by unfold Check.notePat; constant_cache_effect

theorem Safe.q a : Retains (Check.q a) := by unfold Check.q; constant_cache_effect

theorem Safe.scopedPath a : Retains (Check.scopedPath a) := by unfold Check.scopedPath; constant_cache_effect

theorem Safe.qualify a : Retains (Check.qualify a) := by unfold Check.qualify; constant_cache_effect

theorem Safe.defOf a : Retains (Check.defOf a) := by unfold Check.defOf; constant_cache_effect

theorem Safe.showTy (t : Check.Ty) : Retains (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy]
  all_goals constant_cache_effect

theorem Safe.showQ a : Retains (Check.showQ a) := by unfold Check.showQ; constant_cache_effect

theorem Safe.scalarType? a : Retains (Check.scalarType? a) := by unfold Check.scalarType?; constant_cache_effect

theorem Safe.bvWant a b c : Retains (Check.bvWant a b c) := by unfold Check.bvWant; constant_cache_effect

theorem Safe.structFields a : Retains (Check.structFields a) := by unfold Check.structFields; constant_cache_effect

theorem Safe.variantCtors a : Retains (Check.variantCtors a) := by unfold Check.variantCtors; constant_cache_effect

theorem Safe.defName? a : Retains (Check.defName? a) := by unfold Check.defName?; constant_cache_effect

theorem Safe.expectTy a b c : Retains (Check.expectTy a b c) := by unfold Check.expectTy; constant_cache_effect

theorem Safe.lookup a : Retains (Check.lookup a) := by unfold Check.lookup; constant_cache_effect

theorem Safe.addRef a : Retains (Check.addRef a) := by unfold Check.addRef; constant_cache_effect

theorem Safe.addStep a : Retains (Check.addStep a) := by unfold Check.addStep; constant_cache_effect

theorem Safe.text (d : Nat) (e : Expr) : Retains (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; constant_cache_effect; done)
          | (simp only [Check.boundText.text]; constant_cache_effect)

theorem Safe.boundText a b : Retains (Check.boundText a b) := by unfold Check.boundText; constant_cache_effect

theorem Safe.go (t : Check.Ty) (xs : List Nat) (n : Nat) : Retains (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> constant_cache_effect

theorem Safe.finite a : Retains (Check.finite a) := by unfold Check.finite; constant_cache_effect

theorem Safe.methodKey a b c : Retains (Check.methodKey a b c) := by unfold Check.methodKey; constant_cache_effect

theorem Safe.heads a : Retains (Check.heads a) := by unfold Check.heads; constant_cache_effect

theorem Safe.uncoveredAt (n : Nat) ts rows : Retains (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> constant_cache_effect

theorem Safe.uncovered xs ys : Retains (Check.uncovered xs ys) := by unfold Check.uncovered; constant_cache_effect

theorem Safe.missing a b : Retains (Check.missing a b) := by unfold Check.missing; constant_cache_effect

theorem Safe.exhaustive a b c : Retains (Check.exhaustive a b c) := by unfold Check.exhaustive; constant_cache_effect

theorem Safe.usedCtor a : Retains (Check.usedCtor a) := by unfold Check.usedCtor; constant_cache_effect

theorem Safe.usedCtorPath a : Retains (Check.usedCtorPath a) := by unfold Check.usedCtorPath; constant_cache_effect

theorem Safe.needsContextAt (n : Nat) e : Retains (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> constant_cache_effect

theorem Safe.needsContext a : Retains (Check.needsContext a) := by unfold Check.needsContext; constant_cache_effect

theorem Safe.positional a : Retains (Check.positional a) := by unfold Check.positional; constant_cache_effect

theorem Safe.derivedField a b : Retains (Check.derivedField a b) := by unfold Check.derivedField; constant_cache_effect

theorem Safe.structPattern a b c d e f : Retains (Check.structPattern a b c d e f) := by unfold Check.structPattern; constant_cache_effect

theorem Safe.resultTy a b : Retains (Check.resultTy a b) := by unfold Check.resultTy; constant_cache_effect

theorem Safe.pairCheckedV a b c : Retains (Check.pairCheckedV a b c) := by unfold Check.pairCheckedV; constant_cache_effect

theorem Safe.expectedV a b c : Retains (Check.expectedV a b c) := by
  unfold Check.expectedV; constant_cache_effect

/-- One preservation proof for each function in the mutual checker. -/
structure Step (key : String) (ty : Check.Ty) (n : Nat) : Prop where
  tyAt : ∀ a, Keeps (Has key ty) (Check.tyAt n a)
  namedTypeAt : ∀ a, Keeps (Has key ty) (Check.namedTypeAt n a)
  bareAliasStepAt : ∀ a, Keeps (Has key ty) (Check.bareAliasStepAt n a)
  typeNamedAt : ∀ a b, Keeps (Has key ty) (Check.typeNamedAt n a b)
  boundConstAt : ∀ a b, Keeps (Has key ty) (Check.boundConstAt n a b)
  constTyAt : ∀ a b, Keeps (Has key ty) (Check.constTyAt n a b)
  exprAt : ∀ a b, Keeps (Has key ty) (Check.exprAt n a b)
  exprInnerAt : ∀ a b, Keeps (Has key ty) (Check.exprInnerAt n a b)
  exprBodyAt : ∀ a b, Keeps (Has key ty) (Check.exprBodyAt n a b)
  sameTypeAt : ∀ a b, Keeps (Has key ty) (Check.sameTypeAt n a b)
  pathExprAt : ∀ a b, Keeps (Has key ty) (Check.pathExprAt n a b)
  resolveCtorAt : ∀ a b, Keeps (Has key ty) (Check.resolveCtorAt n a b)
  structExprAt : ∀ a b c d e f, Keeps (Has key ty) (Check.structExprAt n a b c d e f)
  callArgsAt : ∀ a b c d, Keeps (Has key ty) (Check.callArgsAt n a b c d)
  callExprAt : ∀ a b c d, Keeps (Has key ty) (Check.callExprAt n a b c d)
  defKey?At : ∀ a, Keeps (Has key ty) (Check.defKey?At n a)
  methodExprAt : ∀ a b c d, Keeps (Has key ty) (Check.methodExprAt n a b c d)
  binaryAt : ∀ a b c d e, Keeps (Has key ty) (Check.binaryAt n a b c d e)
  defaultBinaryAt : ∀ a b c d e, Keeps (Has key ty) (Check.defaultBinaryAt n a b c d e)
  typedChainAt : ∀ a b c d e, Keeps (Has key ty) (Check.typedChainAt n a b c d e)
  binaryValuesAt : ∀ a b c d, Keeps (Has key ty) (Check.binaryValuesAt n a b c d)
  pairAt : ∀ a b, Keeps (Has key ty) (Check.pairAt n a b)
  pairRhsAt : ∀ a b, Keeps (Has key ty) (Check.pairRhsAt n a b)
  ifExprAt : ∀ a b, Keeps (Has key ty) (Check.ifExprAt n a b)
  blockAt : ∀ a b, Keeps (Has key ty) (Check.blockAt n a b)
  letPatternAt : ∀ a b c, Keeps (Has key ty) (Check.letPatternAt n a b c)
  domainWantAt : ∀ a b, Keeps (Has key ty) (Check.domainWantAt n a b)
  valueDomainAt : ∀ a b c, Keeps (Has key ty) (Check.valueDomainAt n a b c)
  bindersAt : ∀ a b, Keeps (Has key ty) (Check.bindersAt n a b)
  namesAt : ∀ a b, Keeps (Has key ty) (Check.namesAt n a b)
  mapOfAt : ∀ a b c d e, Keeps (Has key ty) (Check.mapOfAt n a b c d e)
  patternAt : ∀ a b c, Keeps (Has key ty) (Check.patternAt n a b c)
  actionCallAt : ∀ a, Keeps (Has key ty) (Check.actionCallAt n a)
  stepBlockAt : ∀ a b, Keeps (Has key ty) (Check.stepBlockAt n a b)
  stepStmtAt : ∀ a, Keeps (Has key ty) (Check.stepStmtAt n a)
  stepBranchAt : ∀ a b, Keeps (Has key ty) (Check.stepBranchAt n a b)
  stepAt : ∀ a b, Keeps (Has key ty) (Check.stepAt n a b)
  instGenericAt : ∀ a b c, Keeps (Has key ty) (Check.instGenericAt n a b c)
  instTysAt : ∀ a b c, Keeps (Has key ty) (Check.instTysAt n a b c)
  matchPatAt : ∀ a b c d e, Keeps (Has key ty) (Check.matchPatAt n a b c d e)
  declareMonoAt : ∀ a b c, Keeps (Has key ty) (Check.declareMonoAt n a b c)
  stampImplAt : ∀ u i o sub, Keeps (Has key ty) (Check.stampImplAt n u i o sub)
  ensureMonoAt : ∀ a, Keeps (Has key ty) (Check.ensureMonoAt n a)
  pureMethodAt : ∀ a b, Keeps (Has key ty) (Check.pureMethodAt n a b)
  selfCallAt : ∀ a b c d e, Keeps (Has key ty) (Check.selfCallAt n a b c d e)

private theorem boundWrite {s y k z p name}
    (hit : (liftM (Check.recordBound s p name) : M _).run s = .ok ((k,z),y))
    (pre : Has key ty s) : Has key ty z := by
  cases h : Check.recordBound s p name with
  | error d => rw [h] at hit; contradiction
  | ok val =>
    obtain ⟨key,t⟩ := val
    rw [h] at hit
    cases hit
    unfold Check.recordBound at h
    dsimp only at h
    repeat' first | split at h | contradiction | (cases h; exact pre)

private theorem advance_boundConstAt {n} (ih : Step key ty n) e dec :
    Retains (Check.boundConstAt (n+1) e dec) := by
  rw [Check.boundConstAt.eq_def]
  dsimp only
  apply seq (Safe.withBody (ih.exprAt _ _))
  intro v
  split <;> apply seq
  all_goals try constant_cache_effect
  all_goals
    intro name s pre key t ok
    rw [StateT.run_bind,StateT.run_get,pure_bind] at ok
    dsimp only at ok
    obtain ⟨⟨k,z⟩,y,hit,rest⟩ := bindRun ok
    cases rest
    exact boundWrite hit pre

/-- The single insertion site. The initial miss excludes the protected
key. The declaration check itself may have extended the cache. -/
private theorem advance_constTyAt {n} (ih : Step key ty n) other pos :
    Retains (Check.constTyAt (n+1) other pos) := by
  rw [Check.constTyAt.eq_def]
  dsimp only
  apply Lexical.read
  intro entry cached
  split
  · exact Lexical.ret
  rename_i miss
  have apart : other ≠ key := by
    intro eq
    subst other
    exact miss ty cached
  apply Lexical.read
  intro s _
  split
  · intro a _ v z run
    obtain ⟨_,_,bad,_⟩ := bindRun run
    contradiction
  apply Lexical.read
  intro _ _
  split
  · apply seq
    · constant_cache_effect
    intro _
    apply seq (Safe.inDeclaration (ih.tyAt _))
    intro t
    apply seq
    · apply Lexical.changeState
      intro u hit
      unfold Has
      rw [Std.HashMap.get?_insert,ite_eq_right (by simpa using apart)]
      exact hit
    intro _
    exact Lexical.ret
  · constant_cache_effect

open Lean Elab Tactic in
elab "constant_cache_step" : tactic => do
  let op := (← getMainTarget).appArg!.getAppFn.constName!
  let eq := mkIdent (op ++ `eq_def)
  evalTactic (← `(tactic| (rw [$eq:ident]; try dsimp -zeta only)))
  evalTactic (← `(tactic| constant_cache_effect))

theorem step (key : String) (ty : Check.Ty) (n : Nat) : Step key ty n := by
  induction n with
  | zero => constructor <;> intros <;> constant_cache_step
  | succ n ih =>
    constructor <;> intros
    case boundConstAt => apply advance_boundConstAt ih
    case constTyAt => apply advance_constTyAt ih
    all_goals constant_cache_step

open BodyLayout.ConstantRows

theorem Safe.constTy k sp : Retains (Check.constTy k sp) :=
  (step key ty _).constTyAt k sp

theorem Safe.expr x w : Retains (Check.expr x w) :=
  (step key ty _).exprAt x w

theorem typeRow a k : Retains (checkType a k) := by
  unfold checkType
  constant_cache_effect

theorem valueRow a k : Retains (checkValue a k) := by
  unfold checkValue
  constant_cache_effect

theorem rows {check ks a z} (visits : BodyLayout.ConstantRows.Visits check a ks z)
    (each : ∀ s k, Retains (check s k)) (hit : Has key ty a) : Has key ty z := by
  induction visits with
  | nil => exact hit
  | cons one _ ih => exact ih (each _ _ hit one)

end

variable {key : String} {cachedTy : Check.Ty}
local notation "Retains" => Keeps (Has key cachedTy)

theorem Safe.pushType a : Retains (Check.pushType a) := by
  unfold Check.pushType; constant_cache_effect

theorem Safe.stepBranch a b : Retains (Check.stepBranch a b) := by
  exact (step key cachedTy checkDepth).stepBranchAt a b

theorem Safe.names a b : Retains (Check.names a b) := by
  exact (step key cachedTy checkDepth).namesAt a b

theorem Safe.binders a b : Retains (Check.binders a b) := by
  exact (step key cachedTy checkDepth).bindersAt a b

theorem Safe.ty a : Retains (Check.ty a) := by
  exact (step key cachedTy checkDepth).tyAt a

theorem Safe.namedType a : Retains (Check.namedType a) := by
  exact (step key cachedTy checkDepth).namedTypeAt a

theorem Safe.block a b : Retains (Check.block a b) := by
  exact (step key cachedTy checkDepth).blockAt a b

theorem Safe.stepBlock a b : Retains (Check.stepBlock a b) := by
  exact (step key cachedTy checkDepth).stepBlockAt a b

theorem Safe.instGeneric a b c : Retains (Check.instGeneric a b c) := by
  exact (step key cachedTy checkDepth).instGenericAt a b c

theorem Safe.ensureMono a : Retains (Check.ensureMono a) := by
  exact (step key cachedTy checkDepth).ensureMonoAt a

theorem Safe.collect {f : M Unit} (h : Retains f) : Retains (Check.collect f) := by unfold Check.collect; constant_cache_effect

theorem Safe.builtinHead a : Retains (Check.builtinHead a) := by unfold Check.builtinHead; constant_cache_effect

theorem Safe.monoImpl a : Retains (Check.monoImpl a) := by unfold Check.monoImpl; constant_cache_effect

theorem Safe.fnItems : Retains (Check.fnItems) := by unfold Check.fnItems; constant_cache_effect

theorem Safe.callableKey a b c : Retains (Check.callableKey a b c) := by unfold Check.callableKey; constant_cache_effect

theorem Safe.resultParts a : Retains (Check.resultParts a) := by unfold Check.resultParts; constant_cache_effect

theorem Safe.resultStmt a b : Retains (Check.resultStmt a b) := by
  have prev := step key cachedTy checkDepth
  unfold Check.resultStmt; constant_cache_effect

theorem Safe.resultBlock a b : Retains (Check.resultBlock a b) := by unfold Check.resultBlock; constant_cache_effect

theorem Safe.fnBlock a b : Retains (Check.fnBlock a b) := by unfold Check.fnBlock; constant_cache_effect

theorem Safe.defineCallable a b c : Retains (Check.defineCallable a b c) := by unfold Check.defineCallable; constant_cache_effect

theorem Safe.defineMono a : Retains (Check.defineMono a) := by unfold Check.defineMono; constant_cache_effect

/- Temporal checks and model lowering. -/
theorem Safe.stateFormulaAt a b c : Retains (Check.stateFormulaAt a b c) := by
  induction a generalizing b c <;> rw [Check.stateFormulaAt.eq_def] <;> dsimp only <;> constant_cache_effect

theorem Safe.stateFormula a b : Retains (Check.stateFormula a b) := by unfold Check.stateFormula; constant_cache_effect

theorem Safe.historyPredicateAt a b c : Retains (Check.historyPredicateAt a b c) := by
  induction a generalizing b c <;> rw [Check.historyPredicateAt.eq_def] <;> dsimp only <;> constant_cache_effect

theorem Safe.historyPredicate a b : Retains (Check.historyPredicate a b) := by unfold Check.historyPredicate; constant_cache_effect

theorem Safe.branchingOp a b c : Retains (Check.branchingOp a b c) := by unfold Check.branchingOp; constant_cache_effect

theorem Safe.captures a : Retains (Check.captures a) := by unfold Check.captures; constant_cache_effect

theorem Safe.liftFn a b c d e : Retains (Check.liftFn a b c d e) := by unfold Check.liftFn; constant_cache_effect

theorem Safe.liftAction a b c : Retains (Check.liftAction a b c) := by unfold Check.liftAction; constant_cache_effect

private theorem formulas (n : Nat) :
    (∀ a b c, Retains (Check.fairnessInAt n a b c)) ∧
    (∀ a b c d e, Retains (Check.temporalAt n a b c d e)) ∧
    (∀ a b c, Retains (Check.fairAt n a b c)) := by
  induction n with
  | zero =>
    refine ⟨?_,?_,?_⟩ <;> intros <;> constant_cache_step
  | succ n ih =>
    obtain ⟨fairness,temporal,fair⟩ := ih
    refine ⟨?_,?_,?_⟩ <;> intros <;> constant_cache_step

theorem Safe.fairnessIn a b c : Retains (Check.fairnessIn a b c) := by
  exact (formulas checkDepth).1 a b c

theorem Safe.temporal a b c d e : Retains (Check.temporal a b c d e) := by
  exact (formulas checkDepth).2.1 a b c d e

theorem Safe.fair a b c : Retains (Check.fair a b c) := by
  exact (formulas checkDepth).2.2 a b c

theorem Safe.callable a b : Retains (Check.callable a b) := by unfold Check.callable; constant_cache_effect

theorem Safe.findSpec a : Retains (Check.findSpec a) := by unfold Check.findSpec; constant_cache_effect

theorem Safe.specSettings a b : Retains (Check.specSettings a b) := by unfold Check.specSettings; constant_cache_effect

theorem Safe.behavior a b c : Retains (Check.behavior a b c) := by unfold Check.behavior; constant_cache_effect

theorem Safe.reached a : Retains (Check.reached a) := by unfold Check.reached; constant_cache_effect

theorem Safe.actionsOf a b c d e : Retains (Check.actionsOf a b c d e) := by unfold Check.actionsOf; constant_cache_effect

theorem Safe.expectSetting a b c : Retains (Check.expectSetting a b c) := by unfold Check.expectSetting; constant_cache_effect

theorem Safe.refinement a b : Retains (Check.refinement a b) := by unfold Check.refinement; constant_cache_effect

theorem Safe.noStates a b : Retains (Check.noStates a b) := by unfold Check.noStates; constant_cache_effect

theorem Safe.lowerModel a : Retains (Check.lowerModel a) := by unfold Check.lowerModel; constant_cache_effect

open BodyHistory in
theorem Safe.job (j : Job) : Retains j.check := by
  cases j with
  | ordinary u h => obtain ⟨o,i,f⟩ := h; unfold Job.check; constant_cache_effect
  | instanceOf mb => unfold Job.check; constant_cache_effect

open BodyHistory

/-- Each direct callable and each queued instance starts with the
type table entries retained from the completed constant passes. -/
theorem atVisit {g m st} {w : History g m st} {v : Visit}
    (p : Phases w) (mem : v ∈ w.visits) (cached : Has key cachedTy p.declared) :
    Has key cachedTy v.before :=
  (Registry.visitInputs (P := Has key cachedTy) Safe.job (fun _ pre => pre)
    p cached (fun prior => Safe.inUnit (Safe.lowerModel _) prior p.model)).2 v mem

theorem atBlock {g m st} {w : History g m st} {v : Visit} {q : BodyHistory.Block}
    (p : Phases w) (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cached : Has key cachedTy p.declared) : Has key cachedTy q.start := by
  have input := atVisit p mem cached
  apply Registry.blockInput (P := Has key cachedTy) hit
  · cases v.job <;> exact input
  · cases v.job <;> unfold Job.key <;> constant_cache_effect
  · cases v.job <;> unfold Job.owner <;> constant_cache_effect
  · intro k s o b pre; cases v.job <;> exact pre

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.ConstantCache
