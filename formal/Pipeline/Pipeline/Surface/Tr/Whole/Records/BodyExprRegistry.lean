import Pipeline.Surface.Tr.Whole.Records.BodyExprAddress
import Pipeline.Surface.Tr.Whole.Records.BodyExprLexical

/-! #440. Track the impl that supplies a pending method, including the
classification that excludes it from the direct headers. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Registry
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
open Lexical (Keeps seq ret)

variable {st s t : St} {u : Nat} {imp : ImplItem} {f : FnItem} {n : Nat}

/-- The final header pass ignores this impl at its own unit. -/
def Stamped (st : St) (u : Nat) (imp : ImplItem) : Prop :=
  BodyHistory.Pass.HasImpl st.units u imp ∧
  (Check.monoImpl imp).run {st with cur := u} = .ok (true,{st with cur := u})

def Origin (st : St) (u : Nat) (f : FnItem) : Prop :=
  ∃ imp, Stamped st u imp ∧ f ∈ imp.items

theorem Origin.notDirect (src : Origin st u f) : ¬ DirectSource st u f := by
  obtain ⟨imp,⟨⟨_,mem⟩,yes⟩,method⟩ := src
  intro direct
  have no := direct imp mem method
  rw [yes] at no
  cases no

/-- Registry lookups supply impls. Pending entries remember which
registered impl supplied their source method. -/
def Indexed (st s : St) : Prop :=
  (∀ k is, s.genericImpls.get? k = some is → ∀ u j, (u,j) ∈ is → Stamped st u j) ∧
  (∀ u j, (u,j) ∈ s.builtinImpls → Stamped st u j) ∧
  (∀ job ∈ s.pending, Origin st job.unit job.item)

theorem Indexed.push {job : Check.Pending} (prior : Indexed st s)
    (src : Origin st job.unit job.item) :
    Indexed st {s with pending := s.pending ++ [job]} := by
  refine ⟨prior.1,prior.2.1,?_⟩
  intro x mem
  rcases List.mem_append.mp mem with old | last
  · exact prior.2.2 x old
  · cases List.mem_singleton.mp last; exact src

theorem Indexed.pop {job : Check.Pending} {rest} (prior : Indexed st s)
    (head : s.pending = job :: rest) :
    Origin st job.unit job.item ∧ Indexed st {s with pending := rest} :=
  ⟨prior.2.2 job (by rw [head]; exact .head _),prior.1,prior.2.1,
    fun x mem => prior.2.2 x (by rw [head]; exact .tail _ mem)⟩

private theorem members {P : St → Prop} {α β : Type} {xs : List α} {init : β}
    {step : α → β → M (ForInStep β)} (each : ∀ a ∈ xs, ∀ b, Keeps P (step a b)) :
    Keeps P (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact ret
  | cons x xs ih =>
    rw [List.forIn_cons]
    obtain ⟨hx,tail⟩ := List.forall_mem_cons.mp each
    apply seq (hx _)
    intro r; cases r
    · exact ret
    · exact ih tail

open Lean Elab Tactic in
elab "registry_effect" : tactic => do
  let g ← getMainGoal
  Lexical.preserveProof ((``Indexed).getPrefix ++ `Safe) (fun goal => goal.assumption) g
  replaceMainGoal []

local notation "Tracks" => Keeps (Indexed st)

theorem Safe.defOf a : Tracks (Check.defOf a) := by unfold Check.defOf; registry_effect

theorem Safe.showTy (t : Check.Ty) : Tracks (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy] <;> registry_effect

variable {α : Type} {work : M α}
theorem Safe.inUnit {x} (h : Tracks work) : Tracks (Check.inUnit x work) := by
  unfold Check.inUnit; registry_effect

theorem Safe.withBody {x} (h : Tracks work) : Tracks (Check.withBody x work) := by
  unfold Check.withBody; registry_effect

theorem Safe.withSubst {x} (h : Tracks work) : Tracks (Check.withSubst x work) := by
  unfold Check.withSubst; registry_effect

theorem Safe.withSelfTy {x} (h : Tracks work) : Tracks (Check.withSelfTy x work) := by
  unfold Check.withSelfTy; registry_effect

theorem Safe.inDeclaration {u sub} (h : Tracks work) : Tracks (Check.inDeclaration u sub work) := by
  unfold Check.inDeclaration; registry_effect

theorem stamp (valid : Stamped st u imp)
    (declare : ∀ k o f, Tracks (Check.declareMonoAt n k o f)) o sub :
    Tracks (Check.stampImplAt (n+1) u imp o sub) := by
  rw [Check.stampImplAt.eq_def]
  dsimp only
  apply seq (Safe.showTy _)
  intro name
  apply Safe.inDeclaration
  apply Safe.withSelfTy
  apply seq
  · apply members
    intro f mem acc a pre v b run
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    dsimp only at run
    split at run
    · obtain ⟨_,_,bad,_⟩ := bindRun run
      contradiction
    · obtain ⟨⟨⟩,z,one,rest⟩ := bindRun run
      cases rest
      exact (declare _ _ _ pre one).push ⟨imp,valid,mem⟩
  · registry_effect

/-- These are the only two recursive calls needed to dispatch an impl. -/
structure Dispatch (st : St) (n : Nat) : Prop where
  matchPatAt : ∀ a b c d e, Keeps (Indexed st) (Check.matchPatAt n a b c d e)
  stampImplAt : ∀ u imp o sub, Stamped st u imp →
    Keeps (Indexed st) (Check.stampImplAt n u imp o sub)

theorem ensure (prev : Dispatch st n) a : Tracks (Check.ensureMonoAt (n+1) a) := by
  rw [Check.ensureMonoAt.eq_def]
  dsimp only
  apply Lexical.read
  intro s pre
  split
  · exact ret
  apply seq
  · registry_effect
  intro _
  apply Lexical.read
  intro _ _
  split
  · apply Lexical.read
    intro t before
    split
    · rename_i impls find
      apply seq
      · apply members
        rintro ⟨u,imp⟩ mem acc
        have valid := before.1 _ _ find u imp mem
        have matchPat := prev.matchPatAt
        have stamped := fun o sub => prev.stampImplAt u imp o sub valid
        registry_effect
      · registry_effect
    · registry_effect
  · registry_effect

theorem builtin (prev : Dispatch st n) a b : Tracks (Check.pureMethodAt (n+1) a b) := by
  rw [Check.pureMethodAt.eq_def]
  dsimp only
  apply seq (Safe.showTy _)
  intro _
  apply Lexical.read
  intro _ _
  split
  · exact ret
  apply Lexical.read
  intro t before
  apply seq
  · apply members
    rintro ⟨u,imp⟩ mem acc
    have valid := before.2.1 u imp mem
    have matchPat := prev.matchPatAt
    have stamped := fun o sub => prev.stampImplAt u imp o sub valid
    dsimp only
    registry_effect
  · registry_effect

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem Safe.bind {name ty plain} : Tracks (Check.bind name ty plain) := by
  unfold Check.bind; registry_effect

theorem Safe.enter : Tracks Check.enter := by
  unfold Check.enter; registry_effect

theorem Safe.leave : Tracks Check.leave := by
  unfold Check.leave; registry_effect

theorem Safe.scope (h : Tracks work) : Tracks (Check.scope work) := by
  unfold Check.scope; registry_effect

theorem Safe.discard {α : Type} {f : M α} (h : Tracks f) : Tracks (discard f) :=
  seq h fun _ => Lexical.ret

theorem Safe.unit : Tracks (Check.unit) := by unfold Check.unit; registry_effect

theorem Safe.noteRes a b : Tracks (Check.noteRes a b) := by unfold Check.noteRes; registry_effect

theorem Safe.notePat a b : Tracks (Check.notePat a b) := by unfold Check.notePat; registry_effect

theorem Safe.q a : Tracks (Check.q a) := by unfold Check.q; registry_effect

theorem Safe.scopedPath a : Tracks (Check.scopedPath a) := by unfold Check.scopedPath; registry_effect

theorem Safe.qualify a : Tracks (Check.qualify a) := by unfold Check.qualify; registry_effect

theorem Safe.showQ a : Tracks (Check.showQ a) := by unfold Check.showQ; registry_effect

theorem Safe.scalarType? a : Tracks (Check.scalarType? a) := by unfold Check.scalarType?; registry_effect

theorem Safe.bvWant a b c : Tracks (Check.bvWant a b c) := by unfold Check.bvWant; registry_effect

theorem Safe.structFields a : Tracks (Check.structFields a) := by unfold Check.structFields; registry_effect

theorem Safe.variantCtors a : Tracks (Check.variantCtors a) := by unfold Check.variantCtors; registry_effect

theorem Safe.defName? a : Tracks (Check.defName? a) := by unfold Check.defName?; registry_effect

theorem Safe.expectTy a b c : Tracks (Check.expectTy a b c) := by unfold Check.expectTy; registry_effect

theorem Safe.lookup a : Tracks (Check.lookup a) := by unfold Check.lookup; registry_effect

theorem Safe.addRef a : Tracks (Check.addRef a) := by unfold Check.addRef; registry_effect

theorem Safe.addStep a : Tracks (Check.addStep a) := by unfold Check.addStep; registry_effect

theorem Safe.text (d : Nat) (e : Expr) : Tracks (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; registry_effect; done)
          | (simp only [Check.boundText.text]; registry_effect)

theorem Safe.boundText a b : Tracks (Check.boundText a b) := by unfold Check.boundText; registry_effect

theorem Safe.go (t : Check.Ty) (xs : List Nat) (n : Nat) : Tracks (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> registry_effect

theorem Safe.finite a : Tracks (Check.finite a) := by unfold Check.finite; registry_effect

theorem Safe.methodKey a b c : Tracks (Check.methodKey a b c) := by unfold Check.methodKey; registry_effect

theorem Safe.heads a : Tracks (Check.heads a) := by unfold Check.heads; registry_effect

theorem Safe.uncoveredAt (n : Nat) ts rows : Tracks (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> registry_effect

theorem Safe.uncovered xs ys : Tracks (Check.uncovered xs ys) := by unfold Check.uncovered; registry_effect

theorem Safe.missing a b : Tracks (Check.missing a b) := by unfold Check.missing; registry_effect

theorem Safe.exhaustive a b c : Tracks (Check.exhaustive a b c) := by unfold Check.exhaustive; registry_effect

theorem Safe.usedCtor a : Tracks (Check.usedCtor a) := by unfold Check.usedCtor; registry_effect

theorem Safe.usedCtorPath a : Tracks (Check.usedCtorPath a) := by unfold Check.usedCtorPath; registry_effect

theorem Safe.needsContextAt (n : Nat) e : Tracks (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> registry_effect

theorem Safe.needsContext a : Tracks (Check.needsContext a) := by unfold Check.needsContext; registry_effect

theorem Safe.positional a : Tracks (Check.positional a) := by unfold Check.positional; registry_effect

theorem Safe.derivedField a b : Tracks (Check.derivedField a b) := by unfold Check.derivedField; registry_effect

theorem Safe.structPattern a b c d e f : Tracks (Check.structPattern a b c d e f) := by unfold Check.structPattern; registry_effect

theorem Safe.resultTy a b : Tracks (Check.resultTy a b) := by unfold Check.resultTy; registry_effect

theorem Safe.expectedV a b c : Tracks (Check.expectedV a b c) := by
  unfold Check.expectedV; registry_effect

theorem Safe.pairCheckedV a b c : Tracks (Check.pairCheckedV a b c) := by unfold Check.pairCheckedV; registry_effect

/-- One preservation proof for each function in the mutual checker. -/
structure Step (finalState : St) (n : Nat) : Prop where
  tyAt : ∀ a, Keeps (Indexed finalState) (Check.tyAt n a)
  namedTypeAt : ∀ a, Keeps (Indexed finalState) (Check.namedTypeAt n a)
  bareAliasStepAt : ∀ a, Keeps (Indexed finalState) (Check.bareAliasStepAt n a)
  typeNamedAt : ∀ a b, Keeps (Indexed finalState) (Check.typeNamedAt n a b)
  boundConstAt : ∀ a b, Keeps (Indexed finalState) (Check.boundConstAt n a b)
  constTyAt : ∀ a b, Keeps (Indexed finalState) (Check.constTyAt n a b)
  exprAt : ∀ a b, Keeps (Indexed finalState) (Check.exprAt n a b)
  exprInnerAt : ∀ a b, Keeps (Indexed finalState) (Check.exprInnerAt n a b)
  exprBodyAt : ∀ a b, Keeps (Indexed finalState) (Check.exprBodyAt n a b)
  sameTypeAt : ∀ a b, Keeps (Indexed finalState) (Check.sameTypeAt n a b)
  pathExprAt : ∀ a b, Keeps (Indexed finalState) (Check.pathExprAt n a b)
  resolveCtorAt : ∀ a b, Keeps (Indexed finalState) (Check.resolveCtorAt n a b)
  structExprAt : ∀ a b c d e f, Keeps (Indexed finalState) (Check.structExprAt n a b c d e f)
  callArgsAt : ∀ a b c d, Keeps (Indexed finalState) (Check.callArgsAt n a b c d)
  callExprAt : ∀ a b c d, Keeps (Indexed finalState) (Check.callExprAt n a b c d)
  defKey?At : ∀ a, Keeps (Indexed finalState) (Check.defKey?At n a)
  methodExprAt : ∀ a b c d, Keeps (Indexed finalState) (Check.methodExprAt n a b c d)
  binaryAt : ∀ a b c d e, Keeps (Indexed finalState) (Check.binaryAt n a b c d e)
  defaultBinaryAt : ∀ a b c d e, Keeps (Indexed finalState) (Check.defaultBinaryAt n a b c d e)
  typedChainAt : ∀ a b c d e, Keeps (Indexed finalState) (Check.typedChainAt n a b c d e)
  binaryValuesAt : ∀ a b c d, Keeps (Indexed finalState) (Check.binaryValuesAt n a b c d)
  pairAt : ∀ a b, Keeps (Indexed finalState) (Check.pairAt n a b)
  pairRhsAt : ∀ a b, Keeps (Indexed finalState) (Check.pairRhsAt n a b)
  ifExprAt : ∀ a b, Keeps (Indexed finalState) (Check.ifExprAt n a b)
  blockAt : ∀ a b, Keeps (Indexed finalState) (Check.blockAt n a b)
  letPatternAt : ∀ a b c, Keeps (Indexed finalState) (Check.letPatternAt n a b c)
  domainWantAt : ∀ a b, Keeps (Indexed finalState) (Check.domainWantAt n a b)
  valueDomainAt : ∀ a b c, Keeps (Indexed finalState) (Check.valueDomainAt n a b c)
  bindersAt : ∀ a b, Keeps (Indexed finalState) (Check.bindersAt n a b)
  namesAt : ∀ a b, Keeps (Indexed finalState) (Check.namesAt n a b)
  mapOfAt : ∀ a b c d e, Keeps (Indexed finalState) (Check.mapOfAt n a b c d e)
  patternAt : ∀ a b c, Keeps (Indexed finalState) (Check.patternAt n a b c)
  actionCallAt : ∀ a, Keeps (Indexed finalState) (Check.actionCallAt n a)
  stepBlockAt : ∀ a b, Keeps (Indexed finalState) (Check.stepBlockAt n a b)
  stepStmtAt : ∀ a, Keeps (Indexed finalState) (Check.stepStmtAt n a)
  stepBranchAt : ∀ a b, Keeps (Indexed finalState) (Check.stepBranchAt n a b)
  stepAt : ∀ a b, Keeps (Indexed finalState) (Check.stepAt n a b)
  instGenericAt : ∀ a b c, Keeps (Indexed finalState) (Check.instGenericAt n a b c)
  instTysAt : ∀ a b c, Keeps (Indexed finalState) (Check.instTysAt n a b c)
  matchPatAt : ∀ a b c d e, Keeps (Indexed finalState) (Check.matchPatAt n a b c d e)
  declareMonoAt : ∀ a b c, Keeps (Indexed finalState) (Check.declareMonoAt n a b c)
  stampImplAt : ∀ u i o sub, Stamped finalState u i → Keeps (Indexed finalState) (Check.stampImplAt n u i o sub)
  ensureMonoAt : ∀ a, Keeps (Indexed finalState) (Check.ensureMonoAt n a)
  pureMethodAt : ∀ a b, Keeps (Indexed finalState) (Check.pureMethodAt n a b)
  selfCallAt : ∀ a b c d e, Keeps (Indexed finalState) (Check.selfCallAt n a b c d e)

private theorem boundWrite {s y k z p name}
    (hit : (liftM (Check.recordBound s p name) : M _).run s = .ok ((k,z),y))
    (pre : Indexed st s) : Indexed st z := by
  cases h : Check.recordBound s p name with
  | error d => rw [h] at hit; contradiction
  | ok val =>
    obtain ⟨key,t⟩ := val
    rw [h] at hit
    cases hit
    unfold Check.recordBound at h
    dsimp only at h
    repeat' first | split at h | contradiction | (cases h; exact pre)

private theorem advance_boundConstAt {n} (ih : Step st n) e dec :
    Tracks (Check.boundConstAt (n+1) e dec) := by
  rw [Check.boundConstAt.eq_def]
  dsimp only
  apply seq (Safe.withBody (ih.exprAt _ _))
  intro v
  split <;> apply seq
  all_goals try registry_effect
  all_goals
    intro name s pre key t ok
    rw [StateT.run_bind,StateT.run_get,pure_bind] at ok
    dsimp only at ok
    obtain ⟨⟨k,z⟩,y,hit,rest⟩ := bindRun ok
    cases rest
    exact boundWrite hit pre

open Lean Elab Tactic in
elab "registry_step" : tactic => do
  let op := (← getMainTarget).appArg!.getAppFn.constName!
  let eq := mkIdent (op ++ `eq_def)
  evalTactic (← `(tactic| (rw [$eq:ident]; try dsimp -zeta only)))
  evalTactic (← `(tactic| registry_effect))

/-- Checker recursion preserves the index. Stamping alone needs an
origin argument, supplied by the two dispatch paths. -/
theorem step (st : St) (n : Nat) : Step st n := by
  induction n with
  | zero => constructor <;> intros <;> registry_step
  | succ n prev =>
    have dispatch : Dispatch st n := ⟨prev.matchPatAt,prev.stampImplAt⟩
    constructor <;> intros
    case stampImplAt => apply stamp (by assumption) prev.declareMonoAt
    case ensureMonoAt => apply ensure dispatch
    case pureMethodAt => apply builtin dispatch
    case boundConstAt => apply advance_boundConstAt prev
    all_goals registry_step

theorem Safe.pushType a : Tracks (Check.pushType a) := by unfold Check.pushType; registry_effect

theorem Safe.stepBranch a b : Tracks (Check.stepBranch a b) := by
  exact (step st checkDepth).stepBranchAt a b

theorem Safe.names a b : Tracks (Check.names a b) := by
  exact (step st checkDepth).namesAt a b

theorem Safe.binders a b : Tracks (Check.binders a b) := by
  exact (step st checkDepth).bindersAt a b

theorem Safe.ty a : Tracks (Check.ty a) := by
  exact (step st checkDepth).tyAt a

theorem Safe.namedType a : Tracks (Check.namedType a) := by
  exact (step st checkDepth).namedTypeAt a

theorem Safe.constTy a b : Tracks (Check.constTy a b) := by
  exact (step st checkDepth).constTyAt a b

theorem Safe.expr a b : Tracks (Check.expr a b) := by
  exact (step st checkDepth).exprAt a b

theorem Safe.block a b : Tracks (Check.block a b) := by
  exact (step st checkDepth).blockAt a b

theorem Safe.stepBlock a b : Tracks (Check.stepBlock a b) := by
  exact (step st checkDepth).stepBlockAt a b

theorem Safe.instGeneric a b c : Tracks (Check.instGeneric a b c) := by
  exact (step st checkDepth).instGenericAt a b c

theorem Safe.ensureMono a : Tracks (Check.ensureMono a) := by
  exact (step st checkDepth).ensureMonoAt a

theorem Safe.collect {f : M Unit} (h : Tracks f) : Tracks (Check.collect f) := by unfold Check.collect; registry_effect

theorem Safe.builtinHead a : Tracks (Check.builtinHead a) := by unfold Check.builtinHead; registry_effect

theorem Safe.monoImpl a : Tracks (Check.monoImpl a) := by unfold Check.monoImpl; registry_effect

theorem Safe.fnItems : Tracks (Check.fnItems) := by unfold Check.fnItems; registry_effect

theorem Safe.callableKey a b c : Tracks (Check.callableKey a b c) := by unfold Check.callableKey; registry_effect

theorem Safe.resultParts a : Tracks (Check.resultParts a) := by unfold Check.resultParts; registry_effect

theorem Safe.resultStmt a b : Tracks (Check.resultStmt a b) := by
  have prev := step st checkDepth
  unfold Check.resultStmt; registry_effect

theorem Safe.resultBlock a b : Tracks (Check.resultBlock a b) := by unfold Check.resultBlock; registry_effect

theorem Safe.fnBlock a b : Tracks (Check.fnBlock a b) := by unfold Check.fnBlock; registry_effect

theorem Safe.defineCallable a b c : Tracks (Check.defineCallable a b c) := by unfold Check.defineCallable; registry_effect

theorem Safe.defineMono a : Tracks (Check.defineMono a) := by unfold Check.defineMono; registry_effect

/- Temporal checks and model lowering. -/
theorem Safe.stateFormulaAt a b c : Tracks (Check.stateFormulaAt a b c) := by
  induction a generalizing b c <;> rw [Check.stateFormulaAt.eq_def] <;> dsimp only <;> registry_effect

theorem Safe.stateFormula a b : Tracks (Check.stateFormula a b) := by unfold Check.stateFormula; registry_effect

theorem Safe.historyPredicateAt a b c : Tracks (Check.historyPredicateAt a b c) := by
  induction a generalizing b c <;> rw [Check.historyPredicateAt.eq_def] <;> dsimp only <;> registry_effect

theorem Safe.historyPredicate a b : Tracks (Check.historyPredicate a b) := by unfold Check.historyPredicate; registry_effect

theorem Safe.branchingOp a b c : Tracks (Check.branchingOp a b c) := by unfold Check.branchingOp; registry_effect

theorem Safe.captures a : Tracks (Check.captures a) := by unfold Check.captures; registry_effect

theorem Safe.liftFn a b c d e : Tracks (Check.liftFn a b c d e) := by unfold Check.liftFn; registry_effect

theorem Safe.liftAction a b c : Tracks (Check.liftAction a b c) := by unfold Check.liftAction; registry_effect

private theorem formulas (n : Nat) :
    (∀ a b c, Tracks (Check.fairnessInAt n a b c)) ∧
    (∀ a b c d e, Tracks (Check.temporalAt n a b c d e)) ∧
    (∀ a b c, Tracks (Check.fairAt n a b c)) := by
  induction n with
  | zero =>
    refine ⟨?_,?_,?_⟩ <;> intros <;> registry_step
  | succ n ih =>
    obtain ⟨fairness,temporal,fair⟩ := ih
    refine ⟨?_,?_,?_⟩ <;> intros <;> registry_step

theorem Safe.fairnessIn a b c : Tracks (Check.fairnessIn a b c) := by
  exact (formulas checkDepth).1 a b c

theorem Safe.temporal a b c d e : Tracks (Check.temporal a b c d e) := by
  exact (formulas checkDepth).2.1 a b c d e

theorem Safe.fair a b c : Tracks (Check.fair a b c) := by
  exact (formulas checkDepth).2.2 a b c

theorem Safe.callable a b : Tracks (Check.callable a b) := by unfold Check.callable; registry_effect

theorem Safe.findSpec a : Tracks (Check.findSpec a) := by unfold Check.findSpec; registry_effect

theorem Safe.specSettings a b : Tracks (Check.specSettings a b) := by unfold Check.specSettings; registry_effect

theorem Safe.behavior a b c : Tracks (Check.behavior a b c) := by unfold Check.behavior; registry_effect

theorem Safe.reached a : Tracks (Check.reached a) := by unfold Check.reached; registry_effect

theorem Safe.actionsOf a b c d e : Tracks (Check.actionsOf a b c d e) := by unfold Check.actionsOf; registry_effect

theorem Safe.expectSetting a b c : Tracks (Check.expectSetting a b c) := by unfold Check.expectSetting; registry_effect

theorem Safe.refinement a b : Tracks (Check.refinement a b) := by unfold Check.refinement; registry_effect

theorem Safe.noStates a b : Tracks (Check.noStates a b) := by unfold Check.noStates; registry_effect

theorem Safe.lowerModel a : Tracks (Check.lowerModel a) := by unfold Check.lowerModel; registry_effect

open BodyHistory in
theorem Safe.job (j : Job) : Tracks j.check := by
  cases j with
  | ordinary u h => obtain ⟨o,i,f⟩ := h; unfold Job.check; registry_effect
  | instanceOf mb => unfold Job.check; registry_effect

open BodyHistory BodyHistory.Slots

/-- A drain removes each job before checking it. Its source is still
available from the pre-pop index, even if the check queues more jobs. -/
def Log (st s : St) (xs : List Visit) : Prop :=
  Indexed st s ∧ ∀ v ∈ xs, Origin st (home v.job) v.job.item

theorem Log.drain {xs ys : List Visit} (prior : Log st s xs)
    (jobs : ∀ j : Job, Keeps (Indexed st) j.check)
    (run : (queue n).run s = .ok (ys,t)) (all : ∀ v ∈ ys, Completed v) :
    Log st t (xs ++ ys) := by
  refine (BodyHistory.drain (P := Log st) (Q := Completed) ?_ run prior all).2
  intro b prev mb ms z pop before done
  obtain ⟨src,rest⟩ := before.1.pop pop
  refine ⟨jobs (.instanceOf mb) rest done,
    List.forall_mem_append.mpr ⟨before.2,?_⟩⟩
  intro v mem
  cases List.mem_singleton.mp mem
  exact src

theorem Safe.visit (j : Job) : Tracks (visit j) := by
  unfold BodyHistory.visit
  apply Lexical.read
  intro _ _
  apply seq (Safe.job j)
  intro _
  registry_effect

theorem Safe.headers u hs : Tracks (headers u hs) := by unfold BodyHistory.headers; registry_effect

theorem Safe.ordinary us : Tracks (ordinary us) := by
  induction us <;> rw [BodyHistory.ordinary] <;> registry_effect

/-- Registration suffices for the whole schedule, including jobs added
by model lowering between the two queue drains. -/
theorem schedule {g m} {h : History g m st} (p : Phases h)
    (registered : Indexed st p.declared) : Log st p.drained (p.early ++ p.late) := by
  have all := h.completed
  rw [p.visits] at all
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp all
  have ready : Log st p.beforeEarly [] :=
    ⟨Safe.ordinary _ registered p.calls,by simp⟩
  have early := ready.drain Safe.job p.first (List.forall_mem_append.mp pre).2
  have model : Log st p.lowered p.early :=
    ⟨Safe.inUnit (Safe.lowerModel _) early.1 p.model,early.2⟩
  exact model.drain Safe.job p.second late

private theorem readImpl (env : Pass.Env s st) (cur : s.cur = u) (imp : ImplItem) :
    ∃ b m, (Check.builtinHead imp).run s = .ok (b,s) ∧
      (Check.monoImpl imp).run s = .ok (m,s) ∧ (b = true → m = true) ∧
      (Check.monoImpl imp).run {st with cur := u} = .ok (m,{st with cur := u}) := by
  subst u
  have head : ∃ b, (Check.builtinHead imp).run s = .ok (b,s) ∧
      (Check.builtinHead imp).run {st with cur := s.cur} = .ok (b,{st with cur := s.cur}) := by
    unfold Check.builtinHead
    split
    · exact ⟨_,rfl,rfl⟩
    split
    · exact ⟨_,rfl,rfl⟩
    unfold Check.q Check.unit
    simp only [StateT.run_bind,StateT.run_pure,StateT.run_get,pure_bind,env.names,env.units]
    split <;> exact ⟨_,rfl,rfl⟩
  obtain ⟨b,x,y⟩ := head
  unfold Check.monoImpl Check.q Check.unit
  simp only [StateT.run_bind,StateT.run_pure,StateT.run_get,pure_bind,x,y]
  simp only [env.generic,env.units]
  exact ⟨b,_,rfl,rfl,by intro h; simp [h],rfl⟩

/-- Registration also reads the source, names and generic struct table.
Keep these equal to the final tables across each iteration. -/
def Installed (st s : St) := Indexed st s ∧ Stable s st ∧
  st.names = s.names ∧ st.genericStructs = s.genericStructs

theorem Installed.env (h : Installed st s) : Pass.Env s st :=
  ⟨h.2.1,h.2.2.1,h.2.2.2⟩

private theorem preserve {α} {f : M α} (safe : Pass.Safe f)
    (keep : Keeps (Indexed st) f) : Keeps (Installed st) f := by
  intro s pre v t ok
  have env := (safe.run (b := true) ok).env
  exact ⟨keep pre.1 ok,
    ⟨pre.env.input.trans env.input.symm,pre.env.names.trans env.names.symm,
      pre.env.generic.trans env.generic.symm⟩⟩

namespace Install
local notation "Ready" => Keeps (Installed st)

theorem Safe.fnItems : Ready Check.fnItems := preserve Pass.Safe.fnItems Registry.Safe.fnItems

open Lean Elab Tactic in
elab "install_effect" : tactic => do
  let g ← getMainGoal
  Lexical.preserveProof (``Safe.fnItems).getPrefix (fun goal => goal.assumption) g
  replaceMainGoal []

theorem Safe.callableKey a b c : Ready (Check.callableKey a b c) :=
  preserve (Pass.Safe.callableKey a b c) (Registry.Safe.callableKey a b c)
theorem Safe.namedType a : Ready (Check.namedType a) :=
  preserve (Pass.Safe.namedType _) (Registry.Safe.namedType _)
theorem Safe.ty a : Ready (Check.ty a) :=
  preserve (Pass.Safe.ty _) (Registry.Safe.ty _)
theorem Safe.structFields a : Ready (Check.structFields a) :=
  preserve (Pass.Safe.structFields _) (Registry.Safe.structFields _)
theorem Safe.withSelfTy {α} {f : M α} {x} (h : Ready f) : Ready (Check.withSelfTy x f) := by
  unfold Check.withSelfTy; install_effect

/-- The first file loop registers impls. The second may instantiate
methods while checking signatures, using the index just established. -/
theorem callables : Ready Check.declareCallables := by
  unfold Check.declareCallables
  apply Lexical.read
  intro start init
  apply Lexical.seq
  · apply members
    intro u valid acc
    apply Lexical.seq
    · intro a prior v b ok
      obtain ⟨z,body,rfl⟩ := Pass.inUnitEffect ok
      obtain ⟨file,x,unit,rest⟩ := bindRun body
      obtain ⟨returns,y,prep,checking⟩ := bindRun rest
      cases unit
      have lt : u < st.units.size := by rw [init.env.units]; exact List.mem_range.mp valid
      clear body ok
      have mid : Installed st y ∧ y.cur = u := by
        refine (show Keeps (fun r => Installed st r ∧ r.cur = u) _ from ?_)
          (s := {a with cur := u}) ⟨prior,rfl⟩ prep
        apply members
        intro item mem acc
        cases item <;> dsimp only <;> try install_effect
        case impl i =>
          clear prep checking
          intro r pre v z run
          have src : Pass.HasImpl st.units u i := by
            refine ⟨lt,?_⟩
            rw [prior.env.units]
            exact mem
          obtain ⟨b,m,builtin,mono,yes,last⟩ := readImpl pre.1.env pre.2 i
          rw [StateT.run_bind,builtin,okBind] at run
          dsimp only at run
          split at run
          · rename_i h
            have stamped : Stamped st u i := ⟨src,by rwa [yes h] at last⟩
            cases run
            refine ⟨⟨⟨pre.1.1.1,?_,pre.1.1.2.2⟩,pre.1.2⟩,pre.2⟩
            intro j imp mem
            rcases List.mem_append.mp mem with old | new
            · exact pre.1.1.2.1 _ _ old
            · cases List.mem_singleton.mp new; exact stamped
          · rw [StateT.run_bind,mono,okBind] at run
            dsimp only at run
            split at run
            · rename_i h
              have stamped : Stamped st u i := ⟨src,by rwa [(Bool.and_eq_true _ _).mp h |>.2] at last⟩
              obtain ⟨key,w,query,write⟩ := bindRun run
              cases query
              cases write
              refine ⟨⟨⟨?_,pre.1.1.2⟩,pre.1.2⟩,pre.2⟩
              intro k rows hit j imp mem
              simp only [Std.HashMap.get?_insert] at hit
              split at hit
              · cases hit
                rcases List.mem_append.mp mem with old | new
                · rw [Std.HashMap.getD_eq_getD_getElem?] at old
                  cases decl : r.genericImpls[r.units[r.cur]!.pre ++ i.ty.text]? <;> rw [decl] at old
                  · contradiction
                  · exact pre.1.1.1 _ _ decl _ _ old
                · cases List.mem_singleton.mp new; exact stamped
              · exact pre.1.1.1 _ _ hit _ _ mem
            · cases run; exact pre
      have endState : Installed st z := by
        refine (show Ready _ from ?_) mid.1 checking
        clear checking prep
        install_effect
      exact endState
    · install_effect
  · install_effect

end Install

theorem Safe.modelHasInductive : Tracks (Check.modelHasInductive) := by unfold Check.modelHasInductive; registry_effect

theorem Safe.declareTypeName a b : Tracks (Check.declareTypeName a b) := by unfold Check.declareTypeName; registry_effect

theorem Safe.givenType a : Tracks (Check.givenType a) := by unfold Check.givenType; registry_effect

theorem Safe.givenConst a : Tracks (Check.givenConst a) := by unfold Check.givenConst; registry_effect

theorem Safe.declareGeneric a b : Tracks (Check.declareGeneric a b) := by unfold Check.declareGeneric; registry_effect

theorem Safe.declareTypes : Tracks (Check.declareTypes) := by unfold Check.declareTypes; registry_effect

theorem Safe.checkGivens : Tracks (Check.checkGivens) := by unfold Check.checkGivens; registry_effect

theorem Safe.declareSpecs : Tracks (Check.declareSpecs) := by unfold Check.declareSpecs; registry_effect

theorem Safe.fields a : Tracks (Check.fields a) := by unfold Check.fields; registry_effect

theorem Safe.setKind a b : Tracks (Check.setKind a b) := by unfold Check.setKind; registry_effect

theorem Safe.defineTypes : Tracks (Check.defineTypes) := by unfold Check.defineTypes; registry_effect

theorem Safe.declareConsts a : Tracks (Check.declareConsts a) := by unfold Check.declareConsts; registry_effect

theorem Safe.defineConsts : Tracks (Check.defineConsts) := by unfold Check.defineConsts; registry_effect

theorem Safe.declareDerived : Tracks (Check.declareDerived) := by unfold Check.declareDerived; registry_effect

/-- Replay starts with empty registries. The header environment needed
at registration follows backwards from the successful checker schedule. -/
theorem registered {g m} {h : History g m st} (p : Phases h) : Indexed st p.declared := by
  have start : Indexed st h.source := by
    rw [recordingStartOfStable (w := h) (resolvedInputStability h)]
    simp [Indexed,BodyEntry.recordingStart]
  have ok := p.setup
  unfold declarations at ok
  obtain ⟨_,a,types,r⟩ := bindRun ok
  obtain ⟨⟨⟩,b,consts,r⟩ := bindRun r
  obtain ⟨_,c,givens,r⟩ := bindRun r
  obtain ⟨_,d,defs,r⟩ := bindRun r
  obtain ⟨⟨⟩,e,calls,r⟩ := bindRun r
  obtain ⟨_,f,derived,r⟩ := bindRun r
  obtain ⟨_,z,specs,finish⟩ := bindRun r
  have post : Pass.Progress true e p.declared :=
    ((Pass.Safe.declareDerived.progress derived).trans
      (Pass.Safe.declareSpecs.progress specs)).trans (Pass.Safe.defineConsts.progress finish)
  have env : Pass.Env d st :=
    ((Pass.declare calls).after post).trail.env.trans
      ((Pass.direct p.calls).effect.toEffect.env.trans (Pass.logs p).1.env)
  have prior := Safe.declareTypes start types
  have installed := Safe.declareConsts _ prior consts
  have ready := Safe.defineTypes (Safe.checkGivens installed givens) defs
  have header : Installed st d := ⟨ready,env.input,env.names,env.generic⟩
  have done := (Install.callables header calls).1
  exact Safe.defineConsts (Safe.declareSpecs (Safe.declareDerived done derived) specs) finish

open BodyLimits.Occurrence

/-- A possible ordinary fallback is confined to a queued method with
formula return syntax which the checker omitted from direct headers. -/
structure FormulaOverlap (st : St) (key : String) (u : Nat) (sp : Span) : Prop where
  apart : DirectApart st u sp
  zero : weight sp (sourceFns st u) = 0
  source : ∃ g m, ∃ (h : History g m st) (v : Visit) (q : BodyHistory.Block),
    v ∈ h.visits ∧ blockAt v = some q ∧ Slots.generated v.job = true ∧
    home v.job = u ∧ q.key = key ∧ Cost sp (bodySites q.item) 1 ∧
    Origin st u q.item ∧ Pass.formulaClass q.item ≠ none ∧
    q.item ∉ (Pass.items st u).map (·.2.2)

theorem formulaOnly {rs sp key} (selected : BodyLimits.roots st = .ok rs)
    (overlap : QueuedOverlap st key u sp) : FormulaOverlap st key u sp := by
  obtain ⟨_,_,h,v,q,mem,hit,gen,rfl,rfl,cost,_,cases'⟩ := overlap
  obtain ⟨p⟩ := phases h
  have row := lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  have src : Origin st (home v.job) q.item := by
    rw [(row.block _ hit).2.1]
    exact (schedule p (registered p)).2 _ (generatedMember p mem gen)
  rcases cases' with ⟨form,apart⟩ | ⟨_,_,direct⟩
  · have inj := BodyLimits.roots_spanInjective selected
    have method : q.item ∈ sourceFns st (home v.job) := by
      rw [(row.block _ hit).2.1]; exact row.source
    refine ⟨apart,formulaWeight inj row.unit method cost form,
      _,_,h,v,q,mem,hit,gen,rfl,rfl,cost,src,form,?_⟩
    exact fun listed => src.notDirect (directSource inj row.unit cost listed)
  · exact False.elim (src.notDirect direct)

/-- The skipped span is disjoint from every body in the direct header
table even when a formula never appears in the ordinary visit list. -/
theorem FormulaOverlap.headers {key sp f} (h : FormulaOverlap st key u sp)
    (inj : BodyLimits.SpanInjective st) (listed : f ∈ (Pass.items st u).map (·.2.2)) :
    Slots.Apart sp (bodySites f) := by
  obtain ⟨_,_,_,_,q,_,_,_,_,_,cost,⟨imp,⟨⟨lt,src⟩,yes⟩,method⟩,_⟩ := h.source
  exact headerApart inj lt src method cost yes listed

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Registry
