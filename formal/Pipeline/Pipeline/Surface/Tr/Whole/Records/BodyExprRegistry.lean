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

/-- Formula evaluation reads the callable table. Only the direct
declaration loop can install this variant, never a queued method. -/
def Listed (st : St) (u : Nat) (f : FnItem) : Prop :=
  f ∈ (BodyHistory.Pass.items st u).map (·.2.2)

def Formulas (st : St) (calls : Std.HashMap String Check.Callable) : Prop :=
  ∀ k f b u, calls.get? k = some (.formula f b u) → Listed st u f

theorem Formulas.write {calls k c} (prior : Formulas st calls)
    (new : ∀ f b u, c = Check.Callable.formula f b u → Listed st u f) :
    Formulas st (calls.insert k c) := by
  intro name f b u hit
  rw [Std.HashMap.get?_insert] at hit
  split at hit
  · exact new f b u (Option.some.inj hit)
  · exact prior name f b u hit

/-- Registry lookups supply impls. Pending entries remember which
registered impl supplied their source method. -/
def Indexed (st s : St) : Prop :=
  (∀ k is, s.genericImpls.get? k = some is → ∀ u j, (u,j) ∈ is → Stamped st u j) ∧
  (∀ u j, (u,j) ∈ s.builtinImpls → Stamped st u j) ∧
  (∀ job ∈ s.pending, Origin st job.unit job.item) ∧
  Formulas st s.callables

theorem Indexed.push {job : Check.Pending} (prior : Indexed st s)
    (src : Origin st job.unit job.item) :
    Indexed st {s with pending := s.pending ++ [job]} := by
  refine ⟨prior.1,prior.2.1,?_,prior.2.2.2⟩
  intro x mem
  rcases List.mem_append.mp mem with old | last
  · exact prior.2.2.1 x old
  · cases List.mem_singleton.mp last; exact src

theorem Indexed.pop {job : Check.Pending} {rest} (prior : Indexed st s)
    (head : s.pending = job :: rest) :
    Origin st job.unit job.item ∧ Indexed st {s with pending := rest} :=
  ⟨prior.2.2.1 job (by rw [head]; exact .head _),prior.1,prior.2.1,
    (fun x mem => prior.2.2.1 x (by rw [head]; exact .tail _ mem)),prior.2.2.2⟩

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

theorem Indexed.instanceWrite {key c f unit} (prior : Indexed st s)
    (regular : ∀ g b u, c ≠ Check.Callable.formula g b u) :
    Indexed st {s with
      callables := s.callables.insert key c,
      fnDefs := s.fnDefs.insert key (f,unit), callableOrder := key :: s.callableOrder} :=
  ⟨prior.1,prior.2.1,prior.2.2.1,prior.2.2.2.write
    (fun g b u eq => False.elim (regular g b u eq))⟩

open Lean Elab Tactic in
private def registryWrite (g : MVarId) : TacticM Unit := do
  if (← observing? g.assumption).isSome then return
  let gs ← g.applyConst ``Indexed.instanceWrite
  for m in gs do
    if (← observing? m.assumption).isSome then continue
    let goals ← getGoals
    setGoals [m]
    evalTactic (← `(tactic| (intro g b u h; split at h <;> contradiction)))
    setGoals goals

open Lean Elab Tactic in
elab "registry_effect" : tactic => do
  let g ← getMainGoal
  Lexical.preserveProof ((``Indexed).getPrefix ++ `Safe) registryWrite g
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

theorem firstDrain {g m} {h : History g m st} (p : Phases h)
    (registered : Indexed st p.declared) : Log st p.defined p.early := by
  have all := h.completed
  rw [p.visits] at all
  have pre := (List.forall_mem_append.mp all).1
  have ready : Log st p.beforeEarly [] :=
    ⟨Safe.ordinary _ registered p.calls,by simp⟩
  exact ready.drain Safe.job p.first (List.forall_mem_append.mp pre).2

/-- Registration suffices for the whole schedule, including jobs added
by model lowering between the two queue drains. -/
theorem schedule {g m} {h : History g m st} (p : Phases h)
    (registered : Indexed st p.declared) : Log st p.drained (p.early ++ p.late) := by
  have early := firstDrain p registered
  have all := h.completed
  rw [p.visits] at all
  have late := (List.forall_mem_append.mp all).2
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

def Here (st : St) (u : Nat) (s : St) := Installed st s ∧ s.cur = u

private theorem here {α} {f : M α} (safe : Pass.Safe f)
    (keep : Keeps (Indexed st) f) : Keeps (Here st u) f := by
  intro s pre v t ok
  exact ⟨preserve safe keep pre.1 ok, (safe.run (b := true) ok).cur.trans pre.2⟩

namespace Install
local notation "Ready" => Keeps (Here st u)

theorem Safe.callableKey a b c : Ready (Check.callableKey a b c) :=
  here (Pass.Safe.callableKey a b c) (Registry.Safe.callableKey a b c)

theorem insert {key c} (pre : Here st u s)
    (valid : ∀ f b j, c = Check.Callable.formula f b j → Listed st j f) :
    Here st u {s with callables := s.callables.insert key c} :=
  ⟨⟨⟨pre.1.1.1,pre.1.1.2.1,pre.1.1.2.2.1,pre.1.1.2.2.2.write valid⟩,pre.1.2⟩,pre.2⟩

theorem fromHeader {r : St} (pre : Here st u r) (listed : Listed st u f) :
    Listed st r.cur f := pre.2.symm ▸ listed

open Lean Elab Tactic in
private def write (g : MVarId) : TacticM Unit := do
  if (← observing? g.assumption).isSome then return
  let gs ← g.applyConst ``insert
  for m in gs do
    if (← observing? m.assumption).isSome then continue
    let goals ← getGoals
    setGoals [m]
    evalTactic (← `(tactic| (intro f b j eq; cases eq <;> apply fromHeader <;> assumption)))
    setGoals goals

open Lean Elab Tactic in
elab "install_effect" : tactic => do
  let g ← getMainGoal
  Lexical.preserveProof (``Safe.callableKey).getPrefix write g
  replaceMainGoal []

theorem Safe.namedType a : Ready (Check.namedType a) :=
  here (Pass.Safe.namedType _) (Registry.Safe.namedType _)
theorem Safe.ty a : Ready (Check.ty a) :=
  here (Pass.Safe.ty _) (Registry.Safe.ty _)
theorem Safe.structFields a : Ready (Check.structFields a) :=
  here (Pass.Safe.structFields _) (Registry.Safe.structFields _)
theorem Safe.withSelfTy {α} {f : M α} {x} (h : Ready f) : Ready (Check.withSelfTy x f) := by
  unfold Check.withSelfTy; install_effect

/-- The first file loop registers impls. The second may instantiate
methods while checking signatures, using the index just established. -/
theorem callables : Keeps (Installed st) Check.declareCallables := by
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
      have mid : Here st u y := by
        refine (show Keeps (Here st u) _ from ?_)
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
      rw [StateT.run_bind,Pass.itemsRun,okBind] at checking
      have endState : Here st u z := by
        refine (show Keeps (Here st u) _ from ?_) mid checking
        clear checking prep
        apply Lexical.seq
        case y => install_effect
        apply members
        rintro ⟨o,i,f⟩ mem acc
        have listed : Listed st u f := by
          unfold Listed
          rw [mid.1.env.itemsEq,← mid.2]
          exact List.mem_map_of_mem (f := fun h : Header => h.2.2) mem
        dsimp -zeta only
        install_effect
      exact endState.1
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
    simp [Indexed,Formulas,BodyEntry.recordingStart]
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

section
variable {g : Graph} {m : String} {w : History g m st} {xs : List Visit}

/-- The same schedule carries a registry index or a cached type.
Keep the invariant at each input as well as at the end of the pass.
The latter is the starting point for the next pass. -/
def Inputs (P : St → Prop) (xs : List Visit) (t : St) : Prop :=
  P t ∧ ∀ v ∈ xs, P v.before

section
variable {P : St → Prop} (jobs : ∀ j : Job, Keeps P j.check)

include jobs in
private theorem headerInputs {hs : List Header} (prior : P s)
    (run : (headers u hs).run s = .ok (xs,t)) : Inputs P xs t := by
  unfold headers at run
  induction hs generalizing s xs with
  | nil => rw [List.mapM_nil] at run; cases run; exact ⟨prior,by simp⟩
  | cons h hs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨v,b,one,rest⟩ := bindRun run
    obtain ⟨vs,c,more,last⟩ := bindRun rest
    cases last
    unfold visit at one
    rw [StateT.run_bind,StateT.run_get,pure_bind] at one
    obtain ⟨⟨⟩,z,done,last⟩ := bindRun one
    cases last
    obtain ⟨final,others⟩ := ih (jobs _ prior done) more
    exact ⟨final,List.forall_mem_cons.mpr ⟨prior,others⟩⟩

include jobs in
private theorem directInputs {us : List Nat} (prior : P s)
    (run : (ordinary us).run s = .ok (xs,t)) : Inputs P xs t := by
  induction us generalizing s xs with
  | nil => rw [ordinary] at run; cases run; exact ⟨prior,by simp⟩
  | cons u us ih =>
    rw [ordinary,StateT.run_bind,Pass.localItems,okBind] at run
    obtain ⟨vs,c,one,h⟩ := bindRun run
    obtain ⟨more,d,rest,last⟩ := bindRun h
    cases last
    obtain ⟨next,first⟩ := headerInputs jobs prior one
    obtain ⟨final,others⟩ := ih next rest
    exact ⟨final,List.forall_mem_append.mpr ⟨first,others⟩⟩

variable (pop : ∀ {s : St} {mb ms}, s.pending = mb :: ms → P s → P {s with pending := ms})

include jobs pop in
private theorem queueInputs (prior : P s)
    (run : (queue n).run s = .ok (xs,t)) (all : ∀ v ∈ xs, Completed v) :
    Inputs P xs t := by
  suffices Inputs P ([] ++ xs) t from this
  refine (BodyHistory.drain (P := fun b vs => Inputs P vs b) (Q := Completed)
    ?_ run ⟨prior,by simp⟩ all).2
  intro b prev mb ms z remove before job
  have current := pop remove before.1
  refine ⟨jobs (.instanceOf mb) current job,List.forall_mem_append.mpr ⟨before.2,?_⟩⟩
  intro v mem
  cases List.mem_singleton.mp mem
  exact current

include jobs pop in
/-- Model lowering between the drains can enqueue additional instances. -/
theorem visitInputs (p : Phases w) (start : P p.declared)
    (lower : P p.defined → P p.lowered) : Inputs P w.visits p.drained := by
  have all := w.completed
  rw [p.visits] at all ⊢
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp all
  obtain ⟨before,direct⟩ := directInputs jobs start p.calls
  obtain ⟨defined,early⟩ := queueInputs jobs pop before p.first (List.forall_mem_append.mp pre).2
  obtain ⟨final,rest⟩ := queueInputs jobs pop (lower defined) p.second late
  exact ⟨final,List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨direct,early⟩,rest⟩⟩

end

theorem visitIndex (p : Phases w) {v : Visit} (mem : v ∈ w.visits) :
    Indexed st v.before :=
  (visitInputs (P := Indexed st) Safe.job (fun remove pre => (pre.pop remove).2)
    p (registered p) (fun prior => Safe.inUnit (Safe.lowerModel _) prior p.model)).2 v mem

private theorem blockEntry {v : Visit} {q : BodyHistory.Block} (hit : blockAt v = some q) :
    ∃ name a z, v.job.key.run (v.job.localState v.before) = .ok (name,z) ∧
      enter v.job name a z = .ok q := by
  unfold blockAt at hit
  cases key : v.job.key.run (v.job.localState v.before) with
  | error _ => unfold lookup at hit; rw [key] at hit; contradiction
  | ok data =>
    obtain ⟨name,z⟩ := data
    have read : lookup v = .ok (name,signature (z.callables.get? name),z) := by
      unfold lookup
      rw [key]
      rfl
    rw [read] at hit
    cases found : signature (z.callables.get? name) with
    | none => rw [found] at hit; contradiction
    | some a =>
      rw [found] at hit
      refine ⟨name,a,z,rfl,?_⟩
      change (enter v.job name a z).toOption = some q at hit
      cases entered : enter v.job name a z <;> rw [entered] at hit <;> cases hit
      rfl

/-- Read the callable key and owner in their actual states. Parameter
construction returns the body separately and leaves the state intact. -/
theorem blockInput {v : Visit} {q : BodyHistory.Block} {P : St → Prop}
    (hit : blockAt v = some q) (localInput : P (v.job.localState v.before))
    (keySafe : Keeps P v.job.key) (ownSafe : Keeps P v.job.owner)
    (mark : ∀ k s o b, P s → P {v.job.mark k s with selfTy? := o, body := b}) :
    P q.start := by
  obtain ⟨_,_,_,key,entered⟩ := blockEntry hit
  unfold enter at entered
  obtain ⟨⟨o,_⟩,owner,rest⟩ := bindResult entered
  obtain ⟨⟨_,_⟩,params,last⟩ := bindResult rest
  cases last
  apply mark
  rw [parametersUnchanged params]
  exact ownSafe (keySafe localInput key) owner

theorem blockIndex (p : Phases w) {v : Visit} (mem : v ∈ w.visits)
    {q : BodyHistory.Block} (hit : blockAt v = some q) : Indexed st q.start := by
  have input := visitIndex p mem
  apply blockInput (P := Indexed st) hit
  · cases v.job <;> exact input
  · cases v.job <;> unfold Job.key <;> registry_effect
  · cases v.job <;> unfold Job.owner <;> registry_effect
  · intro k s o b pre; cases v.job <;> exact pre

end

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

/-- Registration and instantiation can use the original signature of
each method, even when the return type spells a formula class. -/
theorem FormulaOverlap.inputs {key sp} {k : Focus}
    (h : FormulaOverlap st key u sp) (inj : BodyLimits.SpanInjective st)
    (unit : k.key.unit = u) (span : k.key.span = sp) :
    ∀ j x, x ∈ st.units[j]!.file.items → EntryInputs (k.home j) x := by
  obtain ⟨_,_,_,_,q,_,_,_,_,_,cost,⟨imp,⟨⟨lt,src⟩,_⟩,method⟩,_⟩ := h.source
  rw [← span] at cost
  exact entryInputs inj lt src method cost unit

/-- Every file entry may supply a signature. In particular a method
from an omitted impl need not have a disjoint executable body. -/
def SignatureSupport (k : Focus) (st : St) : Prop :=
  ∀ j x, x ∈ st.units[j]!.file.items → EntryInputs (k.home j) x

/-- Only callable headers that registration can actually install
supply executable formula bodies, including during declarations. -/
def RegisteredBodySupport (k : Focus) (st : St) : Prop :=
  ∀ j f, Listed st j f → Good (k.home j) f.body

/-- Project to committed visits. An instance job runs in a keyed
recording mode and is not an ordinary block write. -/
def DirectWritesApart (k : Focus) {g m} (w : History g m st) : Prop :=
  ∀ v ∈ w.visits, ∀ q, blockAt v = some q → Slots.generated v.job = false →
    home v.job = k.key.unit → Slots.Apart k.key.span (bodySites q.item)

section
variable {sp : Span} {k : Focus} {key : String} {g : Graph} {m : String} {w : History g m st}

theorem FormulaOverlap.signatureSupport (h : FormulaOverlap st key u sp)
    (inj : BodyLimits.SpanInjective st) (unit : k.key.unit = u) (span : k.key.span = sp) :
    SignatureSupport k st :=
  h.inputs inj unit span

/-- Model resolution sees only the list of model items. Restrict
the file to exactly this projection to reuse the inheritance proof
without demanding support for the bodies of omitted impls. -/
private theorem supportedModel {file : File} {rm}
    (items : ∀ x ∈ file.items, EntryInputs (k.home 0) x)
    (ok : Check.resolveModel file m = .ok rm) : Good k rm := by
  let project : Item → Option ModelItem := fun | .model x => some x | _ => none
  let models := file.items.filterMap project
  let only : File := ⟨models.map Item.model⟩
  have good : Good (k.home 0) only := by
    intro x mem
    obtain ⟨y,member,rfl⟩ := List.mem_map.mp mem
    obtain ⟨z,present,hit⟩ := List.mem_filterMap.mp member
    cases z <;> cases hit
    exact (items _ present).1
  have same : only.items.filterMap project = file.items.filterMap project := by
    change (models.map Item.model).filterMap project = models
    simp [List.filterMap_map,Function.comp_def,project]
  apply Good.resolveModel (m := m) good
  unfold Check.resolveModel
  erw [same]
  exact ok

/-- The resolved model and the imported givens are available at the
source of the interval without a whole-file body premise. -/
theorem SignatureSupport.resolved (sig : SignatureSupport k st) (run : History g m st) :
    Good k st.model ∧ ∀ j, Good (k.home j) st.units[j]!.used := by
  have start := run.input
  rw [recordingStartOfStable (w := run) (resolvedInputStability run)] at start
  suffices ∀ {s : St}, resolve g m = .ok s → SignatureSupport k s →
      Good k s.model ∧ ∀ j, Good (k.home j) s.units[j]!.used from
    this (s := BodyEntry.recordingStart st) start sig
  intro s src support
  unfold resolve at src
  split at src <;> try contradiction
  obtain ⟨_,_,a⟩ := bindResult src
  obtain ⟨_,_,b⟩ := bindResult a
  obtain ⟨⟨f,_⟩,_,c⟩ := bindResult b
  obtain ⟨rm,model,d⟩ := bindResult c
  obtain ⟨us,units,last⟩ := bindResult d
  cases last
  have link := linked units
  constructor
  · exact supportedModel (file := f) (by rw [← link.entry]; exact support 0) model
  · intro j
    change Good (k.home j) us[j]!.used
    by_cases lt : j < us.size
    · rintro ⟨item,i⟩ hit
      obtain ⟨_,mem,_⟩ := link.origin j lt item i hit
      exact (support i (.use item) mem).1
    · rw [getElem!_neg us j lt]
      exact Good.none

theorem SignatureSupport.registries (sig : SignatureSupport k st) (idx : Indexed st s) :
    (∀ name xs, s.genericImpls.get? name = some xs →
      ∀ j i, (j,i) ∈ xs → Signatures (k.home j) i) ∧
    (∀ j i, (j,i) ∈ s.builtinImpls → Signatures (k.home j) i) := by
  have good (j i) (src : Stamped st j i) : Signatures (k.home j) i :=
    sig j (.impl i) src.1.2
  exact ⟨fun name xs hit j i mem => good j i (idx.1 name xs hit j i mem),
    fun j i mem => good j i (idx.2.1 j i mem)⟩

/-- The source inventory includes free functions, derived methods
and impl methods. Only their parameter and result types are needed
to check signatures, even for a formula-shaped impl method. -/
theorem SignatureSupport.source (sig : SignatureSupport k st) (mem : f ∈ sourceFns st u) :
    Good (k.home u) f.params ∧ Good (k.home u) f.ret := by
  obtain ⟨x,item,fn⟩ := List.mem_flatMap.mp mem
  have input := sig u x item
  cases x <;> simp only [functions,List.mem_singleton,List.not_mem_nil] at fn
  case fn =>
    subst f
    have h := Good.Item_fn input
    exact ⟨h.1,h.2.1⟩
  case struct =>
    have h := Good.derived (Good.Item_struct input) f fn
    exact ⟨h.1,h.2.1⟩
  case impl i =>
    have h : Signatures (k.home u) i := input
    exact h.2 f fn

/-- A direct header can also supply an executable formula body.
Membership in the source inventory alone would not suffice. -/
theorem SignatureSupport.header (sig : SignatureSupport k st)
    (bodies : RegisteredBodySupport k st) (listed : Listed st u f) :
    Good (k.home u) f := by
  have parts := sig.source ((fromFile st u).subset listed)
  exact ⟨parts.1,parts.2,fun _ => bodies u f listed⟩

/-- The declaration loop reads headers before the complete callable
table exists. The source, names and generic structs already agree. -/
theorem SignatureSupport.fnItems {hs : List Header}
    (sig : SignatureSupport k st) (bodies : RegisteredBodySupport k st)
    (env : Pass.Env s st) (run : Check.fnItems.run s = .ok (hs,t)) :
    t = s ∧ Good (k.home s.cur) hs := by
  rw [Pass.itemsRun] at run
  cases run
  refine ⟨rfl,?_⟩
  intro h mem
  have listed : Listed st s.cur h.2.2 := by
    rw [Listed,env.itemsEq]
    exact List.mem_map_of_mem (f := fun x : Header => x.2.2) mem
  exact ⟨fun _ _ => trivial,fun _ _ => trivial,sig.header bodies listed⟩

/-- Project the header proof to the actual direct schedule. No
formula-shaped pending method can enter via this projection. -/
theorem SignatureSupport.direct (sig : SignatureSupport k st)
    (bodies : RegisteredBodySupport k st) (p : Phases w) {v : Visit} (mem : v ∈ p.direct) :
    Good (k.home (home v.job)) v.job.item := by
  have jobs := Pass.direct p.calls
  have env := jobs.effect.toEffect.env.trans (Pass.logs p).1.env
  have pos := List.mem_map_of_mem (f := Visit.job) mem
  rw [jobs.jobs,← env.slotsEq] at pos
  obtain ⟨_,slot,job⟩ := List.mem_map.mp pos
  obtain ⟨u,_,found⟩ := List.mem_flatMap.mp slot
  obtain ⟨h,listed,rfl⟩ := List.mem_map.mp found
  rw [← job]
  exact sig.header bodies (List.mem_map_of_mem (f := fun x : Header => x.2.2) listed)

theorem SignatureSupport.method (sig : SignatureSupport k st) (src : Origin st u f) :
    Good (k.home u) f.params ∧ Good (k.home u) f.ret := by
  obtain ⟨i,⟨⟨_,item⟩,_⟩,mem⟩ := src
  have support : Signatures (k.home u) i := sig u (.impl i) item
  exact support.2 f mem

theorem SignatureSupport.pending (sig : SignatureSupport k st) (idx : Indexed st s)
    {job : Check.Pending} (mem : job ∈ s.pending) :
    Good (k.home job.unit) job.item.params ∧ Good (k.home job.unit) job.item.ret :=
  sig.method (idx.2.2.1 job mem)

theorem SignatureSupport.generated (sig : SignatureSupport k st) (p : Phases w)
    {v : Visit} (mem : v ∈ w.visits) (gen : Slots.generated v.job = true) :
    Good (k.home (home v.job)) v.job.item.params ∧ Good (k.home (home v.job)) v.job.item.ret :=
  sig.method ((schedule p (registered p)).2 _ (generatedMember p mem gen))

theorem FormulaOverlap.registeredBodySupport (h : FormulaOverlap st key u sp)
    (inj : BodyLimits.SpanInjective st) (unit : k.key.unit = u) (span : k.key.span = sp) :
    RegisteredBodySupport k st := by
  intro j f listed
  apply child.block (d := checkDepth)
  intro live
  have eq : j = u := live.1.trans unit
  subst j
  change Slots.Apart k.key.span (bodySites f)
  rw [span]
  exact h.headers inj listed

theorem RegisteredBodySupport.table {calls} (bodies : RegisteredBodySupport k st)
    (known : Formulas st calls) : Good k calls := by
  intro name c hit
  cases c <;> try trivial
  case formula f fair j => exact bodies j f (known name f fair j hit)

theorem FormulaOverlap.directWritesApart (h : FormulaOverlap st key u sp)
    (p : Phases w) (uniq : Pass.Unique st) (unit : k.key.unit = u) (span : k.key.span = sp) :
    DirectWritesApart k w := by
  intro v mem q hit direct same
  rw [span]
  exact h.apart (lines p uniq mem) direct (same.trans unit) hit

theorem DirectWritesApart.body (apart : DirectWritesApart k w)
    {v : Visit} (mem : v ∈ w.visits) {q : BodyHistory.Block} (hit : blockAt v = some q)
    (direct : Slots.generated v.job = false) : Good (k.home (home v.job)) q.item.body := by
  apply child.block (d := checkDepth)
  intro live
  exact apart v mem q hit direct live.1

/-- The local scope is entered after owner resolution. The lookup
and parameter checks preserve its unit. Instance dispatch marks the
block as keyed even when its span matches an ordinary address. -/
theorem blockMode {v : Visit} {q : BodyHistory.Block} (hit : blockAt v = some q) :
    q.start.cur = home v.job ∧
    (Slots.generated v.job = true → (Mode.ofState q.start).owner = some q.key) := by
  obtain ⟨_,_,z,key,entered⟩ := blockEntry hit
  constructor
  · have keep : Pass.Effect true (v.job.localState v.before) z := by
      refine Pass.Safe.run ?_ key
      cases v.job <;> unfold Job.key <;> checker_effect
    exact (Pass.entered entered).2.2.1.trans (keep.cur.trans (by cases v.job <;> rfl))
  · unfold enter at entered
    obtain ⟨⟨_,_⟩,_,rest⟩ := bindResult entered
    obtain ⟨⟨_,_⟩,_,last⟩ := bindResult rest
    cases last
    cases v.job <;> intro gen
    · contradiction
    · rfl

/-- Ordinary frame support for every committed body, with its actual
recording mode. The ordinary/direct case uses source disjointness,
while queued jobs cannot write in that namespace. -/
theorem DirectWritesApart.committed (apart : DirectWritesApart k w)
    (plain : k.key.owner = none) {v : Visit} (mem : v ∈ w.visits)
    {q : BodyHistory.Block} (hit : blockAt v = some q) :
    Good (⟨k.key, Mode.ofState q.start⟩ : Focus) q.item.body := by
  obtain ⟨unit,keyed⟩ := blockMode hit
  apply child.block (d := checkDepth)
  rintro ⟨cur,owner⟩
  cases gen : Slots.generated v.job with
  | false => exact apart v mem q hit gen (unit.symm.trans cur)
  | true => exact False.elim (Option.some_ne_none q.key ((keyed gen).symm.trans (owner.trans plain)))

end

/-- At a formula lookup, only actual direct headers supply a body.
The omitted method's return syntax therefore cannot cause a read of
its body through the callable table. -/
theorem FormulaOverlap.calls {key sp} {k : Focus} (h : FormulaOverlap st key u sp)
    (inj : BodyLimits.SpanInjective st) (idx : Indexed st s)
    (unit : k.key.unit = u) (span : k.key.span = sp) : Good k s.callables := by
  exact (h.registeredBodySupport inj unit span).table idx.2.2.2

theorem FormulaOverlap.beforeModel {key sp} {k : Focus} {g m} {w : History g m st}
    (h : FormulaOverlap st key u sp) (inj : BodyLimits.SpanInjective st) (p : Phases w)
    (unit : k.key.unit = u) (span : k.key.span = sp) : Good k p.defined.callables :=
  h.calls inj (firstDrain p (registered p)).1 unit span

theorem FormulaOverlap.registries {key sp} {k : Focus} (h : FormulaOverlap st key u sp)
    (inj : BodyLimits.SpanInjective st) (idx : Indexed st s)
    (unit : k.key.unit = u) (span : k.key.span = sp) :
    (∀ name xs, s.genericImpls.get? name = some xs →
      ∀ j i, (j,i) ∈ xs → Signatures (k.home j) i) ∧
    (∀ j i, (j,i) ∈ s.builtinImpls → Signatures (k.home j) i) := by
  exact (h.signatureSupport inj unit span).registries idx

section
variable {sp : Span} {k : Focus}

/-- For a formula-shaped method returning (x + y) + z, the shared file
predicate rejects the ordinary address of the first addition, even
when the checker never registers that method as a formula. -/
theorem prefixExcludesFiles {imp : ImplItem} {f : FnItem} {x y z : Expr} {outer block : Span}
    (source : Item.impl imp ∈ st.units[u]!.file.items)
    (method : f ∈ imp.items) (form : Pass.formulaClass f ≠ none)
    (body : f.body = .mk [] (.mk (.binary .add (.mk (.binary .add x y) sp) z) outer) block)
    (unit : k.key.unit = u) (span : k.key.span = sp) (plain : k.key.owner = none) :
    ¬ Files k st.units := by
  intro files
  have file := Good.file (files u)
  have safe := Good.Item_impl (Good.fileItems file _ source)
  have fn : Good (k.home u) f := safe.2 f method
  have tail := fn.2.2 form
  rw [body] at tail
  have pair := Good.ofMk (Good.unwrapBlock tail).2
  have left : Good (k.home u) (Expr.mk (.binary .add x y) sp) := pair.1
  exact Good.span left (by intro eq; cases eq) ⟨unit.symm,plain.symm⟩ span.symm

theorem prefixExcludesStart {imp : ImplItem} {f : FnItem} {x y z : Expr} {outer block : Span}
    {g m} (w : History g m st)
    (source : Item.impl imp ∈ st.units[u]!.file.items)
    (method : f ∈ imp.items) (form : Pass.formulaClass f ≠ none)
    (body : f.body = .mk [] (.mk (.binary .add (.mk (.binary .add x y) sp) z) outer) block)
    (unit : k.key.unit = u) (span : k.key.span = sp) (plain : k.key.owner = none) :
    ¬ Slots.State (k.home 0) w.source := by
  intro state
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at state
  exact prefixExcludesFiles (k := k.home 0) source method form body unit span plain state.files

end

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Registry
