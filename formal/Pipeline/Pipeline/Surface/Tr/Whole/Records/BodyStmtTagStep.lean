import Pipeline.Surface.Tr.Whole.Records.BodyStmtTagQueries

/-! F0019, #440. Carry tag validity through the mutually recursive checker.
Range bounds can themselves call the expression checker, and expressions
can trigger type specialization through method dispatch. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
open _root_.Surface
open BodyExpr.Lexical (Keeps seq)
open BodyHistory (bindRun)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

structure Step (n : Nat) : Prop where
  tyAt : ∀ t, Keeps Valid (Check.tyAt n t)
  namedTypeAt : ∀ name, Keeps Valid (Check.namedTypeAt n name)
  bareAliasStepAt : ∀ t, Keeps Valid (Check.bareAliasStepAt n t)
  typeNamedAt : ∀ key name, Keeps Valid (Check.typeNamedAt n key name)
  boundConstAt : ∀ e minusOne, Keeps Valid (Check.boundConstAt n e minusOne)
  constTyAt : ∀ key span, Keeps Valid (Check.constTyAt n key span)
  exprAt : ∀ e want, Keeps Valid (Check.exprAt n e want)
  exprInnerAt : ∀ e want, Keeps Valid (Check.exprInnerAt n e want)
  exprBodyAt : ∀ e want, Keeps Valid (Check.exprBodyAt n e want)
  sameTypeAt : ∀ items want, Keeps Valid (Check.sameTypeAt n items want)
  pathExprAt : ∀ p want, Keeps Valid (Check.pathExprAt n p want)
  resolveCtorAt : ∀ p want, Keeps Valid (Check.resolveCtorAt n p want)
  structExprAt : ∀ p targs fields base want span, Keeps Valid (Check.structExprAt n p targs fields base want span)
  callArgsAt : ∀ args params name span, Keeps Valid (Check.callArgsAt n args params name span)
  callExprAt : ∀ callee args want span, Keeps Valid (Check.callExprAt n callee args want span)
  defKey?At : ∀ t, Keeps Valid (Check.defKey?At n t)
  methodExprAt : ∀ recv m args span, Keeps Valid (Check.methodExprAt n recv m args span)
  binaryAt : ∀ op lhs rhs want span, Keeps Valid (Check.binaryAt n op lhs rhs want span)
  defaultBinaryAt : ∀ op lhs rhs want span, Keeps Valid (Check.defaultBinaryAt n op lhs rhs want span)
  typedChainAt : ∀ op lhs rhs want span, Keeps Valid (Check.typedChainAt n op lhs rhs want span)
  binaryValuesAt : ∀ op l r span, Keeps Valid (Check.binaryValuesAt n op l r span)
  pairAt : ∀ lhs rhs, Keeps Valid (Check.pairAt n lhs rhs)
  pairRhsAt : ∀ l rhs, Keeps Valid (Check.pairRhsAt n l rhs)
  ifExprAt : ∀ root want, Keeps Valid (Check.ifExprAt n root want)
  blockAt : ∀ b want, Keeps Valid (Check.blockAt n b want)
  letPatternAt : ∀ p t plain, Keeps Valid (Check.letPatternAt n p t plain)
  domainWantAt : ∀ d elemWant, Keeps Valid (Check.domainWantAt n d elemWant)
  valueDomainAt : ∀ s elemWant seq, Keeps Valid (Check.valueDomainAt n s elemWant seq)
  bindersAt : ∀ bs seq, Keeps Valid (Check.bindersAt n bs seq)
  namesAt : ∀ bs whose, Keeps Valid (Check.namesAt n bs whose)
  mapOfAt : ∀ key value bs want span, Keeps Valid (Check.mapOfAt n key value bs want span)
  patternAt : ∀ p t bound, Keeps Valid (Check.patternAt n p t bound)
  actionCallAt : ∀ e, Keeps Valid (Check.actionCallAt n e)
  stepBlockAt : ∀ b state, Keeps Valid (Check.stepBlockAt n b state)
  stepStmtAt : ∀ s, Keeps Valid (Check.stepStmtAt n s)
  stepBranchAt : ∀ e state, Keeps Valid (Check.stepBranchAt n e state)
  stepAt : ∀ e state, Keeps Valid (Check.stepAt n e state)
  instGenericAt : ∀ key args span, Keeps Valid (Check.instGenericAt n key args span)
  instTysAt : ∀ key tys span, Keeps Valid (Check.instTysAt n key tys span)
  matchPatAt : ∀ u params pat t sub, Keeps Valid (Check.matchPatAt n u params pat t sub)
  declareMonoAt : ∀ key owner f, Keeps Valid (Check.declareMonoAt n key owner f)
  stampImplAt : ∀ u imp owner sub, Keeps Valid (Check.stampImplAt n u imp owner sub)
  ensureMonoAt : ∀ id, Keeps Valid (Check.ensureMonoAt n id)
  pureMethodAt : ∀ t name, Keeps Valid (Check.pureMethodAt n t name)
  selfCallAt : ∀ r m key args span, Keeps Valid (Check.selfCallAt n r m key args span)

/-- The state returned by the bound ledger is explicitly reinstalled.
Both a cache hit and a new entry retain the type table. -/
private theorem bound {n} (prev : Step n) e dec :
    Keeps Valid (Check.boundConstAt (n+1) e dec) := by
  rw [Check.boundConstAt.eq_def]
  dsimp only
  apply seq (Safe.withBody (prev.exprAt _ _))
  intro v
  split <;> apply seq
  all_goals try tag_effect
  all_goals
    intro name s pre key t ok
    rw [StateT.run_bind,StateT.run_get,pure_bind] at ok
    dsimp only at ok
    obtain ⟨⟨k,z⟩,y,hit,rest⟩ := bindRun ok
    cases rest
    generalize h : Check.recordBound s _ _ = result at hit
    cases result with
    | error => contradiction
    | ok val =>
      obtain ⟨_,_⟩ := val
      cases hit
      unfold Check.recordBound at h
      dsimp only at h
      repeat' first | split at h | contradiction | (cases h; exact pre)

open Lean Elab Tactic in
scoped elab "tag_step" : tactic => do
  let op := (← getMainTarget).appArg!.getAppFn.constName!
  let eq := mkIdent (op ++ `eq_def)
  evalTactic (← `(tactic| (rw [$eq:ident]; try dsimp -zeta only)))
  evalTactic (← `(tactic| tag_effect))

theorem step (n : Nat) : Step n := by
  induction n with
  | zero => constructor <;> intros <;> tag_step
  | succ n prev =>
    constructor <;> intros
    case instTysAt => apply instTysAt prev.tyAt
    case boundConstAt => apply bound prev
    all_goals tag_step

theorem Safe.ty a : Keeps Valid (Check.ty a) := (step _).tyAt a
theorem Safe.namedType a : Keeps Valid (Check.namedType a) := (step _).namedTypeAt a

theorem Safe.defineTypes : Keeps Valid Check.defineTypes :=
  Tags.defineTypes Safe.ty Safe.namedType

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
