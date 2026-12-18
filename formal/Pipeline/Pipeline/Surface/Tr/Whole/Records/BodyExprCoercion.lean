import Pipeline.Surface.Tr.Whole.Records.BodyExprLexical
import Pipeline.Surface.Tr.Whole.Records.BodyExprWrites

/-! F0019, #440. Carry the source of each coercion through checker calls,
including a declaration reached while resolving a constant or an alias. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Coercion
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
open BodyHistory (bindRun)
open Lexical (Keeps seq)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Flattened if-expressions record joined types at intermediate spans.
Insertion preserves coverage even if a keyed type was already present. -/
theorem joinedPlain {s : St} {sp : Span} {ty : Check.Ty} (h : CoercionsTyped s) :
    CoercionsTyped { s with
      tyAt := s.tyAt.insert (s.cur,sp.lo,sp.hi) ty,
      typeClash := s.afterType .expression none sp ty } := by
  refine ⟨fun k mem => ?_,h.2⟩
  exact Std.HashMap.mem_insert.mpr (.inr (h.1 k mem))

theorem joinedKeyed {s : St} {key : String} {sp : Span} {ty : Check.Ty} (h : CoercionsTyped s) :
    CoercionsTyped { s with
      monoTy := s.monoTy.insertIfNew (key,s.cur,sp.lo,sp.hi) ty,
      typeClash := s.afterType .expression (some key) sp ty } := by
  refine ⟨h.1,fun k mem => ?_⟩
  exact Std.HashMap.mem_insertIfNew.mpr (.inr (h.2 k mem))

open Lean Elab Tactic in
private def recorded (g : MVarId) : TacticM Unit := do
  if (← observing? g.assumption).isSome then return
  let gs ← g.applyConst ``joinedPlain <|> g.applyConst ``joinedKeyed
  for goal in gs do goal.assumption

open Lean Elab Tactic in
elab "coercion_effect" : tactic => do
  let g ← getMainGoal
  Lexical.preserveProof ((``CoercionsTyped).getPrefix ++ `Coercion.Safe) recorded g
  replaceMainGoal []

local notation "Typed" => Keeps CoercionsTyped

theorem Safe.bind {name ty plain} : Typed (Check.bind name ty plain) := by
  unfold Check.bind; coercion_effect

theorem Safe.enter : Typed Check.enter := by
  unfold Check.enter; coercion_effect

theorem Safe.leave : Typed Check.leave := by
  unfold Check.leave; coercion_effect

variable {α : Type} {f : M α}

theorem Safe.scope (h : Typed f) : Typed (Check.scope f) := by
  unfold Check.scope; coercion_effect

theorem Safe.inUnit {u} (h : Typed f) : Typed (Check.inUnit u f) := by
  unfold Check.inUnit; coercion_effect

theorem Safe.withBody {b} (h : Typed f) : Typed (Check.withBody b f) := by
  unfold Check.withBody; coercion_effect

theorem Safe.withSelfTy {t} (h : Typed f) : Typed (Check.withSelfTy t f) := by
  unfold Check.withSelfTy; coercion_effect

theorem Safe.withSubst {sub} (h : Typed f) : Typed (Check.withSubst sub f) := by
  unfold Check.withSubst; coercion_effect

theorem Safe.inDeclaration {u sub} (h : Typed f) : Typed (Check.inDeclaration u sub f) := by
  unfold Check.inDeclaration; coercion_effect

/-- A successful value check obtains its source type from the
body at the smaller checker depth. -/
theorem checkedExpr {d x w} (body : Typed (Check.exprBodyAt d x w)) :
    Typed (Check.exprAt (d+2) x w) := by
  intro s pre v t run
  obtain ⟨i,raw,a,depth,trace⟩ := traceExpr run
  cases Nat.add_right_cancel depth
  exact trace.coercions (body pre trace.body)

theorem checkedInner {d x w} (body : Typed (Check.exprBodyAt d x w)) :
    Typed (Check.exprInnerAt (d+1) x w) := by
  intro s pre v t run
  obtain ⟨_,ok⟩ := innerRun run
  exact ((body pre ok).inner ok run).1

theorem Safe.discard {α : Type} {f : M α} (h : Typed f) : Typed (discard f) :=
  seq h fun _ => Lexical.ret

/-- The extra expected-value check in literal membership always requests Int.
Neither a narrowing write nor a conversion is possible at that target. -/
theorem Safe.expectedV x v : Typed (Check.expectedV x v (some .int)) := by
  intro s pre y z run
  have ok := (expectedResult run).1 .int rfl
  have lit : Check.narrowsToNat v.ty .int = false := by cases v.ty <;> rfl
  have no : Check.needsCoerce v.ty .int = false := by cases v.ty <;> rfl
  simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
  simp only [Check.expectTy,ok,↓reduceIte,pure_bind,lit,no,Bool.false_and,
    show (Check.Ty.int == Check.Ty.nat) = false by rfl,Bool.false_eq_true] at run
  repeat' first
    | split at run
    | (cases run; exact pre)
    | simp only [StateT.run_bind,StateT.run_get,pure_bind] at run

theorem Safe.unit : Typed (Check.unit) := by unfold Check.unit; coercion_effect

theorem Safe.noteRes a b : Typed (Check.noteRes a b) := by unfold Check.noteRes; coercion_effect

theorem Safe.notePat a b : Typed (Check.notePat a b) := by unfold Check.notePat; coercion_effect

theorem Safe.q a : Typed (Check.q a) := by unfold Check.q; coercion_effect

theorem Safe.scopedPath a : Typed (Check.scopedPath a) := by unfold Check.scopedPath; coercion_effect

theorem Safe.qualify a : Typed (Check.qualify a) := by unfold Check.qualify; coercion_effect

theorem Safe.defOf a : Typed (Check.defOf a) := by unfold Check.defOf; coercion_effect

theorem Safe.showTy (t : Check.Ty) : Typed (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy]
  all_goals coercion_effect

theorem Safe.showQ a : Typed (Check.showQ a) := by unfold Check.showQ; coercion_effect

theorem Safe.scalarType? a : Typed (Check.scalarType? a) := by unfold Check.scalarType?; coercion_effect

theorem Safe.bvWant a b c : Typed (Check.bvWant a b c) := by unfold Check.bvWant; coercion_effect

theorem Safe.structFields a : Typed (Check.structFields a) := by unfold Check.structFields; coercion_effect

theorem Safe.variantCtors a : Typed (Check.variantCtors a) := by unfold Check.variantCtors; coercion_effect

theorem Safe.defName? a : Typed (Check.defName? a) := by unfold Check.defName?; coercion_effect

theorem Safe.expectTy a b c : Typed (Check.expectTy a b c) := by unfold Check.expectTy; coercion_effect

theorem Safe.lookup a : Typed (Check.lookup a) := by unfold Check.lookup; coercion_effect

theorem Safe.addRef a : Typed (Check.addRef a) := by unfold Check.addRef; coercion_effect

theorem Safe.addStep a : Typed (Check.addStep a) := by unfold Check.addStep; coercion_effect

theorem Safe.text (d : Nat) (e : Expr) : Typed (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; coercion_effect; done)
          | (simp only [Check.boundText.text]; coercion_effect)

theorem Safe.boundText a b : Typed (Check.boundText a b) := by unfold Check.boundText; coercion_effect

theorem Safe.go (t : Check.Ty) (xs : List Nat) (n : Nat) : Typed (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> coercion_effect

theorem Safe.finite a : Typed (Check.finite a) := by unfold Check.finite; coercion_effect

theorem Safe.methodKey a b c : Typed (Check.methodKey a b c) := by unfold Check.methodKey; coercion_effect

theorem Safe.heads a : Typed (Check.heads a) := by unfold Check.heads; coercion_effect

theorem Safe.uncoveredAt (n : Nat) ts rows : Typed (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> coercion_effect

theorem Safe.uncovered xs ys : Typed (Check.uncovered xs ys) := by unfold Check.uncovered; coercion_effect

theorem Safe.missing a b : Typed (Check.missing a b) := by unfold Check.missing; coercion_effect

theorem Safe.exhaustive a b c : Typed (Check.exhaustive a b c) := by unfold Check.exhaustive; coercion_effect

theorem Safe.usedCtor a : Typed (Check.usedCtor a) := by unfold Check.usedCtor; coercion_effect

theorem Safe.usedCtorPath a : Typed (Check.usedCtorPath a) := by unfold Check.usedCtorPath; coercion_effect

theorem Safe.needsContextAt (n : Nat) e : Typed (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> coercion_effect

theorem Safe.needsContext a : Typed (Check.needsContext a) := by unfold Check.needsContext; coercion_effect

theorem Safe.positional a : Typed (Check.positional a) := by unfold Check.positional; coercion_effect

theorem Safe.derivedField a b : Typed (Check.derivedField a b) := by unfold Check.derivedField; coercion_effect

theorem Safe.structPattern a b c d e f : Typed (Check.structPattern a b c d e f) := by unfold Check.structPattern; coercion_effect

theorem Safe.resultTy a b : Typed (Check.resultTy a b) := by unfold Check.resultTy; coercion_effect

theorem Safe.pairCheckedV a b c : Typed (Check.pairCheckedV a b c) := by unfold Check.pairCheckedV; coercion_effect

/-- One preservation proof for each function in the mutual checker. -/
structure Step (n : Nat) : Prop where
  tyAt : ∀ a, Typed (Check.tyAt n a)
  namedTypeAt : ∀ a, Typed (Check.namedTypeAt n a)
  bareAliasStepAt : ∀ a, Typed (Check.bareAliasStepAt n a)
  typeNamedAt : ∀ a b, Typed (Check.typeNamedAt n a b)
  boundConstAt : ∀ a b, Typed (Check.boundConstAt n a b)
  constTyAt : ∀ a b, Typed (Check.constTyAt n a b)
  exprAt : ∀ a b, Typed (Check.exprAt n a b)
  exprInnerAt : ∀ a b, Typed (Check.exprInnerAt n a b)
  exprBodyAt : ∀ a b, Typed (Check.exprBodyAt n a b)
  sameTypeAt : ∀ a b, Typed (Check.sameTypeAt n a b)
  pathExprAt : ∀ a b, Typed (Check.pathExprAt n a b)
  resolveCtorAt : ∀ a b, Typed (Check.resolveCtorAt n a b)
  structExprAt : ∀ a b c d e f, Typed (Check.structExprAt n a b c d e f)
  callArgsAt : ∀ a b c d, Typed (Check.callArgsAt n a b c d)
  callExprAt : ∀ a b c d, Typed (Check.callExprAt n a b c d)
  defKey?At : ∀ a, Typed (Check.defKey?At n a)
  methodExprAt : ∀ a b c d, Typed (Check.methodExprAt n a b c d)
  binaryAt : ∀ a b c d e, Typed (Check.binaryAt n a b c d e)
  defaultBinaryAt : ∀ a b c d e, Typed (Check.defaultBinaryAt n a b c d e)
  typedChainAt : ∀ a b c d e, Typed (Check.typedChainAt n a b c d e)
  binaryValuesAt : ∀ a b c d, Typed (Check.binaryValuesAt n a b c d)
  pairAt : ∀ a b, Typed (Check.pairAt n a b)
  pairRhsAt : ∀ a b, Typed (Check.pairRhsAt n a b)
  ifExprAt : ∀ a b, Typed (Check.ifExprAt n a b)
  blockAt : ∀ a b, Typed (Check.blockAt n a b)
  letPatternAt : ∀ a b c, Typed (Check.letPatternAt n a b c)
  domainWantAt : ∀ a b, Typed (Check.domainWantAt n a b)
  valueDomainAt : ∀ a b c, Typed (Check.valueDomainAt n a b c)
  bindersAt : ∀ a b, Typed (Check.bindersAt n a b)
  namesAt : ∀ a b, Typed (Check.namesAt n a b)
  mapOfAt : ∀ a b c d e, Typed (Check.mapOfAt n a b c d e)
  patternAt : ∀ a b c, Typed (Check.patternAt n a b c)
  actionCallAt : ∀ a, Typed (Check.actionCallAt n a)
  stepBlockAt : ∀ a b, Typed (Check.stepBlockAt n a b)
  stepStmtAt : ∀ a, Typed (Check.stepStmtAt n a)
  stepBranchAt : ∀ a b, Typed (Check.stepBranchAt n a b)
  stepAt : ∀ a b, Typed (Check.stepAt n a b)
  instGenericAt : ∀ a b c, Typed (Check.instGenericAt n a b c)
  instTysAt : ∀ a b c, Typed (Check.instTysAt n a b c)
  matchPatAt : ∀ a b c d e, Typed (Check.matchPatAt n a b c d e)
  declareMonoAt : ∀ a b c, Typed (Check.declareMonoAt n a b c)
  stampImplAt : ∀ u i o sub, Typed (Check.stampImplAt n u i o sub)
  ensureMonoAt : ∀ a, Typed (Check.ensureMonoAt n a)
  pureMethodAt : ∀ a b, Typed (Check.pureMethodAt n a b)
  selfCallAt : ∀ a b c d e, Typed (Check.selfCallAt n a b c d e)

private theorem boundWrite {s y k z p name}
    (hit : (liftM (Check.recordBound s p name) : M _).run s = .ok ((k,z),y))
    (pre : CoercionsTyped s) : CoercionsTyped z := by
  cases h : Check.recordBound s p name with
  | error d => rw [h] at hit; contradiction
  | ok val =>
    obtain ⟨key,t⟩ := val
    rw [h] at hit
    cases hit
    unfold Check.recordBound at h
    dsimp only at h
    repeat' first | split at h | contradiction | (cases h; exact pre)

private theorem advance_boundConstAt {n} (ih : Step n) e dec :
    Typed (Check.boundConstAt (n+1) e dec) := by
  rw [Check.boundConstAt.eq_def]
  dsimp only
  apply seq (Safe.withBody (ih.exprAt _ _))
  intro v
  split <;> apply seq
  all_goals try coercion_effect
  all_goals
    intro name s pre key t ok
    rw [StateT.run_bind,StateT.run_get,pure_bind] at ok
    dsimp only at ok
    obtain ⟨⟨k,z⟩,y,hit,rest⟩ := bindRun ok
    cases rest
    exact boundWrite hit pre

private theorem advance_exprAt {n} (ih : ∀ m < n, Step m) x w :
    Typed (Check.exprAt (n+1) x w) := by
  cases n with
  | zero =>
    intro s pre v t run
    rw [Check.exprAt] at run
    obtain ⟨_,_,bad,_⟩ := bindRun run
    rw [Check.exprInnerAt] at bad
    contradiction
  | succ i => exact checkedExpr ((ih i (by omega)).exprBodyAt x w)

open Lean Elab Tactic in
elab "coercion_step" : tactic => do
  let op := (← getMainTarget).appArg!.getAppFn.constName!
  let eq := mkIdent (op ++ `eq_def)
  evalTactic (← `(tactic| (rw [$eq:ident]; try dsimp -zeta only)))
  evalTactic (← `(tactic| coercion_effect))

/-- Successful expression checks preserve the source of each conversion.
The full check descends twice to reach the body before the two writes. -/
theorem step (n : Nat) : Step n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => constructor <;> intros <;> coercion_step
    | succ n =>
      have prev := ih n (by omega)
      have smaller : ∀ m < n, Step m := fun m lt => ih m (by omega)
      constructor <;> intros
      case exprAt => apply advance_exprAt smaller
      case exprInnerAt => apply checkedInner; apply prev.exprBodyAt
      case boundConstAt => apply advance_boundConstAt prev
      all_goals coercion_step

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Coercion
