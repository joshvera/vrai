import Pipeline.Surface.Tr.Whole.Records.BodyRecordWant
import Pipeline.Surface.Tr.Whole.Records.BodyRecordPublication

/-! F0019, #440. Run the conversion-source invariant over the same
mutual checker inventory used for declaration publication. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
open BodyExpr

namespace WantRun

private abbrev Stable {α : Type} (f : M α) := BodyExpr.Lexical.Keeps ConversionSources f

variable {α : Type} {f : M α}

private theorem pattern {sp t} : Stable (Check.notePat sp t) := by
  rintro s pre ⟨⟩ z run
  exact pre.pattern run

-- Literal membership also calls expectedV outside exprAt, but it
-- requests Int and therefore cannot write a conversion or narrow.
private theorem probe {x v} : Stable (Check.expectedV x v (some .int)) := by
  intro s pre y z run
  have ok := (BodyExpr.expectedResult run).1 .int rfl
  have lit : Check.narrowsToNat v.ty .int = false := by cases v.ty <;> rfl
  have no : Check.needsCoerce v.ty .int = false := by cases v.ty <;> rfl
  simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
  simp only [Check.expectTy,ok,↓reduceIte,pure_bind,lit,no,Bool.false_and,
    show (Check.Ty.int == Check.Ty.nat) = false by rfl,Bool.false_eq_true] at run
  repeat' first
    | split at run
    | (cases run; exact pre)
    | simp only [StateT.run_bind,StateT.run_get,pure_bind] at run

private theorem discardResult (h : Stable f) : Stable (Functor.discard f) := by
  change Stable ((fun _ => PUnit.unit) <$> f)
  rw [← bind_pure_comp]
  exact BodyExpr.Lexical.seq h fun _ => BodyExpr.Lexical.ret

private theorem bound {s : St} {payload name}
    (ok : ConversionSources s) : Stable (do
      let (key,after) ← liftM <| Check.recordBound s payload name
      set after
      return key : M String) := by
  intro b pre a z run
  obtain ⟨⟨_,_⟩,_,hit,next⟩ := bindRun run
  cases next
  cases eq : Check.recordBound s payload name with
  | error _ => rw [eq] at hit; contradiction
  | ok p =>
    rw [eq] at hit
    cases hit
    unfold Check.recordBound at eq
    dsimp only at eq
    split at eq
    · contradiction
    split at eq
    · split at eq <;> first | contradiction | (cases eq; exact ok)
    · cases eq; exact ok

open Lean Meta Elab Tactic
open BodyExpr.Lexical

private def write (g : MVarId) : TacticM Unit := do
  if (← observing? g.assumption).isSome then return
  let goals ← g.applyConst ``ConversionSources.joinPlain <|> g.applyConst ``ConversionSources.joinKeyed
  for m in goals do m.assumption

private def action (g : MVarId) (e : Lean.Expr) (n : Name) :
    TacticM (Option (List MVarId)) := do
  if n == ``Bind.bind && e.appFn!.appArg!.isAppOf ``liftM then
    return some (← g.applyConst ``bound)
  let rule ← match n with
    | ``Bind.bind => pure <| if e.appFn!.appArg!.isAppOf ``MonadState.get then ``Lexical.read else ``seq
    | ``Functor.discard => pure ``discardResult
    | ``Pure.pure => pure ``ret
    | ``MonadState.get => pure ``query
    | ``MonadStateOf.set => pure ``replaceState
    | ``MonadExcept.throw | ``Check.err | ``Check.bad => pure ``Lexical.failure
    | ``MonadExcept.tryCatch => pure ``attempt
    | ``ite => pure ``either
    | ``dite => pure ``dependent
    | ``modify => pure ``changeState
    | ``Check.notePat => pure ``pattern
    | ``Check.expectedV => pure ``probe
    | ``ForIn.forIn => do
      let xs ← inferType e.appFn!.appFn!.appArg!
      pure <| if xs.isAppOf ``Array then ``arrayLoop
        else if xs.isConstOf ``Std.Legacy.Range then ``rangeLoop else ``loop
    | ``Array.mapM => pure ``arrayMap
    | ``List.mapM => pure ``listMap
    | ``Option.mapM => pure ``optMap
    | ``List.allM => pure ``allM
    | ``List.findM? => pure ``findM
    | _ => pure Name.anonymous
  if rule.isAnonymous then return none
  return some (← g.applyConst rule)

private def walk : Publication.CheckerWalk where
  effect := ``Stable
  accepts t := t.isAppOf ``Stable || t.isAppOf ``Keeps
  action := action
  finish := write
  wrapper g fn := do
    unless fn == ``Check.exprAt || fn == ``Check.exprInnerAt do return false
    for d in (← getLCtx).decls.toList.reverse do
      let some d := d | continue
      unless d.type.getForallBody.isAppOf ``Stable do continue
      if let some [] ← observing? (g.apply d.toExpr) then return true
    return false

elab "keep_sources" : tactic => withMainContext do
  walk.prove (← getMainGoal)
  replaceMainGoal []

elab "source_group" : tactic => withMainContext do
  walk.groupStep (← getMainGoal)
  replaceMainGoal []

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

private theorem showRows (t : Check.Ty) : Stable (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy] <;> keep_sources

private theorem textRows (d : Nat) (e : _root_.Surface.Expr) :
    Stable (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; keep_sources; done)
          | (simp only [Check.boundText.text]; keep_sources)

private theorem finiteRows t xs n : Stable (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> keep_sources

private theorem uncoveredRows (n : Nat) ts rows : Stable (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> keep_sources

private theorem contextRows (n : Nat) e : Stable (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> keep_sources

-- The checker decrements depth once before the inner write and
-- twice before a complete expected-value check reaches its body.
private theorem expressions (d : Nat) : checkerGroup% Stable Check.tyAt d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => source_group
    | succ n =>
      have prev := ih n (by omega)
      have inner (x w) : Stable (Check.exprInnerAt (n+1) x w) := by
        have body : Stable (Check.exprBodyAt n x w) := by keep_sources
        intro s pre v z run
        obtain ⟨_,checked⟩ := BodyExpr.innerRun run
        exact (body pre checked).inner checked run
      have full (x w) : Stable (Check.exprAt (n+1) x w) := by
        intro s pre v z run
        obtain ⟨i,raw,a,eq,trace⟩ := BodyExpr.traceExpr run
        have before := ih i (by omega)
        clear prev
        have body : Stable (Check.exprBodyAt i x w) := by keep_sources
        exact (body pre trace.body).trace trace
      source_group

private theorem stateRows n t sp : Stable (Check.stateFormulaAt n t sp) := by
  induction n generalizing t <;> rw [Check.stateFormulaAt.eq_def] <;> dsimp only <;> keep_sources

private theorem predicateRows n t sp : Stable (Check.historyPredicateAt n t sp) := by
  induction n generalizing t <;> rw [Check.historyPredicateAt.eq_def] <;> dsimp only <;> keep_sources

private theorem formulas (d : Nat) : checkerGroup% Stable Check.temporalAt d := by
  induction d
  all_goals
    have exprs := expressions checkDepth
    source_group

private theorem run : Stable (Check.run false) := by
  have exprs := expressions checkDepth
  have temporal := formulas checkDepth
  unfold Check.run
  keep_sources

end WantRun

theorem checkedSources {g model st} (h : BodyHistory.History g model st) :
    ConversionSources st := by
  have initial : ConversionSources h.source := by
    rw [BodyHistory.recordingStartOfStable (w := h) (BodyHistory.resolvedInputStability h)]
    simp [BodyEntry.recordingStart,ConversionSources,CoveredWant]
  have final := WantRun.run initial h.run
  rw [h.output]
  exact final

theorem Visit.conversionSources {st : St} {rs : BodyLimits.RequestRoots st}
    {d b e w raw mid result z n Γ c τ}
    (here : Visit rs d b e w raw mid result z n Γ c τ) : ConversionSources c.st := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨h⟩ := BodyHistory.checkedHistory hc
  rw [here.finalState]
  exact checkedSources h

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
