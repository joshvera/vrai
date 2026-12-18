import Pipeline.Surface.Tr.Whole.Records.BodyExprCache
import Pipeline.Surface.Tr.Whole.Records.BodyRecordPublication

/-! F0019, #440. Recover the atom table at a constant visit from
the original declaration pass, including through earlier assignments. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.AtomTable
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
open BodyLayout.ConstantRows

/-- The declaration pass on the same input supplies all atom entries. -/
def Declared (s : St) : Prop :=
  ∃ a, Check.declareTypes.run (BodyEntry.recordingStart s) = .ok ((),a) ∧ s.atoms = a.atoms

private abbrev Stable {α : Type} (f : M α) := Lexical.Keeps Declared f

variable {α : Type} {f : M α}

private theorem discardResult (h : Stable f) : Stable (Functor.discard f) := by
  change Stable ((fun _ => PUnit.unit) <$> f)
  rw [← bind_pure_comp]
  exact BodyExpr.Lexical.seq h fun _ => BodyExpr.Lexical.ret

private theorem bound {s : St} {payload name}
    (ok : Declared s) : Stable (do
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

private def walk : BodyRecords.Publication.CheckerWalk where
  effect := ``Stable
  accepts t := t.isAppOf ``Stable || t.isAppOf ``Keeps
  action := action

elab "keep_atoms" : tactic => withMainContext do
  walk.prove (← getMainGoal)
  replaceMainGoal []

elab "atom_group" : tactic => withMainContext do
  walk.groupStep (← getMainGoal)
  replaceMainGoal []

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

private theorem showRows (t : Check.Ty) : Stable (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy] <;> keep_atoms

private theorem textRows (d : Nat) (e : _root_.Surface.Expr) :
    Stable (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; keep_atoms; done)
          | (simp only [Check.boundText.text]; keep_atoms)

private theorem finiteRows t xs n : Stable (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> keep_atoms

private theorem uncoveredRows (n : Nat) ts rows : Stable (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> keep_atoms

private theorem contextRows (n : Nat) e : Stable (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> keep_atoms

private theorem expressions (d : Nat) : checkerGroup% Stable Check.tyAt d := by
  induction d <;> atom_group

theorem throughTypes {s t keys} (steps : BodyLayout.ConstantRows.Visits checkType s keys t)
    (pre : Declared s) : Declared t := by
  have each (a k) : Stable (checkType a k) := by
    have checks := expressions checkDepth
    unfold checkType
    keep_atoms
  induction steps with
  | nil => exact pre
  | cons one _ ih => exact ih (each _ _ pre one)

theorem throughValues {s t keys} (steps : BodyLayout.ConstantRows.Visits checkValue s keys t)
    (pre : Declared s) : Declared t := by
  have each (a k) : Stable (checkValue a k) := by
    have checks := expressions checkDepth
    unfold checkValue
    keep_atoms
  induction steps with
  | nil => exact pre
  | cons one _ ih => exact ih (each _ _ pre one)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.AtomTable
