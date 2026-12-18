import Pipeline.Surface.Tr.Whole.Records.BodyBoundRegion

/-! F0019, #440. Follow the formula registry alongside the bound frame.
The ordinary checker consumes lifted predicates, actions and domains. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)
open BodyExpr.Registry (Indexed Listed)

namespace Lower

variable {st s t : St} {k : FocusAt true} {key : String} {j u n : Nat}
  {e : Expr} {α : Type} {work : M α}
variable {w : Watch}
open NamedDispatch.HeaderName
local notation "Tracks" => Keeps (Context st w j)

theorem Leaf.stateFormulaAt a b c : Keeps (Frame key k) (Check.stateFormulaAt a b c) := by
  induction a generalizing b c <;> rw [Check.stateFormulaAt.eq_def] <;> dsimp only <;> bound_leaf

theorem Leaf.historyPredicateAt a b c : Keeps (Frame key k) (Check.historyPredicateAt a b c) := by
  induction a generalizing b c <;> rw [Check.historyPredicateAt.eq_def] <;> dsimp only <;> bound_leaf

theorem Leaf.stateFormula a b : Keeps (Frame key k) (Check.stateFormula a b) :=
  Leaf.stateFormulaAt _ _ _

theorem Leaf.historyPredicate a b : Keeps (Frame key k) (Check.historyPredicate a b) :=
  Leaf.historyPredicateAt _ _ _

theorem Leaf.branchingOp a b c : Keeps (Frame key k) (Check.branchingOp a b c) := by
  unfold Check.branchingOp
  bound_leaf

theorem Rule.enter : Tracks (Check.enter) :=
  Rule.leaf (fun _ _ => Flow.Leaf.enter) (BodyExpr.Registry.Safe.enter)
    (Pass.Safe.enter) (fun _ => Lookup.Safe.enter)

theorem Rule.leave : Tracks (Check.leave) :=
  Rule.leaf (fun _ _ => Flow.Leaf.leave) (BodyExpr.Registry.Safe.leave)
    (Pass.Safe.leave) (fun _ => Lookup.Safe.leave)

theorem Rule.noteRes a b (free : w.free j a) : Tracks (Check.noteRes a b) := by
  intro s h _ t run
  refine ⟨?_,BodyExpr.Registry.Safe.noteRes a b h.index run,h.bodies⟩
  cases w with
  | bound key k => exact Flow.Leaf.noteRes a b h.frame run
  | reference u sp => exact SignedAt.noteRes a b free h.frame run

theorem Rule.qualify a : Tracks (Check.qualify a) :=
  Rule.leaf (fun _ _ => Flow.Leaf.qualify a) (BodyExpr.Registry.Safe.qualify a)
    (Pass.Safe.qualify a) (fun _ => Lookup.Safe.qualify a)

theorem Rule.positional a : Tracks (Check.positional a) :=
  Rule.leaf (fun _ _ => Flow.Leaf.positional a) (BodyExpr.Registry.Safe.positional a)
    (Pass.Safe.positional a) (fun _ => Lookup.Safe.positional a)

theorem Rule.captures a : Tracks (Check.captures a) :=
  Rule.leaf (fun _ _ => Flow.Leaf.captures a) (BodyExpr.Registry.Safe.captures a)
    (Pass.Safe.captures a) (fun _ => Lookup.Safe.captures a)

theorem Rule.stateFormula a b : Tracks (Check.stateFormula a b) :=
  Rule.leaf (fun _ _ => Leaf.stateFormula a b) (BodyExpr.Registry.Safe.stateFormula a b)
    (Pass.Safe.stateFormula a b) (fun _ => Lookup.Safe.stateFormula a b)

theorem Rule.historyPredicate a b : Tracks (Check.historyPredicate a b) :=
  Rule.leaf (fun _ _ => Leaf.historyPredicate a b) (BodyExpr.Registry.Safe.historyPredicate a b)
    (Pass.Safe.historyPredicate a b) (fun _ => Lookup.Safe.historyPredicate a b)

theorem Rule.branchingOp a b c : Tracks (Check.branchingOp a b c) :=
  Rule.leaf (fun _ _ => Leaf.branchingOp a b c) (BodyExpr.Registry.Safe.branchingOp a b c)
    (Pass.Safe.branchingOp a b c) (fun _ => Lookup.Safe.branchingOp a b c)

theorem Rule.liftAction a b c (ps : w.input j a) (body : w.input j b) :
    Tracks (Check.liftAction a b c) := by
  intro s h _ t run
  refine ⟨?_,BodyExpr.Registry.Safe.liftAction _ _ _ h.index run,h.bodies⟩
  cases w with
  | bound key k => exact (Safe.liftAction _ _ _ ps body h.frame run).1
  | reference u sp =>
    exact SignedAt.ordinary (Pass.Safe.liftAction _ _ _) (fun _ => Lookup.Safe.liftAction _ _ _) h.frame run

theorem Rule.liftFn a b c d e (ps : w.input j a) (body : w.input j b) :
    Tracks (Check.liftFn a b c d e) := by
  intro s h _ t run
  refine ⟨?_,BodyExpr.Registry.Safe.liftFn _ _ _ _ _ h.index run,h.bodies⟩
  cases w with
  | bound key k => exact (Safe.liftFn _ _ _ _ _ ps body h.frame run).1
  | reference u sp =>
    exact SignedAt.ordinary (Pass.Safe.liftFn _ _ _ _ _) (fun _ => Lookup.Safe.liftFn _ _ _ _ _) h.frame run

theorem Rule.names a b (args : w.input j a) : Tracks (Check.names a b) := by
  intro s h _ t run
  refine ⟨?_,BodyExpr.Registry.Safe.names _ _ h.index run,h.bodies⟩
  cases w with
  | bound key k => exact (Safe.names _ _ args h.frame run).1
  | reference u sp =>
    exact SignedAt.ordinary (Pass.Safe.names _ _) (fun _ => Lookup.Safe.names _ _) h.frame run

theorem Context.changeBody (h : Context st w j s) (body : Check.Body) :
    Context st w j {s with body} := by
  refine ⟨?_,h.index,h.bodies⟩
  cases w with
  | bound key k => exact Frame.move h.frame rfl rfl rfl rfl rfl rfl rfl rfl
  | reference u sp => exact h.frame

-- For a named formula, pair the current registry with the lookup equality.
-- For a changes closure, use the two selections from the argument traversal.
open Lean Elab Tactic in
elab "formula_frame" : tactic => do
  let finish := fun (g : MVarId) => g.withContext do
    if (← observing? g.assumption).isSome then return
    let target ← instantiateMVars (← g.getType)
    if target.consumeMData.isAppOf ``Region then
      for h in ← getLCtx do
        unless (← instantiateMVars h.type).headBeta.consumeMData.isAppOf ``Context do continue
        for eq in ← getLCtx do
          unless (← instantiateMVars eq.type).headBeta.consumeMData.isAppOf ``Eq do continue
          if (← observing? do
            let proof ← Meta.mkAppM ``Context.body #[h.toExpr,eq.toExpr]
            unless ← Meta.isDefEq (← Meta.inferType proof) target do throwError "different formula"
            g.assign proof).isSome then return
    if target.consumeMData.isAppOf ``Watch.input then
      for d in ← getLCtx do
        unless d.type.isForall && (← instantiateMVars d.type).getForallBody.consumeMData.isAppOf ``Watch.input do continue
        for first in ← getLCtx do
          unless (← instantiateMVars first.type).headBeta.consumeMData.isAppOf ``Eq do continue
          for second in ← getLCtx do
            unless (← instantiateMVars second.type).headBeta.consumeMData.isAppOf ``Eq do continue
            if (← observing? do
              let proof ← Meta.mkAppM' d.toExpr #[first.toExpr,second.toExpr]
              unless ← Meta.isDefEq (← Meta.inferType proof) target do throwError "different operand"
              g.assign proof).isSome then return
    let goals ← getGoals
    setGoals [g]
    unless (← observing? (evalTactic (← `(tactic| solve_by_elim (maxDepth := 3) [Context.changeBody])))).isSome do
      throwError "missing formula source\n{g}"
    unless (← getGoals).isEmpty do throwError "missing formula source"
    setGoals goals
  BodyExpr.Lexical.preserveProof ((``Context).getPrefix ++ `Rule) finish (← getMainGoal)
  replaceMainGoal []

theorem Rule.scope (h : Tracks work) : Tracks (Check.scope work) := by
  unfold Check.scope
  formula_frame

theorem Rule.withBody {b} (h : Tracks work) : Tracks (Check.withBody b work) := by
  unfold Check.withBody
  formula_frame

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
