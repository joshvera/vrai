import Lean.Environment

/-! Reviewed module boundary for the #440 statements (F0019 and F0024).
Use the defining module, never a declaration's namespace or an import
closure. No module under Tr.Whole or Tr.Fragment is trusted. -/
namespace StatementAudit
open Lean

def headlines : List Name := [
  `Pipeline.Surface.Tr.Fragment.Whole.Records.checkedCases,
  `Pipeline.Surface.Tr.Fragment.Whole.Records.checkedSound,
  `Pipeline.Surface.Tr.Fragment.Whole.Records.checkedComplete]

/-- Review these definitions alongside their allowed modules. Pipeline.Model,
for example, also defines the comparison helper Pipeline.Exact. -/
def entryPoints : List Name := [
    -- Recording checker, term and model translation, and front end acceptance.
    `Surface.Check.checkModel, `Pipeline.Surface.Tr.tr,
    `Pipeline.Surface.Tr.trFull, `Pipeline.Surface.Tr.accept,
    -- Read the model and its state type from the translation result.
    `Pipeline.Surface.Tr.TFull.model, `Pipeline.Surface.Tr.TModel.M,
    `Pipeline.Surface.Tr.TModel.S,
    -- Target typing and the safety semantics (including reachable states).
    `Pipeline.Model.Typed, `Pipeline.Safe
  ]

/-- Exact defining modules. Reaching an unlisted owner never adds it here. -/
def projectModules : List Name := [
    -- Source syntax, effect declarations and pure-expression classification.
    `Surface.Syntax, `Surface.Effects, `Surface.Pure,
    -- Bound syntax, recording state, expression checking and checkModel.
    `Surface.Check.BoundSyntax, `Surface.Check.Base, `Surface.Check.Expr, `Surface.Check.Model,
    -- Front.run, checked layouts, translation limits and evaluation mode.
    `Pipeline.Surface.Front, `Pipeline.Surface.Limits,
    -- Typed terms, checker lookups, pattern matching and expression/action translation.
    `Pipeline.Surface.Tr.Base, `Pipeline.Surface.Tr.Cx, `Pipeline.Surface.Tr.Pattern,
    `Pipeline.Surface.Tr.Expr, `Pipeline.Surface.Tr.Expr.Actions,
    `Pipeline.Surface.Tr.Expr.Bindings, `Pipeline.Surface.Tr.Expr.Scalar,
    -- Model assembly, formula translation, rankings and request output.
    `Pipeline.Surface.Tr.Model, `Pipeline.Surface.Tr.Props,
    `Pipeline.Surface.Meaning, `Pipeline.Surface.Tr.Full,
    -- accept checks the handle discipline on the erased source and its model entries.
    `Pipeline.Surface.Ast, `Pipeline.Surface.Erase, `Pipeline.Surface.Entries,
    `Pipeline.Surface.Handles, `Pipeline.Surface.Tr.Fx, `Pipeline.Surface.Tr.Accept,
    -- Alg.op and noOp take the effect language's OpName even on the plain action path.
    `Pipeline.Fx,
    -- The target model, temporal formulas and the Model.Typed judgment.
    `Pipeline.Model, `Pipeline.Temp, `Pipeline.Typing,
    -- Target terms, value order, evaluation, actions, integer mode and typing.
    `TypedTLA.Syntax, `TypedTLA.Order, `TypedTLA.Eval,
    `TypedTLA.Actions, `TypedTLA.Mode, `TypedTLA.TypingM,
    -- Pipeline.Safe quantifies over Reachable (init and step).
    `TypedTLA.Inductive
  ]

/-- Only the pinned toolchain's prelude and standard library are families. -/
def library (m : Name) : Bool :=
  Name.isPrefixOf `Init m || Name.isPrefixOf `Std m

end StatementAudit
