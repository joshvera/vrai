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

/-- All project entries are exact defining modules. -/
def projectModules : List Name := [
    -- Source syntax, effect declarations and pure-expression classification.
    `Surface.Syntax, `Surface.Effects, `Surface.Pure,
    -- Bound syntax, recording state, expression checking and checkModel.
    `Surface.Check.BoundSyntax, `Surface.Check.Base, `Surface.Check.Expr, `Surface.Check.Model,
    -- Front.run and the representation and layouts it supplies to tr.
    `Pipeline.Surface.Front, `Pipeline.Layout, `Pipeline.Surface.Limits, `Pipeline.Surface.SeqOps,
    -- Typed terms, checker lookups, pattern matching and expression/action translation.
    `Pipeline.Surface.Tr.Base, `Pipeline.Surface.Tr.Cx, `Pipeline.Surface.Tr.Pattern,
    `Pipeline.Surface.Tr.Expr,
    -- Model assembly, formula comparison and translation, rankings and request output.
    `Pipeline.Surface.Tr.Model, `Pipeline.Surface.Tr.Alpha, `Pipeline.Surface.Tr.Props,
    `Pipeline.Surface.Meaning, `Pipeline.Surface.Tr.Full,
    -- accept checks the handle discipline on the erased source and its model entries.
    `Pipeline.Surface.Ast, `Pipeline.Surface.Erase, `Pipeline.Surface.Entries,
    `Pipeline.Surface.Handles, `Pipeline.Surface.Tr.Fx, `Pipeline.Surface.Tr.Accept,
    -- Alg.op and noOp take the effect language's OpName even on the plain action path.
    `Pipeline.Fx,
    -- The target model, temporal formulas and the Model.Typed judgment.
    `Pipeline.Model, `Pipeline.Temp, `Pipeline.Typing,
    -- Target terms, value order, evaluation, actions, integer mode and typing rules.
    `TypedTLA.Syntax, `TypedTLA.Order, `TypedTLA.Eval, `TypedTLA.Inductive,
    `TypedTLA.Actions, `TypedTLA.Mode, `TypedTLA.TypingM
  ]

/-- Only the pinned toolchain's prelude and standard library are families. -/
def trusted (m : Name) : Bool :=
  Name.isPrefixOf `Init m || Name.isPrefixOf `Std m || projectModules.contains m

end StatementAudit
