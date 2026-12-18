import Lean.Environment

/-! Reviewed module boundary for the #440 statements (F0019 and F0024).
Use the defining module, never a declaration's namespace or an import
closure. Only the selection policy admits specific Tr.Whole owners. -/
namespace StatementAudit
open Lean

/-- Only this theorem is active. Each pending statement needs its own
review before activation. It does not inherit the selection policy. -/
def selectedHeadline : Name :=
  `Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.selectedCases

def pending : List Name := [
    `Pipeline.Surface.Tr.Fragment.Whole.Records.checkedSound,
    `Pipeline.Surface.Tr.Fragment.Whole.Records.checkedComplete]

/-- The five independent roots of the selection and diagnostic split. -/
def selectedEntryPoints : List Name := [
    `Surface.Check.checkModel,
    `Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.roots,
    `Pipeline.Surface.Tr.stateOf,
    `Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.scan,
    `Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Named]

/-- Explicit owners shared with the checker and translator policy. -/
def sharedModules : List Name := [
    `Pipeline.Surface.Front,
    `Pipeline.Surface.Limits,
    `Pipeline.Surface.Tr.Base,
    `Pipeline.Surface.Tr.Cx,
    `Pipeline.Surface.Tr.Expr.Scalar,
    `Pipeline.Surface.Tr.Model,
    `Surface.Check.Base,
    `Surface.Check.BoundSyntax,
    `Surface.Check.Expr,
    `Surface.Check.Model,
    `Surface.Effects,
    `Surface.Pure,
    `Surface.Syntax,
    `TypedTLA.Eval,
    `TypedTLA.Mode,
    `TypedTLA.Syntax]

/-- Additional owners for selectedCases only. A helper in a listed
module still has to be reachable from selectedEntryPoints. -/
def selectedModules : List Name := sharedModules ++ [
    `Pipeline.Surface.Tr.Whole.Records.BodyActionChild,
    `Pipeline.Surface.Tr.Whole.Records.BodyActionControl,
    `Pipeline.Surface.Tr.Whole.Records.BodyActionFailure,
    `Pipeline.Surface.Tr.Whole.Records.BodyArmPlan,
    `Pipeline.Surface.Tr.Whole.Records.BodyBinderRequirements,
    `Pipeline.Surface.Tr.Whole.Records.BodyCalls,
    `Pipeline.Surface.Tr.Whole.Records.BodyChoiceInput,
    `Pipeline.Surface.Tr.Whole.Records.BodyCollection,
    `Pipeline.Surface.Tr.Whole.Records.BodyCompound,
    `Pipeline.Surface.Tr.Whole.Records.BodyDomainSize,
    `Pipeline.Surface.Tr.Whole.Records.BodyDomains,
    `Pipeline.Surface.Tr.Whole.Records.BodyHistory,
    `Pipeline.Surface.Tr.Whole.Records.BodyInvoke,
    `Pipeline.Surface.Tr.Whole.Records.BodyKeys,
    `Pipeline.Surface.Tr.Whole.Records.BodyLayoutDepth,
    `Pipeline.Surface.Tr.Whole.Records.BodyLayoutDiagnosis,
    `Pipeline.Surface.Tr.Whole.Records.BodyLayoutPath,
    `Pipeline.Surface.Tr.Whole.Records.BodyLimits,
    `Pipeline.Surface.Tr.Whole.Records.BodyMembership,
    `Pipeline.Surface.Tr.Whole.Records.BodyPathVisit,
    `Pipeline.Surface.Tr.Whole.Records.BodyPatternFailure,
    `Pipeline.Surface.Tr.Whole.Records.BodyRecordRow,
    `Pipeline.Surface.Tr.Whole.Records.BodyRecordVisit,
    `Pipeline.Surface.Tr.Whole.Records.BodyRecursive,
    `Pipeline.Surface.Tr.Whole.Records.BodyRemaining,
    `Pipeline.Surface.Tr.Whole.Records.BodyRequirements,
    `Pipeline.Surface.Tr.Whole.Records.BodySetInput,
    `Pipeline.Surface.Tr.Whole.Records.BodySiteFailure,
    `Pipeline.Surface.Tr.Whole.Records.BodySites,
    `Pipeline.Surface.Tr.Whole.Records.BodySpans,
    `Pipeline.Surface.Tr.Whole.Records.BodyStatementVisit,
    `Pipeline.Surface.Tr.Whole.Records.BodyValueBranch,
    `Pipeline.Surface.Tr.Whole.Records.BodyValueOperands,
    `Pipeline.Surface.Tr.Whole.Records.BodyValues,
    `Pipeline.Surface.Tr.Whole.Records.BodyVisitCore,
    `Pipeline.Surface.Tr.Whole.Records.BodyVisitFailure,
    `Pipeline.Surface.Tr.Whole.Records.BodyVisits,
    `Pipeline.Surface.Tr.Whole.Records.CacheCoherence,
    `Pipeline.Surface.Tr.Whole.Records.CacheEquality]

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

/-- Additional owners for the translation and safety entry points.
Keep this policy independent of scan and Named. -/
def projectModules : List Name := sharedModules ++ [
    `Pipeline.Surface.Tr.Pattern, `Pipeline.Surface.Tr.Expr,
    `Pipeline.Surface.Tr.Expr.Actions, `Pipeline.Surface.Tr.Expr.Bindings,
    `Pipeline.Surface.Tr.Props, `Pipeline.Surface.Meaning, `Pipeline.Surface.Tr.Full,
    `Pipeline.Surface.Ast, `Pipeline.Surface.Erase, `Pipeline.Surface.Entries,
    `Pipeline.Surface.Handles, `Pipeline.Surface.Tr.Fx, `Pipeline.Surface.Tr.Accept,
    `Pipeline.Fx, `Pipeline.Model, `Pipeline.Temp, `Pipeline.Typing,
    `TypedTLA.Order, `TypedTLA.Actions, `TypedTLA.TypingM, `TypedTLA.Inductive]

/-- Only the pinned toolchain's prelude and standard library are families. -/
def library (m : Name) : Bool :=
  Name.isPrefixOf `Init m || Name.isPrefixOf `Std m

end StatementAudit
