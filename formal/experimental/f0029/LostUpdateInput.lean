import Lean.Elab.Deriving.ToExpr
import Surface.Json
import Pipeline.Surface.GenG.LostUpdate

/-! Quote the parsed raw fixture, including spans. Parsing and quotation
locate the input only. Checking, translation and verdicts run in the kernel. -/
namespace F0029.LostUpdate
open Surface

deriving instance Lean.ToExpr for Surface.Span
deriving instance Lean.ToExpr for Surface.Ident
deriving instance Lean.ToExpr for Surface.Path
deriving instance Lean.ToExpr for Surface.UnaryOp
deriving instance Lean.ToExpr for Surface.BinaryOp
deriving instance Lean.ToExpr for Surface.Quant
deriving instance Lean.ToExpr for Surface.FnKind
deriving instance Lean.ToExpr for Surface.ClosureStyle
deriving instance Lean.ToExpr for Surface.TypeExpr, Surface.Expr, Surface.Block, Surface.Param
deriving instance Lean.ToExpr for Surface.FieldDecl
deriving instance Lean.ToExpr for Surface.Payload
deriving instance Lean.ToExpr for Surface.CtorDecl
deriving instance Lean.ToExpr for Surface.TypeDef
deriving instance Lean.ToExpr for Surface.SelfMode
deriving instance Lean.ToExpr for Surface.SelfParam
deriving instance Lean.ToExpr for Surface.FnItem
deriving instance Lean.ToExpr for Surface.Refinement
deriving instance Lean.ToExpr for Surface.ModelEntry
deriving instance Lean.ToExpr for Surface.Given
deriving instance Lean.ToExpr for Surface.ModulePath
deriving instance Lean.ToExpr for Surface.UseSelect
deriving instance Lean.ToExpr for Surface.UseImports
deriving instance Lean.ToExpr for Surface.UseItem
deriving instance Lean.ToExpr for Surface.ConstItem
deriving instance Lean.ToExpr for Surface.TypeItem
deriving instance Lean.ToExpr for Surface.StructItem
deriving instance Lean.ToExpr for Surface.Bound
deriving instance Lean.ToExpr for Surface.ImplItem
deriving instance Lean.ToExpr for Surface.SpecItem
deriving instance Lean.ToExpr for Surface.ModelItem
deriving instance Lean.ToExpr for Surface.OpDecl
deriving instance Lean.ToExpr for Surface.InterfaceItem
deriving instance Lean.ToExpr for Surface.TraitMethod
deriving instance Lean.ToExpr for Surface.TraitKeyword
deriving instance Lean.ToExpr for Surface.TraitItem
deriving instance Lean.ToExpr for Surface.TestValue
deriving instance Lean.ToExpr for Surface.TestEntry
deriving instance Lean.ToExpr for Surface.TestItem
deriving instance Lean.ToExpr for Surface.Item
deriving instance Lean.ToExpr for Surface.File
deriving instance Lean.ToExpr for Surface.SourceFile
deriving instance Lean.ToExpr for Surface.Graph

elab "lost_update_input%" : term => do
  match Lean.Json.parse Pipeline.Surface.GenG.lostUpdate >>= Surface.decodeGraph with
  | .error reason => throwError "cannot decode lost_update: {reason}"
  | .ok g => return Lean.toExpr g

def graph : Graph := lost_update_input%

end F0029.LostUpdate
