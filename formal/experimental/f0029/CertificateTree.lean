import ModelVerdicts
import Lean.Elab.Deriving.ToExpr

namespace F0029.Certificate
open TypedTLA Pipeline

deriving instance Lean.ToExpr for Signedness
deriving instance Lean.ToExpr for IntWidth
deriving instance Lean.ToExpr for Val
deriving instance Lean.ToExpr for Tree

/-- Untrusted search and quotation. This creates a candidate only.
The next module must prove the full closure check on this literal. -/
def quoteTree (m : Model) (limit : Nat) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let .ok xs := searchSorted m limit | throwError "no certificate within {limit} states"
  Lean.logInfo m!"external search returned {xs.length} states"
  return Lean.toExpr (Tree.ofList xs)

end F0029.Certificate
