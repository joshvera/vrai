import TwoPhaseInput

/- P3 producer. Search runs as a separate process outside kernel reduction.
The next process imports a literal tree. No proof of search is exported. -/
namespace F0029.TwoPhase
open Pipeline TypedTLA

deriving instance Lean.ToExpr for Signedness
deriving instance Lean.ToExpr for IntWidth
deriving instance Lean.ToExpr for Val
deriving instance Lean.ToExpr for Tree

elab "two_phase_tree%" : term => do
  let .ok xs := searchSorted checked.model | throwError "two-phase search failed"
  Lean.logInfo m!"external search returned {xs.length} states"
  return Lean.toExpr (Tree.ofList xs)

set_option maxHeartbeats 4000000 in
def certificate : VTree := two_phase_tree%

#print axioms certificate
end F0029.TwoPhase
