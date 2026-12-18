import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryCore

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open BodyHistory (bindRun bindResult okBind)
open BodyHistory.Slots (Mode)
open BodyLimits.Occurrence
open _root_.Surface.Check (St M)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

theorem advance_exprAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.exprAt (n+1) a b) := by
  rw [Check.exprAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_exprInnerAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.exprInnerAt (n+1) a b) := by
  rw [Check.exprInnerAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_exprBodyAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.exprBodyAt (n+1) a b) := by
  rw [Check.exprBodyAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_sameTypeAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.sameTypeAt (n+1) a b) := by
  rw [Check.sameTypeAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_pathExprAt {n k} (_ih : Step n) a b :
    Safe k (Check.pathExprAt (n+1) a b) := by
  rw [Check.pathExprAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_resolveCtorAt {n k} (_ih : Step n) a b :
    Safe k (Check.resolveCtorAt (n+1) a b) := by
  rw [Check.resolveCtorAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
