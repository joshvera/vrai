import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryNodes

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open BodyHistory (bindRun bindResult okBind)
open BodyHistory.Slots (Mode)
open BodyLimits.Occurrence
open _root_.Surface.Check (St M)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

theorem advance_ifExprAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.ifExprAt (n+1) a b) := by
  rw [Check.ifExprAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_blockAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.blockAt (n+1) a b) := by
  rw [Check.blockAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_letPatternAt {n k} (_ih : Step n) a b c :
    Safe k (Check.letPatternAt (n+1) a b c) := by
  rw [Check.letPatternAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_domainWantAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.domainWantAt (n+1) a b) := by
  rw [Check.domainWantAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_valueDomainAt {n k} (_ih : Step n) a b c (_a : Good k a) :
    Safe k (Check.valueDomainAt (n+1) a b c) := by
  rw [Check.valueDomainAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_bindersAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.bindersAt (n+1) a b) := by
  rw [Check.bindersAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_namesAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.namesAt (n+1) a b) := by
  rw [Check.namesAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_mapOfAt {n k} (_ih : Step n) a b c d e (_a : Good k a) (_b : Good k b) (_c : Good k c) :
    Safe k (Check.mapOfAt (n+1) a b c d e) := by
  rw [Check.mapOfAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_patternAt {n k} (_ih : Step n) a b c :
    Safe k (Check.patternAt (n+1) a b c) := by
  rw [Check.patternAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_actionCallAt {n k} (_ih : Step n) a (_a : Good k a) :
    Safe k (Check.actionCallAt (n+1) a) := by
  rw [Check.actionCallAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_stepBlockAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.stepBlockAt (n+1) a b) := by
  rw [Check.stepBlockAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_stepStmtAt {n k} (_ih : Step n) a (_a : Good k a) :
    Safe k (Check.stepStmtAt (n+1) a) := by
  rw [Check.stepStmtAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_stepBranchAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.stepBranchAt (n+1) a b) := by
  rw [Check.stepBranchAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_stepAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.stepAt (n+1) a b) := by
  rw [Check.stepAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
