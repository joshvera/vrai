import Pipeline.Surface.Tr.Whole.Records.CheckerIndexCore

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)

set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

theorem advance_pairRhsAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.pairRhsAt (n+1) a b) := by
  rw [Check.pairRhsAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_ifExprAt {n k} (_ih : Step n) a b (_b : Good k b) :
    Safe k (Check.ifExprAt (n+1) a b) := by
  rw [Check.ifExprAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_blockAt {n k} (_ih : Step n) a b (_b : Good k b) :
    Safe k (Check.blockAt (n+1) a b) := by
  rw [Check.blockAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_letPatternAt {n k} (_ih : Step n) a b c (_b : Good k b) :
    Safe k (Check.letPatternAt (n+1) a b c) := by
  rw [Check.letPatternAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_domainWantAt {n k} (_ih : Step n) a b (_b : Good k b) :
    Safe k (Check.domainWantAt (n+1) a b) := by
  rw [Check.domainWantAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_valueDomainAt {n k} (_ih : Step n) a b c (_b : Good k b) :
    Safe k (Check.valueDomainAt (n+1) a b c) := by
  rw [Check.valueDomainAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_bindersAt {n k} (_ih : Step n) a b :
    Safe k (Check.bindersAt (n+1) a b) := by
  rw [Check.bindersAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_namesAt {n k} (_ih : Step n) a b :
    Safe k (Check.namesAt (n+1) a b) := by
  rw [Check.namesAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_mapOfAt {n k} (_ih : Step n) a b c d e (_d : Good k d) :
    Safe k (Check.mapOfAt (n+1) a b c d e) := by
  rw [Check.mapOfAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_patternAt {n k} (_ih : Step n) a b c (_b : Good k b) (_c : Good k c) :
    Safe k (Check.patternAt (n+1) a b c) := by
  rw [Check.patternAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_actionCallAt {n k} (_ih : Step n) a :
    Safe k (Check.actionCallAt (n+1) a) := by
  rw [Check.actionCallAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_stepBlockAt {n k} (_ih : Step n) a b (_b : Good k b) :
    Safe k (Check.stepBlockAt (n+1) a b) := by
  rw [Check.stepBlockAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_stepStmtAt {n k} (_ih : Step n) a :
    Safe k (Check.stepStmtAt (n+1) a) := by
  rw [Check.stepStmtAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_stepBranchAt {n k} (_ih : Step n) a b (_b : Good k b) :
    Safe k (Check.stepBranchAt (n+1) a b) := by
  rw [Check.stepBranchAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_stepAt {n k} (_ih : Step n) a b (_b : Good k b) :
    Safe k (Check.stepAt (n+1) a b) := by
  rw [Check.stepAt.eq_def]
  dsimp -zeta only
  checker_index

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
