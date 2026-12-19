import Pipeline.Surface.Tr.Whole.Records.CheckerIndexCore

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)

set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

theorem advance_structExprAt {n k} (_ih : Step n) a b c d e f (_e : Good k e) :
    Safe k (Check.structExprAt (n+1) a b c d e f) := by
  rw [Check.structExprAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_callArgsAt {n k} (_ih : Step n) a b c d (_b : Good k b) :
    Safe k (Check.callArgsAt (n+1) a b c d) := by
  rw [Check.callArgsAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_callExprAt {n k} (_ih : Step n) a b c d (_c : Good k c) :
    Safe k (Check.callExprAt (n+1) a b c d) := by
  rw [Check.callExprAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_defKey?At {n k} (_ih : Step n) a (_a : Good k a) :
    Safe k (Check.defKey?At (n+1) a) := by
  rw [Check.defKey?At.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_methodExprAt {n k} (_ih : Step n) a b c d :
    Safe k (Check.methodExprAt (n+1) a b c d) := by
  rw [Check.methodExprAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_binaryAt {n k} (_ih : Step n) a b c d e (_d : Good k d) :
    Safe k (Check.binaryAt (n+1) a b c d e) := by
  rw [Check.binaryAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_defaultBinaryAt {n k} (_ih : Step n) a b c d e (_d : Good k d) :
    Safe k (Check.defaultBinaryAt (n+1) a b c d e) := by
  rw [Check.defaultBinaryAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_typedChainAt {n k} (_ih : Step n) a b c d e (_d : Good k d) :
    Safe k (Check.typedChainAt (n+1) a b c d e) := by
  rw [Check.typedChainAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_binaryValuesAt {n k} (_ih : Step n) a b c d (_b : Good k b) (_c : Good k c) :
    Safe k (Check.binaryValuesAt (n+1) a b c d) := by
  rw [Check.binaryValuesAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_pairAt {n k} (_ih : Step n) a b :
    Safe k (Check.pairAt (n+1) a b) := by
  rw [Check.pairAt.eq_def]
  dsimp -zeta only
  checker_index

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
