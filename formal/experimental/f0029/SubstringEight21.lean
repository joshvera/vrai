import SubstringMachine

namespace F0029.Cohort.Substring.Booth
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 320000000

theorem eight21 : batch 6 [.int 2,.int 1] = true := by
  iterate 3
    all_goals refine splitBatch ?_ ?_ ?_
  all_goals decide +kernel

#print axioms eight21

end F0029.Cohort.Substring.Booth
