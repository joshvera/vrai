import SubstringMachine

namespace F0029.Cohort.Substring.Booth
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 320000000

theorem length0 : batch 0 [] = true := by
  decide +kernel

#print axioms length0

theorem length1 : batch 1 [] = true := by
  decide +kernel

#print axioms length1

theorem length2 : batch 2 [] = true := by
  decide +kernel

#print axioms length2

theorem length3 : batch 3 [] = true := by
  decide +kernel

#print axioms length3

theorem length4 : batch 4 [] = true := by
  iterate 1
    all_goals refine splitBatch ?_ ?_ ?_
  all_goals decide +kernel

#print axioms length4

theorem length5 : batch 5 [] = true := by
  iterate 2
    all_goals refine splitBatch ?_ ?_ ?_
  all_goals decide +kernel

#print axioms length5

theorem length6 : batch 6 [] = true := by
  iterate 3
    all_goals refine splitBatch ?_ ?_ ?_
  all_goals decide +kernel

#print axioms length6

end F0029.Cohort.Substring.Booth
