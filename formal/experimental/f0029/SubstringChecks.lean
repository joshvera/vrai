import SubstringReduction

namespace F0029.Cohort.Substring.Booth
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

-- An early exit at index zero gives the wrong rotation for [1,0].
-- A nonminimal tie on [1,1] also fails, despite equality of rotations.
theorem rejects :
    finalCheck [.int 1,.int 0] 2 0 = false ∧
    finalCheck [.int 1,.int 1] 2 1 = false ∧
    finalCheck [.int 1,.int 0] 2 1 = true ∧
    charCheck [.int 0,.int 3] = false ∧
    path [.int 1,.int 0] 2 1 beginAt = false ∧
    path [] 0 2 {beginAt with label := .l6} = false ∧
    path [.int 0] 1 132 {beginAt with label := .l5, j := 0} = false ∧
    path [.int 0] 1 132 {beginAt with label := .l14, i := 3} = false := by
  decide +kernel

#print axioms rejects
end F0029.Cohort.Substring.Booth
