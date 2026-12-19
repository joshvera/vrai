import SubstringReduction
import SubstringShort
import SubstringSeven0
import SubstringSeven1
import SubstringSeven2
import SubstringEight00
import SubstringEight01
import SubstringEight02
import SubstringEight10
import SubstringEight11
import SubstringEight12
import SubstringEight20
import SubstringEight21
import SubstringEight22

namespace F0029.Cohort.Substring.Booth
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

theorem all_words (n : Nat) (le : n ≤ 8) : batch n [] = true := by
  have e : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact length0
  · exact length1
  · exact length2
  · exact length3
  · exact length4
  · exact length5
  · exact length6
  · refine splitBatch ?_ ?_ ?_
    · exact seven0
    · exact seven1
    · exact seven2
  · refine splitBatch ?_ ?_ ?_
    · refine splitBatch ?_ ?_ ?_
      · exact eight00
      · exact eight01
      · exact eight02
    · refine splitBatch ?_ ?_ ?_
      · exact eight10
      · exact eight11
      · exact eight12
    · refine splitBatch ?_ ?_ ?_
      · exact eight20
      · exact eight21
      · exact eight22

theorem medium_safe : Safe medium.model ∧ medium.source.safe := reduce_medium all_words

#print axioms all_words
#print axioms medium_safe
end F0029.Cohort.Substring.Booth
