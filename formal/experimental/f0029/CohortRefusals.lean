import CohortRaw
import ModelCheck

namespace F0029.Cohort
open Machine

/-- Report the first failed pass. Success through this diagnostic is
never a substitute for a derivation. -/
def firstStop (g : Surface.Graph) (n : String) : Option Stop := do
  if g.files.isEmpty || g.files.length > 2 then return .units
  let some h := Frame.selectInput g n | return .frame
  match resolveInput g n h with
  | .error e => return e
  | .ok _ =>
    let some s := readSource g n | return .requests
    if (derive s).isNone then return .evidence
    none

def refused (g : Surface.Graph) (n : String) (reason : Stop) :=
  (firstStop g n == some reason) && (produce g n).isNone

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

theorem first_refusals :
    refused fifo "three_messages" .frame = true ∧
    refused {ewd840 with files := ewd840.files.take 1} "json" .declarations = true ∧
    refused least_circular_substring "small" (.column "b") = true ∧
    refused least_circular_substring "medium" (.column "b") = true ∧
    refused queens "four" (.column "todo") = true ∧
    refused btree "mc" (.column "to_split") = true ∧
    refused chameneos "four" (.action "meet") = true := by
  decide +kernel

#print axioms first_refusals
end F0029.Cohort
