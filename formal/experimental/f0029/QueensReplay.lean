import QueensInput

namespace F0029.Cohort.Queens
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def make (unfinished found : List (List Int)) : Val :=
  let boards := fun (bs : List (List Int)) => Val.set (bs.map (fun xs => Val.seq (xs.map Val.int)))
  .pair (boards unfinished) (boards found)

def found := make [[1],[3],[4]] [[2,4,1,3]]

-- The head of a replay is the last state. Each move removes just the
-- board being extended, leaving the other pending choices in the set.
def trace := [found, make [[1],[3],[4],[2,4,1]] [], make [[1],[3],[4],[2,4]] [],
  make [[1],[2],[3],[4]] [], make [[]] []]

theorem path : isTraceB game.model trace = true := by decide +kernel

theorem fails : game.Violation trace 2 :=
  game.violation (by decide +kernel) (by decide +kernel)

theorem only_no_solutions :
    game.source.observations found =
      [.ok (.bool true), .ok (.bool true), .ok (.bool true), .ok (.bool false)] := by
  rw [← game.observations]
  decide +kernel

#print axioms path
#print axioms fails
#print axioms only_no_solutions
end F0029.Cohort.Queens
