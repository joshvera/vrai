import CohortLarge
import ModelDifferential
namespace F0029.Cohort.Life
open Machine TypedTLA Pipeline
open LostUpdate.Differential
-- Production is an executable oracle. No proof imports this comparison.
def compareGrid : IO Unit := do
  let some (t,b) := reference game_of_life "four_by_four" | throw (IO.userError "translation")
  unless plain game_of_life "four_by_four" && decide (t = grid.source.plan.state.core) &&
      samePolicy grid.model b do throw (IO.userError "different policy or type")
  let a := grid.model
  let starts := a.evA (fun _ => none) a.init
  let prodStarts := b.evA (fun _ => none) b.init
  unless starts.1.length == 65536 && !starts.2 && decide (starts = prodStarts) do
    throw (IO.userError "different or faulting initialization")
  let mut count := 0
  for v in starts.1 do
    unless stepAt a b v do
      throw (IO.userError s!"different successors, faults or predicates at entry {count}")
    count := count + 1
  IO.println s!"Compared {count} transitions and observations"
  IO.println s!"Full initialization matched on {starts.1.length} grids"
#eval compareGrid
end F0029.Cohort.Life
