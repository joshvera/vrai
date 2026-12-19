import CohortLarge
import ModelDifferential
namespace F0029.Cohort.Bakery
open Machine TypedTLA Pipeline LostUpdate.Differential

-- Evaluate the original nested draws and filter in both implementations.
-- The raw graph and the two model constants are unchanged.
def compareInitial : IO Unit := do
  let some (t,b) := reference bakery "two_procs" | throw (IO.userError "translation")
  let a := tickets.model
  unless plain bakery "two_procs" && decide (t = tickets.source.plan.state.core) &&
      samePolicy a b do throw (IO.userError "different type, assumptions or policy")
  let r := a.evA (fun _ => none) a.init
  let prod := b.evA (fun _ => none) b.init
  unless r.1.length == 655200 && !r.2 && decide (r = prod) do
    throw (IO.userError "wrong count, faulting or different initialization")
  IO.println s!"Full Bakery initialization matched at {r.1.length} entries"

#eval compareInitial
end F0029.Cohort.Bakery
