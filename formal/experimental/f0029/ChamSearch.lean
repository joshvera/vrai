import ChamInput
import ModelDifferential

namespace F0029.Cohort.Cham
open Machine TypedTLA Pipeline LostUpdate.Differential

-- Keep both models as parameters throughout the traversal. Rebuilding
-- the checked model inside the loop would repeat frontend work per row.
def compareRows (m r : Model) (states : List Val) : Option Nat := do
  let mut steps := 0
  for v in states do
    let a := m.evA (Model.env v) m.next
    let p := observations m v
    guard (!a.2 && decide (a = r.evA (Model.env v) r.next) && p.all isTrue &&
        decide (p = observations r v))
    steps := steps + a.1.length
  return steps

def compareReachable : IO Unit := do
  let some (ty,r) := reference chameneos "four" | throw (IO.userError "translation")
  let m := game.model
  let starts := m.evA (fun _ => none) m.init
  unless plain chameneos "four" && decide (ty = game.source.plan.state.core) &&
      decide (r.cfg = m.cfg) && samePolicy m r && !starts.2 && starts.1.length == 81 &&
      decide (starts = r.evA (fun _ => none) r.init) do
    throw (IO.userError "type, policy or initialization")
  let .ok states := searchSorted m 40000 | throw (IO.userError "evidence search")
  let .ok prod := searchSorted r 40000 | throw (IO.userError "production search")
  unless states.length == 34534 && prod.length == states.length &&
      (prod.zip states).all (fun (v,w) => decide (v = w)) do
    throw (IO.userError "different reachable sets")
  let some steps := compareRows m r states |
    throw (IO.userError "different ordered actions, faults or observations")
  IO.println s!"Chameneos matched at {starts.1.length} starts, {states.length} states, {steps} steps"

#eval compareReachable
end F0029.Cohort.Cham
