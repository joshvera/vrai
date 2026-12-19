import EwdControls
import EwdTree
import ModelDifferential

namespace F0029.Cohort.Ewd
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
open LostUpdate.Differential

def compareAll : IO Unit := do
  let some (t,r) := reference ewd840 "json" | throw (IO.userError "production translation")
  let m := ring4.model
  let init := m.evA (fun _ => none) m.init
  unless plain ewd840 "json" && decide (t = ring4.source.plan.state.core) &&
      samePolicy m r && init.1.length == 1024 && !init.2 &&
      decide (init = r.evA (fun _ => none) r.init) do
    throw (IO.userError "type, policy or initialization")
  let .ok reach := searchSorted r 4096 | throw (IO.userError "production search")
  unless decide (reach = tree.toList) && reach.all (stepAt m r) do
    throw (IO.userError "different states, ordered successors, faults or observations")
  let some (_,w) := reference forget "json" | throw (IO.userError "mutant translation")
  unless samePolicy broken.model w && replayInv w trace 1 && !replayErr w trace &&
      !isTraceB r trace && trace.all (stepAt broken.model w) do
    throw (IO.userError "different failure replay")
  for g in [missing,repeated,badActual,wrongOwner,wrongField] do
    if plain g "json" || (reference g "json").isSome || (produce g "json").isSome then
      throw (IO.userError "accepted malformed dependency or projection")
  for k in [1,2,3,4,5] do
    let g := splitScope k
    let some c := produce g "json" | throw (IO.userError "split-scope evidence")
    let some (ty,p) := reference g "json" | throw (IO.userError "split-scope production")
    unless plain g "json" && decide (ty = t) && samePolicy c.model p &&
        decide (c.source.initial = init) && decide (p.evA (fun _ => none) p.init = init) &&
        init.1.all (stepAt c.model p) do
      throw (IO.userError "different split-scope behavior")
  IO.println s!"EWD840 matched at {init.1.length} starts, {reach.length} states and one failure"

#eval compareAll
end F0029.Cohort.Ewd
