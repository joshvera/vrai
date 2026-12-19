import BoscoControls
import ModelDifferential

namespace F0029.Cohort.Bosco
open Machine TypedTLA Pipeline LostUpdate.Differential

-- Exercise each local view at every process. Give the other two
-- processes full inboxes to keep their delivery sets small. These
-- synthetic receivers need not be reachable.
def compareViews : IO Unit := do
  let some (t,r) := reference bosco "four" | throw (IO.userError "translation")
  let a := byzantine.model
  let init := a.evA (fun _ => none) a.init
  unless plain bosco "four" && decide (t = byzantine.source.plan.state.core) &&
      samePolicy a r && !init.2 && init.1.length == 8 &&
      decide (init = r.evA (fun _ => none) r.init) do
    throw (IO.userError "different type, assumptions, policy or initialization")
  let mut count := 0
  for b in allVotes do
    let base := {broadcast b with inbox := fun _ => messages b}
    for p in procs do
      for ms in sublistsBySize (messages b) do
        for q in phases do
          let s := go {base with inbox := put base.inbox p ms} p q
          unless stepAt a r (enc s) do
            throw (IO.userError s!"different successors, faults or predicates at case {count}")
          count := count + 1
  unless count == 6144 && (init.1 ++ decideZero).all (stepAt a r) &&
      isTraceB r decideZero && !isTraceB r conflict do
    throw (IO.userError "missing case or different trace result")
  let some (_,w) := reference weak "four" | throw (IO.userError "changed translation")
  unless samePolicy broken.model w && replayInv w conflict 3 && !replayErr w conflict &&
      conflict.all (stepAt broken.model w) do
    throw (IO.userError "different weakened threshold replay")
  IO.println s!"Bosco matched at {count} synthetic views, all starts and both traces"

#eval compareViews
end F0029.Cohort.Bosco
