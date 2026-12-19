import FifoControls
import ModelDifferential

namespace F0029.Cohort.Fifo
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

open LostUpdate.Differential

def compare : IO Unit := do
  let some (ty,r) := reference fifo "three_messages" | throw (IO.userError "translation")
  let m := queue.model
  unless plain fifo "three_messages" && decide (ty = queue.source.base.plan.state.core) &&
      compareConstrained m r do throw (IO.userError "initialization or policy")
  let .ok xs := searchC m 5000 | throw (IO.userError "evidence search")
  let .ok ys := searchC r 5000 | throw (IO.userError "production search")
  unless xs.length == 3864 && ys.length == xs.length && (xs.zip ys).all (fun (x,y) => decide (x = y))
    do throw (IO.userError "ordered states")
  let mut raw := 0
  let mut outside := 0
  for v in xs do
    let edges := (m.evA (Model.env v) m.next).1
    unless stepAt m r v && stateTests m r v && edges.all (stateTests m r) &&
        localCB m v && localCB r v do throw (IO.userError "steps or observations")
    raw := raw + edges.length
    outside := outside + (edges.filter (fun w => m.stateIn w == some false)).length
  unless outside > 0 do throw (IO.userError "filter never excluded a successor")
  let some (_,mutant) := reference badAck "three_messages" | throw (IO.userError "bad ack")
  unless plain badAck "three_messages" && compareConstrained bad.model mutant &&
      replayC mutant trace && !replayC r trace && stateTests bad.model mutant excluded &&
      trace.all (fun s => clean mutant s && stepAt bad.model mutant s) &&
      trace.tail.all (localCB mutant) do throw (IO.userError "excluded successor")
  let some (_,dup) := reference twice "three_messages" | throw (IO.userError "duplicate")
  let some dup' := produceConstrained twice "three_messages" | throw (IO.userError "duplicate evidence")
  unless plain twice "three_messages" && compareConstrained dup'.model dup &&
      !plain missing "three_messages" && (reference missing "three_messages").isNone do
    throw (IO.userError "constraint occurrences")
  IO.println s!"FIFO {xs.length} admitted states, {raw} raw successors, {outside} excluded"

#eval compare
end F0029.Cohort.Fifo
