import QueensControls
import ModelDifferential

namespace F0029.Cohort.Queens
open Machine TypedTLA Pipeline LostUpdate.Differential

def rows (a b : Model) (states : List Val) : Option (Nat × Nat) := do
  let mut steps := 0
  let mut violations := 0
  for v in states do
    let next := a.evA (Model.env v) a.next
    let ps := observations a v
    guard (!next.2 && decide (next = b.evA (Model.env v) b.next) &&
      decide (ps = observations b v))
    let [.ok (.bool true),.ok (.bool true),.ok (.bool true),.ok (.bool empty)] := ps | none
    if !empty then violations := violations + 1
    steps := steps + next.1.length
  return (steps,violations)

def compare : IO Unit := do
  let some (ty,r) := reference queens "four" | throw (IO.userError "translation")
  let m := game.model
  let start := m.evA (fun _ => none) m.init
  unless plain queens "four" && decide (ty = game.source.plan.state.core) && samePolicy m r &&
      decide (m.cfg = r.cfg) && decide (start = ([make [[]] []],false)) &&
      decide (start = r.evA (fun _ => none) r.init) do throw (IO.userError "setup")
  if plain wrongColumn "four" || (reference wrongColumn "four").isSome ||
      (produce wrongColumn "four").isSome then throw (IO.userError "accepted push(true)")
  unless replayInv r trace 3 && !replayErr r trace && !isTraceB r forged &&
      [low,high].all (fun v => generated v == r.invs.head?.map (r.ev (Model.env v))) do
    throw (IO.userError "replay or nested range check")
  let .ok states := searchSorted m 1000 | throw (IO.userError "evidence search")
  let .ok prod := searchSorted r 1000 | throw (IO.userError "production search")
  unless states.length == 785 && prod.length == states.length &&
      (prod.zip states).all (fun (v,w) => decide (v = w)) do
    throw (IO.userError "different reachable sets")
  let some (steps,bad) := rows m r states | throw (IO.userError "action, fault or predicate")
  unless bad > 0 do throw (IO.userError "missing solution")
  IO.println s!"Queens matched at {states.length} states, {steps} steps, {bad} violations"

#eval compare
end F0029.Cohort.Queens
