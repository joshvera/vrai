import ChamControls
import ModelDifferential

namespace F0029.Cohort.Cham
open Machine TypedTLA Pipeline LostUpdate.Differential

def resized (g : _root_.Surface.Graph) (n m : Int) :=
  Machine.Controls.transform g fun
    | .const k (.mk (.int _) s) sp => .const k (.mk (.int (if k.text == "N" then n else m)) s) sp
    | e => e

def compareChanges : IO Unit := do
  for g in [incomplete,wrongArgument] do
    if plain g "four" || (reference g "four").isSome || (produce g "four").isSome then
      throw (IO.userError "accepted incomplete match or invalid recursive actual")
  let some (_,p) := reference solo "four" | throw (IO.userError "solo translation")
  let some (_,q) := reference chameneos "four" | throw (IO.userError "original translation")
  unless plain solo "four" && samePolicy broken.model p && replayInv p trace 1 &&
      !replayErr p trace && !isTraceB q trace && trace.all (stepAt broken.model p) do
    throw (IO.userError "solo replay")
  for d in [3,4] do
    let atFuel := {p with cfg := {p.cfg with fuel := d}}
    unless atDepth d == atFuel.invs[1]?.map (atFuel.ev (Model.env (roundState 4 none))) &&
        replayErr atFuel trace == (d == 3) && replayInv atFuel trace 1 == (d == 4) do
      throw (IO.userError "depth boundary")
  for n in [1,2,3], m in [2,3,4] do
    for input in [chameneos,reversed] do
      let g := resized input n m
      let some (ty,r) := reference g "four" | throw (IO.userError "resized translation")
      let some c := produce g "four" | throw (IO.userError "resized derivation")
      unless plain g "four" && decide (ty = c.source.plan.state.core) &&
          samePolicy c.model r && agree c.model r 2 do throw (IO.userError "resized steps")
  IO.println "Chameneos matched two refusals, solo replay, both depths and six match variants"

#eval compareChanges
end F0029.Cohort.Cham
