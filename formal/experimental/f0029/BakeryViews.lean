import BakeryControls
import ModelDifferential

namespace F0029.Cohort.Bakery
open Machine TypedTLA Pipeline LostUpdate.Differential

-- Exercise both orientations, all pairs of labels and tickets, every
-- unchecked set of the first process and both choices of its target.
-- These synthetic receivers need not pass the initialization filter.
def compareViews : IO Unit := do
  let some (t,r) := reference bakery "two_procs" | throw (IO.userError "translation")
  let m := tickets.model
  unless plain bakery "two_procs" && decide (t = tickets.source.plan.state.core) &&
      samePolicy m r do throw (IO.userError "type or policy")
  let mut count := 0
  for p in phases do
    for q in phases do
      for n in [0,1,2] do
        for k in [0,1,2] do
          for x in [false,true] do
            for y in [false,true] do
              for z in [false,true] do
                let a : Cell := ⟨n,choosing p,x,y,2-k,z,p⟩
                let b : Cell := ⟨k,choosing q,false,true,n,true,q⟩
                for i in [false,true] do
                  unless stepAt m r (enc i a b) do
                    throw (IO.userError s!"different transitions, faults or observations at {count}")
                  count := count + 1
  let some (_,w) := reference bypass "two_procs" | throw (IO.userError "mutant translation")
  unless count == 11664 && plain bypass "two_procs" && samePolicy broken.model w &&
      path.all (fun v => stepAt broken.model w v && stepAt m r v) &&
      !(r.evA (Model.env tie) r.next).1.contains skipped &&
      (w.evA (Model.env tie) w.next).1.contains skipped &&
      (w.evA (Model.env skipped) w.next).1.contains both do
    throw (IO.userError "missing case or different tie behavior")
  IO.println s!"Bakery matched at {count} synthetic views and on both sides of the W2 mutation"

#eval compareViews
end F0029.Cohort.Bakery
