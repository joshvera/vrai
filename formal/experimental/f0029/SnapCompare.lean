import SnapControls
import ModelDifferential

namespace F0029.Stores.Snapshot
open Machine TypedTLA Pipeline LostUpdate.Differential

def tables : List Table :=
  let values := missing :: vals.map Val.inr
  values.flatMap fun x => values.map fun y k => if k = .atom 0 then x else y

def subsets : List (List Val) := [[],[.atom 0],[.atom 1],keys]

-- Vary the entire local view of one open transaction. Other open
-- transactions see the current store, with no prior writes. Synthetic
-- states stress both enabled and suppressed actions, including conflicts.
def compareViews : IO Unit := do
  let some (t,r) := reference snapshot "small" | throw (IO.userError "translation")
  let a := transactions.model
  let init := a.evA (fun _ => none) a.init
  unless plain snapshot "small" && decide (t = transactions.source.plan.state.core) &&
      samePolicy a r && decide (init = ([enc start],false)) &&
      decide (init = r.evA (fun _ => none) r.init) do
    throw (IO.userError "different type, policy or start")
  let mut count := 0
  for u in ids do
    for tx in [[u],ids] do
      for st in tables do
        for own in tables do
          for w in subsets do
            for m in subsets do
              let s : World := ⟨st,tx,put (fun v => if v ∈ tx then st else empty) u own,
                put start.written u w,put start.missed u m⟩
              unless stepAt a r (enc s) do
                throw (IO.userError s!"different transitions, faults or observations at {count}")
              count := count + 1
  unless count == 7776 && isTraceB r notifiedTrace && notifiedTrace.all (stepAt a r) do
    throw (IO.userError "missing case or different commit")
  for (g,b,tr) in [(dirty,stale.model,staleTrace),(silent,quiet.model,silentTrace)] do
    let some (_,p) := reference g "small" | throw (IO.userError "mutant translation")
    unless plain g "small" && samePolicy b p && replayInv p tr 0 && !replayErr p tr &&
        tr.all (stepAt b p) && !isTraceB r tr do
      throw (IO.userError "different mutant replay")
  IO.println s!"Snapshot store matched at {count} synthetic views, initialization and three traces"

#eval compareViews
end F0029.Stores.Snapshot
