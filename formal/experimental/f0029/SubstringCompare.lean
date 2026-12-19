import SubstringControls
import ModelDifferential

namespace F0029.Cohort.Substring
open Machine TypedTLA Pipeline LostUpdate.Differential

-- Compare the two deterministic executions in lockstep. Count local
-- checks including the last one at the self-loop. Store no history.
def walkPair (a b : Model) (start : Val) (limit : Nat) : Option Nat := do
  let mut v := start
  for k in [:limit] do
    let r := a.evA (Model.env v) a.next
    let ps := observations a v
    guard (decide (r = b.evA (Model.env v) b.next) && ps.all isTrue &&
      decide (ps = observations b v))
    let ([w],false) := r | none
    if v = w then return k+1
    v := w
  none

def comparePaths (a b : Model) (vs : List Val) (limit : Nat) : Option (Nat × Nat) := do
  let mut count := 0
  let mut longest := 0
  for v in vs do
    let n ← walkPair a b v limit
    count := count + n
    longest := max n longest
  return (count,longest)

def compareGame {n} (c : Checked least_circular_substring n) (inputs depth : Nat) : IO Unit := do
  let some (ty,r) := reference least_circular_substring n | throw (IO.userError "translation")
  let m := c.model
  let i := m.evA (fun _ => none) m.init
  let j := r.evA (fun _ => none) r.init
  unless plain least_circular_substring n && decide (ty = c.source.plan.state.core) &&
      samePolicy m r && decide (m.cfg = r.cfg) && !i.2 && !j.2 && i.1.length == inputs &&
      j.1.length == inputs && (i.1.zip j.1).all (fun (v,w) => decide (v = w)) do
    throw (IO.userError "type, policy or initialization")
  let some (steps,longest) := comparePaths m r i.1 depth |
    throw (IO.userError "action, predicate, fault or depth")
  IO.println s!"Substring {n}: {inputs} starts, {steps} visits, max {longest}"

def compareEarly : IO Unit := do
  let some (_,a) := reference finishEarly "small" | throw (IO.userError "early translation")
  let some (_,b) := reference least_circular_substring "small" | throw (IO.userError "translation")
  unless plain finishEarly "small" && samePolicy early.model a && replayInv a wrong 2 &&
      !replayErr a wrong && !isTraceB b wrong && wrong.all (stepAt early.model a) do
    throw (IO.userError "early exit")

#eval compareEarly
#eval compareGame small 127 96
end F0029.Cohort.Substring
