import Stores
import LostUpdateDifferential

namespace F0029.Stores
open Machine Pipeline LostUpdate.Differential

/-- Runtime evidence only. Check closure on a single tree, then compare
both models at every member, including all successor lists and errors. -/
def compareAll (c : Checked g n) (limit : Nat) : IO Unit := do
  let a := c.model
  let some (t,b) := reference g n | throw (IO.userError s!"missing reference: {n}")
  unless plain g n && a.plain && b.plain && a.deadlock == b.deadlock &&
      decide (c.source.plan.state.core = t) && a.invs.length == b.invs.length &&
      decide (a.evA (fun _ => none) a.init = b.evA (fun _ => none) b.init) do
    throw (IO.userError s!"model mismatch: {n}")
  let .ok xs := searchSorted a limit | throw (IO.userError s!"search failed: {n}, limit {limit}")
  IO.println s!"{n} states={xs.length}"
  let tree := Tree.ofList xs
  unless checkTree a tree do throw (IO.userError s!"incomplete or unsafe: {n}")
  for v in xs do
    unless decide (a.evA (Model.env v) a.next = b.evA (Model.env v) b.next) &&
      decide (observations a v = observations b v) do
      throw (IO.userError s!"different transitions or predicates: {n}")
  IO.println s!"{n} closed, safe and matched"

#eval compareAll requests 10000
-- Bound the reproducible exhaustion control. A larger 150,000-state run
-- also ran out of budget. An error or incomplete frontier is no verdict.
#guard match searchSorted transactions.model 10000 with
  | .error e => e == "more than 10000 states"
  | .ok _ => false
end F0029.Stores
