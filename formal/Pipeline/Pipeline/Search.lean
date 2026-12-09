import Pipeline.Model
import Std.Data.TreeSet

/-!
# An untrusted search

Breadth-first search for the reachable states of a model, to feed `checkWith`. Nothing about
it is proved and nothing needs to be: a wrong set fails the check. It stops at the first
evaluation error or after `limit` states.
-/

namespace Pipeline

open TypedTLA


/-- The reachable states, in breadth-first order, or the reason the search stopped. -/
def search (M : Model) (limit : Nat := 1000000) : Except String (List Val) := Id.run do
  let i := M.evA (fun _ => none) M.init
  if i.2 then return .error "the initial states err"
  let mut seen : Std.TreeSet Val compare := {}
  let mut order : Array Val := #[]
  let mut queue : Array Val := #[]
  for s in i.1 do
    if !seen.contains s then
      seen := seen.insert s; order := order.push s; queue := queue.push s
  let mut k := 0
  while k < queue.size do
    let s := queue[k]!
    k := k + 1
    let r := M.evA (Model.env s) M.next
    if r.2 then return .error s!"a step errs from state {k}"
    for t in r.1 do
      if !seen.contains t then
        if order.size ≥ limit then return .error s!"more than {limit} states"
        seen := seen.insert t; order := order.push t; queue := queue.push t
  return .ok order.toList

/-- The reachable states in `Val.cmp` order. -/
def searchSorted (M : Model) (limit : Nat := 1000000) : Except String (List Val) := do
  let S ← search M limit
  let t : Std.TreeSet Val compare := S.foldl (·.insert ·) {}
  return t.toList

/-- Distinct states and generated transitions, as `spock check` counts them. -/
def counts (M : Model) : Except String (Nat × Nat) := do
  let S ← search M
  let gen := S.foldl (fun n s => n + (M.evA (Model.env s) M.next).1.length) 0
  return (S.length, gen + (M.evA (fun _ => none) M.init).1.length)

end Pipeline
