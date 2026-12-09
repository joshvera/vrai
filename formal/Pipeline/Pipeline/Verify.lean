import Pipeline.Check
import Pipeline.Search

/-!
# `verify`: search and check in one closed term

No certificate: a verdict is the proposition `verify M = true`, closed by `decide +kernel` (small
models, `verifyK` with a structural search) or `native_decide` (`verifyN`, with `Std.TreeSet`).
The searches are unproved and need not be: `verifyK_sound` and `verifyN_sound` hold for any
tree the search returns, because `checkTree` checks it.
-/

namespace Pipeline

open TypedTLA

namespace SearchK

/-- Add the new states of `ys` to `t`, collecting them (the next frontier). -/
def addAll : List Val → VTree → List Val → VTree × List Val
  | [], t, acc => (t, acc)
  | y :: ys, t, acc => match t.ins y with
    | (t', true) => addAll ys t' (y :: acc)
    | (t', false) => addAll ys t' acc

/-- One breadth-first level. -/
def level (M : Model) : List Val → VTree → List Val → VTree × List Val
  | [], t, nxt => (t, nxt)
  | s :: rest, t, nxt =>
    match addAll (evA (Model.env s) M.next).1 t nxt with
    | (t', nxt') => level M rest t' nxt'

/-- Breadth-first search, structural on `fuel` levels, rebalancing after each level. -/
def bfs (M : Model) : Nat → List Val → VTree → VTree
  | 0, _, t => t
  | _, [], t => t
  | fuel + 1, fr, t => match level M fr t [] with
    | (t', nxt) => bfs M fuel nxt t'.rebal

/-- The states reachable from `seeds`. -/
def searchFrom (M : Model) (seeds : List Val) (fuel : Nat) : VTree :=
  match addAll seeds .leaf [] with
  | (t, fr) => bfs M fuel fr t.rebal

def search (M : Model) (fuel : Nat) : VTree :=
  searchFrom M (sortVals (evA (fun _ => none) M.init).1) fuel

end SearchK

/-- Search and check, for the kernel. `fuel` bounds the search's depth; too little fails. -/
def verifyK (M : Model) (fuel : Nat := 1000) : Bool := checkTree M (SearchK.search M fuel)

/-- Search and check, for the compiler. -/
def verifyN (M : Model) : Bool :=
  match searchSorted M with
  | .ok S => checkTree M (VTree.ofList S)
  | .error _ => false

theorem verifyK_sound {M : Model} {fuel : Nat} (h : verifyK M fuel = true) : Safe M :=
  checkTree_sound M _ h

theorem verifyN_sound {M : Model} (h : verifyN M = true) : Safe M := by
  unfold verifyN at h
  split at h
  · exact checkTree_sound _ _ h
  · cases h

end Pipeline
