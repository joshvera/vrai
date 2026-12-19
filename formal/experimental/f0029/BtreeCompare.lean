import BtreeControls
import ModelDifferential

/- Executable comparison only. The kernel theorems do not import this module. -/
namespace F0029.Cohort.Btree
open Machine TypedTLA Pipeline LostUpdate.Differential

def suffixOf : Nat → Val → Option Val
  | 0, v => some v
  | n+1, .pair _ v => suffixOf n v
  | _, _ => none

def tag : Val → Nat
  | .inr v => 1 + tag v
  | _ => 0

/-- Follow an ordered choice at Ready and single enabled steps until
the next Ready. Check the exact phases, return value, fault flags and
all sibling successors against production at each visit. -/
def exercise (a b : Model) (v : Val) (choice : Nat) (phases : List Nat)
    (expected : Val) : Option Val := do
  let mut state := v
  for p in 0 :: phases do
    let some actual := suffixOf 11 state | none
    guard (tag actual == p && stepAt a b state && (observations a state).all isTrue)
    let (vs,false) := a.evA (Model.env state) a.next | none
    guard (vs.length == if p == 0 then 28 else 1)
    let some w := vs[if p == 0 then choice else 0]? | none
    state := w
  let some (.pair ret ready) := suffixOf 10 state | none
  guard (tag ready == 0 && decide (ret = expected) && stepAt a b state &&
    (observations a state).all isTrue && !(a.evA (Model.env state) a.next).2)
  return state

def compare : Bool := (do
  let a := tree.model
  let (_,b) ← reference btree "mc"
  let ([v],false) := a.evA (fun _ => none) a.init | none
  guard (samePolicy a b && decide (a.evA (fun _ => none) a.init = b.evA (fun _ => none) b.init))
  let ok := Val.inr (.inr (.inl (.bool false)))
  let err := Val.inr (.inr (.inr (.inl (.bool false))))
  let missing := Val.inr (.inr (.inr (.inr (.bool false))))
  -- Missing get and update, then insert keys 1 through 4. The third
  -- splits the root leaf and the fourth another leaf. A duplicate
  -- triggers a full inner root split before the insertion is rejected.
  let v ← exercise a b v 24 [1] missing
  let v ← exercise a b v 1 [9] err
  let v ← exercise a b v 0 [2,4] ok
  let v ← exercise a b v 6 [2,4] ok
  let v ← exercise a b v 12 [2,3,7,4] ok
  let v ← exercise a b v 18 [2,3,5,4] ok
  let v ← exercise a b v 18 [2,3,3,8,4] err
  let v ← exercise a b v 9 [9] ok
  let _ ← exercise a b v 25 [1] (.inr (.inl (.atom 1)))
  let (_,mutant) ← reference (patternEdit "KeyOnly" 1) "mc"
  guard (plain (patternEdit "KeyOnly" 1) "mc" && replayDead mutant trace &&
    !replayDead b trace && trace.all (stepAt blocked.model mutant))
  pure () : Option Unit).isSome

#guard compare
end F0029.Cohort.Btree
