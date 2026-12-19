import ParametricBase
/- A proposed finite witness to a false universally quantified step.
The input contains a size, an initial tag and a chronological list of
writes. Check actual reachability and enabledness by clean replay. -/
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline Parametric
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

abbrev Updates := List (Nat × List Bool)
elab "updates%" : term => do
  let j ← Lean.ofExcept (Lean.Json.parse (← IO.FS.readFile "witness.json"))
  let size ← Lean.ofExcept (j.getObjValAs? Nat "size")
  let initial ← Lean.ofExcept (j.getObjValAs? (List Bool) "initial")
  let writes ← Lean.ofExcept (j.getObjValAs? Updates "writes")
  return Lean.toExpr (size,initial,writes)

def proposal : Nat × List Bool × Updates := updates%
def width := proposal.1
def target := instanceAtSize width (by decide +kernel)
def tag (path : List Bool) : Val :=
  path.foldr (fun right v => if right then .inr v else .inl v) (.bool false)

def applyWrite (m : Entries) (w : Nat × List Bool) :=
  updateMapEntries m (.atom w.1) (tag w.2)

def startMap := initialMap width (tag proposal.2.1)
def prefixWrites := proposal.2.2.dropLast
def before := prefixWrites.foldl applyWrite startMap
def after := applyWrite before (proposal.2.2.getLast (by decide +kernel))

-- Keep every proposal state, in the order required by replayInv.
def path (m : Entries) : Updates → List Val
  | [] => [.map m]
  | w :: ws => path (applyWrite m w) ws ++ [.map m]

def history := Val.map after :: path startMap prefixWrites

end F0029.Induction.Run
