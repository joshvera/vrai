import Lean
import Surface.Json
import Pipeline.Surface.Tr.Families.ComparisonModel

namespace Pipeline.Surface.Tr.Fragment.Families.Comparisons.Controls
open _root_.Surface TypedTLA

private def audited : List Lean.Name := [
  ``different, ``atMost, ``greater, ``atLeast, ``fixed, ``subset, ``Inputs.sound, ``sound, ``complete, ``excluded]

#eval show Lean.CoreM Unit from do
  for name in audited do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {audited.length} comparison axiom reports"

private def ctx (ty : Check.Ty) : Cx :=
  { unit := 0, fn := "test", st := {
    units := #[], model := default, tyAt := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty).insert (0,1,2) ty } }

private def read (cx : Cx) (op : _root_.Surface.BinaryOp) (l r : SExpr) : IO Bool := do
  let t ← IO.ofExcept (trAt 32 .empty (fun _ => none) cx .bool (.mk (.binary op l r) ⟨1,6⟩))
  let .ok (.bool b) := evalM elabCfg .empty (fun _ => none) t.e
    | throw <| IO.userError "expected a Boolean result"
  return b

private def check (cx : Cx) (l r : SExpr) (a b : Int) : IO Unit := do
  let results ← [.ne,.le,.gt,.ge].mapM fun op => read cx op l r
  unless results == [a != b,decide (a ≤ b),decide (a > b),decide (a ≥ b)] do
    throw <| IO.userError s!"wrong comparisons for {a} and {b}, got {results}"

#eval show IO Unit from do
  let cx := ctx .int
  let r : SExpr := .mk (.int 1) ⟨5,6⟩
  for n in [0,1,2] do
    let l : SExpr := .mk (.int n) ⟨1,2⟩
    unless (inputs 0 "n" cx Preservation.Γ 16 995 .neInt l r).isSome &&
        (inputs 0 "n" cx Preservation.Γ 16 995 .le l r).isSome &&
        (inputs 0 "n" cx Preservation.Γ 16 995 .gt l r).isSome &&
        (inputs 0 "n" cx Preservation.Γ 16 995 .ge l r).isSome do
      throw <| IO.userError "integer comparison refused"
    check cx l r n 1
    let bits := ctx (.bv false 8)
    check bits l r n 1
    if (inputs 0 "n" bits Preservation.Γ 16 995 .ge l r).isSome then
      throw <| IO.userError "ordinary comparison accepted fixed-width dispatch"
  let yes : SExpr := .mk (.bool true) ⟨1,2⟩
  let no : SExpr := .mk (.bool false) ⟨5,6⟩
  unless (inputs 0 "n" (ctx .bool) Preservation.Γ 16 995 .neBool yes no).isSome &&
      (← read (ctx .bool) .ne yes no) do throw <| IO.userError "Boolean disequality"
  let one : SExpr := .mk (.int 1) ⟨1,2⟩
  let sets := ctx (.set .int)
  if (inputs 0 "n" sets Preservation.Γ 16 995 .le one r).isSome then
    throw <| IO.userError "integer <= bypassed the left operand's set layout"
  IO.println "Checked comparison direction, equality boundary and overload selection"

end Pipeline.Surface.Tr.Fragment.Families.Comparisons.Controls

/-- The rest of whole-model-refusals checks the graph keys against the
inventory. Count only exclusions proved for *both* grammars here. -/
def main : List String → IO Unit
  | [graphs] => do
    let mut total := 0
    let mut refused : Std.TreeMap String Nat := {}
    for line in ← IO.FS.lines graphs do
      let g ← IO.ofExcept (Lean.Json.parse line >>= _root_.Surface.decodeGraph)
      for m in g.models do
        total := total + 1
        let some why := Pipeline.Surface.Tr.Fragment.Whole.firstRefusal g m
          | throw <| IO.userError s!"compare both predicate grammars on {g.entry} {m}"
        refused := refused.insert why (refused.getD why 0 + 1)
    unless total == 264 do throw <| IO.userError s!"expected 264 models, received {total}"
    for (why,n) in refused.toList do IO.println s!"Comparisons excluded {n} by {why}"
    IO.println s!"Comparisons excluded all {total} models before and after by Whole.necessary"
  | _ => throw <| IO.userError "expected parser graphs"
