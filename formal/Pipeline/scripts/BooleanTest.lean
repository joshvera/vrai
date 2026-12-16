import Lean
import Pipeline.Surface.Tr.Families.BooleanModel

namespace Pipeline.Surface.Tr.Fragment.Families.Boolean
open _root_.Surface TypedTLA

private def cx : Cx := { st := { units := #[], model := default }, unit := 0, fn := "guard" }
private def lit (b : Bool) : SExpr := .mk (.bool b) ⟨0,1⟩
private def bin (op : _root_.Surface.BinaryOp) (l r : SExpr) : SExpr := .mk (.binary op l r) ⟨0,9⟩

-- Well typed but distinguishable. A failed translation cannot kill a mutation.
private def check (e : SExpr) (expected : EvalRes) (fuel := 8) : IO Unit := do
  match trAt fuel .empty (fun _ => none) cx .bool e with
  | .error msg => throw <| IO.userError msg
  | .ok t =>
    unless evalM { ints := .checked64 } .empty (fun _ => none) t.e == expected do
      throw <| IO.userError "unexpected Boolean result"

#eval show Lean.CoreM Unit from do
  for name in [``disjunction, ``implication, ``Formula.translate, ``leafSound, ``sound,
      ``complete, ``excluded] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  for x in [false,true] do
    for y in [false,true] do
      check (bin .or (lit x) (lit y)) (.ok (.bool (x || y))) 5
      check (bin .implies (lit x) (lit y)) (.ok (.bool (!x || y))) 5
  let bad := bin .lt (.mk (.int 9223372036854775808) ⟨2,3⟩) (.mk (.int 0) ⟨4,5⟩)
  for (op,skip) in [(_root_.Surface.BinaryOp.or,true),(.implies,false)] do
    check (bin op (lit skip) bad) (.ok (.bool true))
    check (bin op (lit (!skip)) bad) .err
    check (bin op bad (lit true)) .err
  let mixed := bin .implies (bin .or (lit false) (lit true)) (lit false)
  unless (certify 0 cx 8 mixed).isSome && (certify 0 cx 999 mixed).isSome &&
      (certify 0 cx 7 mixed).isNone &&
      (certify 0 cx 999 (bin .or (lit true) (.mk (.int 0) ⟨3,4⟩))).isNone do
    throwError "unexpected source coverage for Boolean operands"
  check mixed (.ok (.bool false))
  unless (trAt 7 .empty (fun _ => none) cx .bool mixed).isOk == false do
    throwError "expected nested Boolean expression to exhaust at fuel 7"
  IO.println "Verified Boolean rules, 7 audits, truth tables, overflow and fuel boundary"

end Pipeline.Surface.Tr.Fragment.Families.Boolean
