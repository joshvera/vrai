import Surface.Check.Contracts
import Lean.PrivateName

open Lean in
local macro:max "reviewed% " id:ident : term => do
  let ns := `Surface.Check.Contracts
  return mkIdent (mkPrivateNameCore ns (ns ++ id.getId.eraseMacroScopes))

/- Experimental F0026. Resolved evaluator inputs, bypassing the parser. -/
open Surface Surface.Check

private def path (name : String) (sp : Span := default) : Path := ⟨[⟨name, sp⟩], sp⟩

private def fn (name : String) (params : List String) (ret : String) (body : Expr) : FnItem :=
  let ty := fun t => TypeExpr.mk (.path (path t) []) default
  let args := params.map fun x => Param.mk ⟨x, default⟩ (ty "u8") default
  ⟨false, .fn, ⟨name, default⟩, none, args, ty ret, .mk [] body default, default⟩

private def contract : Contract := ⟨"bump", "room", "raised"⟩

private def fixture (name : String) (admission body promise : Expr) : St :=
  { units := #[]
    model := ⟨⟨name, default⟩, default, []⟩
    fnDefs := Std.HashMap.ofList [
      ("room", (fn "room" ["x"] "Bool" admission, 0)),
      ("bump", (fn "bump" ["x"] "u8" body, 0)),
      ("raised", (fn "raised" ["x", "y"] "Bool" promise, 0))]
    resAt := Std.HashMap.ofList [((0, 1, 2), .local_ "x"), ((0, 3, 4), .local_ "y")] }

private def variableAt (name : String) (sp : Span) : Expr := .mk (.path (path name sp)) sp
private def x := variableAt "x" ⟨1, 2⟩
private def y := variableAt "y" ⟨3, 4⟩
private def op (kind : BinaryOp) (a b : Expr) : Expr := .mk (.binary kind a b) ⟨5, 9⟩
private def inc := op .add x (.mk (.bitVec "1u8") default)
private def room := op .lt x (.mk (.bitVec "255u8") default)
private def raised := op .eq y inc
private def always : Expr := .mk (.bool true) default

-- A generic specError could also mean an unsupported expression.
-- Check the failing call itself at the boundary, including the error site.
private def overflowAtLast (st : St) (name : String) (args : List (reviewed% Scalar)) : Bool :=
  match reviewed% call st {} name args with
  | .error (reviewed% Failure.undefined sp reason) =>
    sp == Span.mk 5 9 && reason == "fixed-width integer overflow"
  | _ => false

def main : IO UInt32 := do
  let last := reviewed% Scalar.byte 255
  let checks : List (St × Nat × UInt32 × Option (String × List (reviewed% Scalar))) := [
    (fixture "success" room inc raised, 256, 0, none),
    (fixture "empty" (op .lt x x) inc raised, 256, 1, none),
    (fixture "falsePromise" room x raised, 256, 1, none),
    (fixture "checkedOverflow" always inc always, 256, 150,
      some (contract.subject, [last])),
    (fixture "undefinedAdmission" (op .gt inc x) x always, 256, 150,
      some (contract.admission, [last])),
    (fixture "undefinedPromise" always x (op .gt inc x), 256, 150,
      some (contract.promise, [last, last])),
    (fixture "short" room inc raised, 255, 20, none)]
  let mut failures := 0
  for (st, limit, expected, detail) in checks do
    let actual := reviewed% Verdict.exitCode (← reviewed% enumerate st {} contract true limit)
    let detailOK := detail.all fun (name, args) => overflowAtLast st name args
    if actual != expected || !detailOK then
      IO.eprintln s!"{st.model.name.text} expected {expected}, got {actual}, detailOK={detailOK}"
      failures := failures + 1
  IO.println s!"controls={checks.length} failures={failures}"
  return if checks.isEmpty || failures != 0 then 1 else 0
