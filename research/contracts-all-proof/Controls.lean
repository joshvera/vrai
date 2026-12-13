import Surface.Check.Contracts
import Lean.PrivateName

/- Experimental F0026. Feed small parser graphs to the real model entry point. -/
open Surface Surface.Check

open Lean in
local macro:max "reviewed% " id:ident : term => do
  let ns := `Surface.Check.Contracts
  return mkIdent (mkPrivateNameCore ns (ns ++ id.getId.eraseMacroScopes))

private def path (name : String) (sp : Span := default) : Path := ⟨[⟨name, sp⟩], sp⟩
private def ref (name : String) (sp : Span := default) : Expr := .mk (.path (path name sp)) sp

private def fn (name : String) (params : List String) (ret : String) (body : Expr) : Item :=
  let ty := fun t => TypeExpr.mk (.path (path t) []) default
  let args := params.map fun x => Param.mk ⟨x, default⟩ (ty "u8") default
  .fn ⟨false, .fn, ⟨name, default⟩, none, args, ty ret, .mk [] body default, default⟩

private def first : Contract := ⟨"keep", "allBytes", "same"⟩
private def second : Contract := ⟨"copy", "last", "same"⟩
private def bad : Contract := ⟨"copy", "last", "never"⟩
private def overflow : Contract := ⟨"bump", "last", "same"⟩

private def fixture (name : String) (requests : Option (List Contract)) : Graph :=
  let triple := fun (c : Contract) => Expr.mk (.tuple
    [ref c.subject, ref c.admission, ref c.promise]) default
  let entries := match requests with
    | none => []
    | some cs => [ModelEntry.set ⟨"contracts", default⟩ (.mk (.seq (cs.map triple)) default) default]
  let assumes := ModelEntry.set ⟨"assumptions", default⟩ (ref "ready") default
  let x := ref "x" ⟨1, 2⟩
  let y := ref "y" ⟨3, 4⟩
  let yes := Expr.mk (.bool true) default
  let items := [
    fn "ready" [] "Bool" yes,
    fn "allBytes" ["x"] "Bool" yes,
    fn "last" ["x"] "Bool" (.mk (.binary .eq x (.mk (.bitVec "255u8") ⟨5, 10⟩)) ⟨1, 10⟩),
    fn "keep" ["x"] "u8" x,
    fn "copy" ["x"] "u8" x,
    fn "bump" ["x"] "u8" (.mk (.binary .add x (.mk (.bitVec "1u8") ⟨11, 14⟩)) ⟨1, 14⟩),
    fn "same" ["x", "y"] "Bool" (.mk (.binary .eq x y) ⟨1, 4⟩),
    fn "never" ["x", "y"] "Bool" (.mk (.bool false) default),
    Item.model ⟨⟨name, default⟩, none, assumes :: entries, default⟩]
  ⟨"test.spock", ".", [name], [], [⟨"test.spock", none, ⟨items⟩⟩]⟩

private def matchesRequests (g : Graph) (name : String) (cs : Option (List Contract)) : Bool :=
  match reviewed% selectedModel g name true, cs with
  | .error d, some [] => d.msg == "contracts requires a nonempty list of triples"
  | .ok _, some [] => false
  | .ok (info, _), _ =>
    let keys := fun (c : Contract) => (c.subject, c.admission, c.promise)
    info.contracts.map keys == (cs.getD []).map keys
  | _, _ => false

def main : IO UInt32 := do
  let cases : List (String × Option (List Contract) × Nat × UInt32) := [
    ("valid", some [first, second], 256, 0),
    ("badFirst", some [bad, first], 256, 1),
    ("badLast", some [first, bad], 256, 1),
    ("short", some [first, second], 255, 20),
    ("specError", some [overflow, first], 256, 150),
    ("noRequests", none, 256, 150),
    ("emptyList", some [], 256, 150)]
  let mut failures := 0
  for (name, cs, limit, expected) in cases do
    let g := fixture name cs
    let selected := matchesRequests g name cs
    let actual ← Contracts.check g name true true limit
    IO.println s!"{name} selected={selected} expected={expected} actual={actual}"
    if !selected || actual != expected then failures := failures + 1
  -- The entry point shares a limit across siblings. Exercise the mixed
  -- pair directly too, in both orders.
  let ok := reviewed% Verdict.success
  let short := reviewed% Verdict.incomplete
  let pairs := [(ok, short), (short, ok)]
  for (a, b) in pairs do
    let actual := reviewed% Verdict.exitCode (reviewed% Verdict.combine a b)
    IO.println s!"mixed expected=20 actual={actual}"
    if actual != 20 then failures := failures + 1
  IO.println s!"entry={cases.length} mixed={pairs.length} failures={failures}"
  return if cases.isEmpty || pairs.isEmpty || failures != 0 then 1 else 0
