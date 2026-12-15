import Surface.Json

namespace Probe273
open Surface

-- Closed syntax for the independent kernel attempt. No JSON decoding in this term.
private def idAt (s : String) (n : Nat) : Ident := ⟨s, n, n + s.length⟩
private def path (s : String) (n : Nat) : Path := ⟨[idAt s n], n, n + s.length⟩
private def ty (s : String) (n : Nat) : TypeExpr := .mk (.path (path s n) []) (path s n).span
private def ref (s : String) (n : Nat) : Expr :=
  let span : Span := ⟨n, n + 3 + s.length⟩
  .mk (.path ⟨[idAt "S" n, idAt s (n+3)], span⟩) span
private def field (n : Nat) : Expr :=
  .mk (.field (.mk .selfValue ⟨n,n+4⟩) (idAt "n" (n+5))) ⟨n,n+6⟩
private def state (n : Nat) (v : Expr) (hi : Nat) : Expr :=
  .mk (.struct (path "S" n) [] [(idAt "n" (n+4), some v)] none) ⟨n,hi⟩

def literal : Graph :=
  let start : FnItem := ⟨false, .action, idAt "start" 57, none, [], ty "S" 68,
    .mk [] (state 72 (.mk (.int 0) ⟨79,80⟩) 82) ⟨70,84⟩, ⟨50,84⟩, []⟩
  let inc : Expr := .mk (.binary .add (field 128) (.mk (.int 1) ⟨137,138⟩)) ⟨128,138⟩
  let step : FnItem := ⟨false, .action, idAt "step" 96, some ⟨.move,101,105⟩, [], ty "S" 110,
    .mk [.let_ (.mk (.path (path "x" 122)) ⟨122,123⟩) none
           (.mk (.binary .add inc (.mk (.int 1) ⟨141,142⟩)) ⟨128,142⟩) ⟨118,143⟩,
         .let_ (.mk (.path (path "x" 149)) ⟨149,150⟩) none (.mk (.int 2) ⟨153,154⟩) ⟨145,155⟩]
      (state 168 (.mk (.path (path "x" 175)) ⟨175,176⟩) 178) ⟨112,233⟩, ⟨89,233⟩, []⟩
  let allowed : FnItem := ⟨false, .fn, idAt "allowed" 241, some ⟨.move,249,253⟩, [], ty "Bool" 258,
    .mk [] (.mk (.bool true) ⟨265,269⟩) ⟨263,271⟩, ⟨238,271⟩, []⟩
  let safe : FnItem := ⟨false, .fn, idAt "safe" 279, some ⟨.move,284,288⟩, [], ty "Bool" 293,
    .mk [] (.mk (.binary .lt (field 300) (.mk (.int 2) ⟨309,310⟩)) ⟨300,310⟩) ⟨298,312⟩, ⟨276,312⟩, []⟩
  let file : File := ⟨[
    .type ⟨idAt "E" 5, [], .variant [⟨idAt "A" 11,.none,11,12⟩,⟨idAt "B" 15,.none,15,16⟩], 0,16⟩,
    .struct ⟨idAt "S" 24, [], [⟨idAt "n" 28, ty "Int" 31, 28,34⟩], [], 17,36⟩,
    .impl ⟨[],[],none,[],idAt "S" 42,[],[start,step,allowed,safe],37,314⟩,
    .spec ⟨idAt "behavior" 320, [.set (idAt "init" 331) (ref "start" 338) ⟨331,347⟩,
      .set (idAt "next" 348) (ref "step" 355) ⟨348,363⟩],315,365⟩,
    .model ⟨idAt "demo" 372, none, [.spec (path "behavior" 390) ⟨383,399⟩,
      .set (idAt "constraints" 404) (.mk (.seq [ref "allowed" 419]) ⟨418,430⟩) ⟨404,431⟩,
      .set (idAt "invariants" 436) (.mk (.seq [ref "safe" 450]) ⟨449,458⟩) ⟨436,459⟩,
      .set (idAt "deadlock" 464) (.mk (.bool true) ⟨475,479⟩) ⟨464,480⟩],366,482⟩]⟩
  ⟨"capture.spock", ".", ["demo"], [("demo",none)], [⟨"capture.spock",some "capture",file⟩]⟩

-- Inventory is external to Surface.Graph. Check both encodings against all saved bytes.
def decode (text : String) : Except String Graph := do
  let g ← Lean.Json.parse text >>= Surface.decodeGraph
  let inventory ← Lean.Json.parse
    r#"[{"fairness":0,"invariant":["S::safe"],"model":"demo","refinement":[],"step_property":[],"temporal":[]}]"#
  for x in [g,literal] do
    let obj ← (encGraph x).getObj?
    unless (Lean.Json.obj (obj.insert "inventory" inventory)).compress ++ "\n" == text do
      throw "graph bytes"
  return g
end Probe273
