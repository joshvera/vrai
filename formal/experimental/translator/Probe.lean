import Pipeline.Surface.Tr.Accept
import Graph
import Agreement

namespace Probe273
open Pipeline.Surface

def reference (st : _root_.Surface.Check.St) : Except String Tr.SExpr := do
  let some refs := Tr.setting st "invariants" | throw "missing setting"
  let [r] := Tr.listOf refs | throw "invariant count"
  let .mk (.path p) _ := r | throw "expected path"
  unless p.span.lo == 450 && p.span.hi == 457 &&
      p.segments.map (·.text) == ["S", "safe"] do throw "invariant path"
  return r

def resolve (st : _root_.Surface.Check.St) (r : Tr.SExpr) : Except String String := do
  let p ← Tr.refPath r
  -- Tr.pathKey alone can produce the same string from unrecorded source text.
  let some (.fn recorded) := st.resAt.get? (0, p.span.lo, p.span.hi)
    | throw "no recorded function"
  let (f, u, key) ← Tr.refFn st r
  unless recorded == "S::safe" && recorded == key && u == 0 &&
      f.name.text == "safe" && f.name.span.lo == 279 && f.name.span.hi == 283 &&
      f.kind == .fn && f.selfParam.isSome && f.params.isEmpty do throw "declaration"
  return key

def identify (g : _root_.Surface.Graph) (t : Tr.TFull) :
    Except String (String × TypedTLA.Expr) := do
  let st ← Front.run g "demo"
  let r ← reference st
  let key ← resolve st r
  let (_, S) ← Tr.stateOf st
  unless S == t.model.S && S == TypedTLA.Ty.int do throw "layout"
  unless !t.assumptionsOnly && t.invNames == ["safe"] do throw "invariant names"
  let pred ← Tr.statePred st S r
  return (key, pred.e)

def project (g : _root_.Surface.Graph) : Except String Row :=
  combine (Tr.accept g "demo") (identify g) (fun t => t.model.M)

-- Leave the graph intact. Remove exactly the checked path from a copy of the checker state.
def missingRecord (g : _root_.Surface.Graph) : Except String Unit := do
  let st ← Front.run g "demo"
  let r ← reference st
  let s := { st with resAt := st.resAt.erase (0, 450, 457) }
  let (_, _, fallback) ← Tr.refFn s r
  unless fallback == "S::safe" do throw "control did not reproduce textual fallback"
  let .error "no recorded function" := resolve s r | throw "missing record control failed"
  return ()

end Probe273
