import Pipeline.Surface.Tr.FragmentComplete
import Surface.Json

open Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment

-- Run separately with the #248 imports. No tables from #249.
def main : IO Unit := do
  let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "graph.json") >>= Surface.decodeGraph)
  let some s := bounded g "demo" | throw (IO.userError "outside Fragment.Valid")
  unless s.init.path == ["S","start"] && s.next.path == ["S","step"] &&
      s.constraint.path == ["S","allowed"] && s.invariant.path == ["S","safe"] do
    throw (IO.userError "wrong request")
  let t ← IO.ofExcept (accept g "demo")
  unless t.invNames == ["safe"] && t.ignored.isEmpty && t.propErrs.isEmpty &&
      t.model.M.deadlock && t.model.M.terminal.isNone do
    throw (IO.userError "incomplete acceptance")
  IO.println s!"bounded {s.size.nodes} {s.size.depth} demo S::safe accepted"
