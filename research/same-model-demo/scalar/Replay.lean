import Pipeline.Surface.Tr.Preservation.StrictLet
import Pipeline.Constrained
import Surface.Json
import SpockIR.Constraint
import SpockIR.Json

open Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment Pipeline.Surface.Tr.Fragment.Preservation

-- Specialize the imported result on the witness term only. The JSON
-- comparison below is executable and does not transport this result.
open Cases in
example : ∃ s t, Valid (letGraph true) "demo" s ∧
    Corresponds (letGraph true) s (letWrites true) t ∧
    successors s (row "n" 0) = ([row "n" 2], false) ∧
    t.model.M.evA (targetEnv 0) t.model.M.next = ([.int 2], false) := by
  obtain ⟨s, _, v, _⟩ := let_control true
  obtain ⟨t, c, out⟩ := let_outcomes v
  exact ⟨s, t, v, c, let_source v 0, out 0⟩

-- Fixed instance. Check every member and the complete raw list at every member.
-- No verdict, search count or Rust trace enters this computation.
def main : IO Unit := do
  let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "graph.json") >>= Surface.decodeGraph)
  let some s := bounded g "demo" | throw (IO.userError "outside #249 fragment")
  let t ← IO.ofExcept (accept g "demo")
  let m := t.model.M
  let p ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "capture__demo.json") >>= SpockIR.decodeProgram)
  let .ok c := SpockIR.Ctx.load p | throw (IO.userError "IR constants")
  let [0, stop] ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "states.json") >>=
      Lean.fromJson? (α := List Int))
    | throw (IO.userError "expected reset and endpoint")
  let witness := Surface.encGraph g == Surface.encGraph (Cases.letGraph true)
  unless (stop == 2 || stop == 1) && witness == (stop == 2) do
    throw (IO.userError "wrong graph or endpoint")
  unless t.invNames == ["safe"] && m.invs.length == 1 && m.constraints.length == 1 &&
      m.deadlock && m.terminal.isNone && t.ignored.isEmpty && t.propErrs.isEmpty &&
      p.state == 1 && p.model.deadlock && p.model.invariants == [1] && p.model.constraints == [0] &&
      p.fns.toList.map (·.name) == ["S::allowed","S::safe"] do
    throw (IO.userError "wrong predicates")
  unless initial s == ([row "n" 0],false) && m.evA (fun _ => none) m.init == ([.int 0],false) &&
      c.initStates.toOption == some [.struct 1 [.int 0]] do
    throw (IO.userError "initial expansion")
  for n in [0,stop] do
    let r := row "n" n
    let x := TypedTLA.Val.int n
    let y := SpockIR.Val.struct 1 [.int n]
    let ok := decide (n < 2)
    unless predicate s.layout s.constraint r == some true && m.stateIn x == some true &&
        (c.stateIn y).toOption == some true &&
        predicate s.layout s.invariant r == some ok && m.allOf (Pipeline.Model.env x) m.invs == some ok &&
        (c.predicate 1 y).toOption == some ok do
      throw (IO.userError s!"predicate at {n}")
    unless successors s r == ([row "n" stop],false) &&
        m.evA (targetEnv n) m.next == ([.int stop],false) &&
        (c.successors y).toOption == some [.struct 1 [.int stop]] do
      throw (IO.userError s!"raw expansion at {n}")
    IO.println s!"n={n} allowed=true safe={ok} next=[{stop}] error=false"
  let safe := stop == 1
  unless Pipeline.verifyCK m 16 == safe && Pipeline.refuteCB m 16 == !safe do
    throw (IO.userError "typed replay")
  IO.println s!"letGraph(true)={witness} verifyCK={safe} refuteCB={!safe}"
