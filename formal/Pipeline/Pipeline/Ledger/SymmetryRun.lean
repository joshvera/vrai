import Lean.CoreM
import Pipeline.Ledger.Symmetry
import Pipeline.Ledger.SymmetryProof
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Sym
import Pipeline.Surface.Tr.Full
import Surface.Json

namespace Pipeline.Ledger.Symmetry
open TypedTLA Pipeline.Surface.Tr

#eval show Lean.CoreM Unit from do
  for name in [``quotient, ``hasSelector, ``predicates] do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    IO.println s!"{name} depends on axioms {axioms.toList}"

/-- Bound the full, unreduced exploration. A cutoff always fails certification. -/
def limit : Nat := 4096

def cover (M : Model) : Except String VTree := do
  let states ← searchC M limit
  if states.length > limit then throw "initial states exceed cover bound"
  let sorted : Std.TreeSet Val compare := states.foldl (·.insert ·) {}
  return Tree.ofList sorted.toList

/-- Mutate the actual one-field museum model after translation. The new
invariant asks whether visitor zero is inside. Its truth changes under 0 ↔ 1. -/
def controls (M : Model) (t : VTree) (gs : List Swap) : IO Unit := do
  let p := Expr.mem (.atomLit (atomOf 1 0)) (.var "self")
  let bad := { M with invs := M.invs ++ [p] }
  let s := Val.set [.atom (atomOf 1 0)]
  let u := Val.set [.atom (atomOf 1 1)]
  unless t.mem s && t.mem u && gs.contains (atomOf 1 0, atomOf 1 1) &&
      isTrue (bad.ev (Model.env s) p) && isTrue (bad.ev (Model.env u) (.not p)) &&
      !stateTests bad s u && !check bad t gs do
    throw <| IO.userError "invalid visitor symmetry escaped"
  unless !check M (Tree.ofList [s]) gs && !check M t [] do
    throw <| IO.userError "incomplete cover or empty generators escaped"
  let masked := { bad with invs := .boolLit false :: bad.invs }
  let later := { M with invs := M.invs ++ [.mem (.atomLit (atomOf 1 2)) (.var "self")] }
  unless check later t [(atomOf 1 0, atomOf 1 1)] && !check later t gs &&
      !check masked t gs do throw <| IO.userError "missing generator or masked predicate"
  let init := Action.ret (.setInsert (.atomLit (atomOf 1 0)) .setEmpty)
  unless !check { M with init } t gs &&
      !check { M with next := .req p M.next } t gs &&
      !check { M with stepProps := [.mem (.atomLit (atomOf 1 0)) (.var "next")] } t gs do
    throw <| IO.userError "asymmetric init, next or step property escaped"
  IO.println "CONTROL rejected visitor-specific invariant (true -> false), incomplete cover and empty generators"
  IO.println "CONTROL rejected masked and second-generator violations, asymmetric init, next and step property"

def translate (graph : _root_.Surface.Graph) (name : String) (d : Declaration)
    (r : Lean.Json) : Except String (TFull × List Swap) := do
  let st ← Surface.Front.run graph name
  let (st, blocks) ← symSt st
  let names := ((setting st "symmetry").map listOf).getD [] |>.map pathLast
  unless names == d.factors.map Prod.fst && blocks == d.factors.zipIdx.map
      (fun (f,i) => (i+1,f.2)) && blocks.all (fun b => b.2 > 0 && b.2 ≤ blockSize) do
    throw "symmetry declaration differs from the inventory"
  let atoms := st.atomBases.map Prod.fst
  let domains := (entriesOf st).filterMap fun
    | .atoms _ vals _ => some (vals.map (·.text))
    | _ => none
  unless atoms.eraseDups.length == atoms.length &&
      domains.all (fun xs => xs.length ≤ blockSize && (!atoms.contains xs || domains.count xs == 1)) do
    throw "ambiguous or overlapping atom blocks"
  -- Keep the full translated model. SymModel.closed drops the constraints,
  -- step predicates and terminal setting that matter to SafeC.
  let f ← trFull st
  let M := f.model.M
  let invs ← r.getObjValAs? (List String) "invariant"
  let steps ← r.getObjValAs? (List String) "step_property"
  let qualify := fun n => f.state ++ "::" ++ n
  unless invs == (f.invNames.filter (· != Surface.typesName)).map qualify &&
      steps == f.stepPropNames.map qualify && f.invNames.length == M.invs.length &&
      f.stepPropNames.length == M.stepProps.length &&
      f.constraintNames.length == M.constraints.length &&
      f.stepConstraintNames.length == M.stepConstraints.length &&
      f.terminalName.isSome == M.terminal.isSome &&
      (← r.getObjValAs? Nat "fairness") == M.fairness.length do
    throw s!"predicate inventory mismatch {invs} vs {f.invNames}, {steps} vs {f.stepPropNames}"
  let gs := generators blocks
  unless !gs.isEmpty && gs.eraseDups.length == (d.factors.map fun f => f.2 - 1).sum do
    throw "incomplete generating set"
  return (f, gs)

def runOne (graph : _root_.Surface.Graph) (name : String) (d : Declaration)
    (r : Lean.Json) : IO Bool := do
  let failRow := fun (why : String) => do
    IO.println s!"FAILING {d.key} | {why}"
    pure false
  let (f,gs) ← match translate graph name d r with
    | .ok x => pure x
    | .error why => return ← failRow why
  let M := f.model.M
  IO.println s!"CHECK {d.key} generators={gs} inv={f.invNames} steps={f.stepPropNames} constraints={f.constraintNames} fairness={M.fairness.length}"
  -- Exercise every generator at the roots even when the full cover will
  -- exceed the bound. This partial check can only reject.
  let roots := initsC M
  if roots.isEmpty then return ← failRow "no admitted initial state"
  for g in gs do
    unless initialTests M g && roots.all (fun s => memB (exchange g s) roots) do
      return ← failRow s!"{g} initial states or initial predicates"
    unless roots.all (rawTests M g) do
      return ← failRow s!"{g} initial outgoing transitions or edge predicates"
  IO.println s!"ROOTS {d.key} passed {gs.length} generators on {roots.length} initial candidates"
  let t ← match cover M with
    | .ok x => pure x
    | .error why => return ← failRow why
  let size := t.toList.length
  if !check M t gs then
    if !closed M t then return ← failRow "initial coverage or successor closure"
    for g in gs do
      if !t.all (fun s => stateTests M s (exchange g s)) then
        return ← failRow s!"{g} invariant, constraint or terminal"
      if !t.all (rawTests M g) then return ← failRow s!"{g} raw next, fairness or edge predicate"
      if !stable M t g then return ← failRow s!"{g} admitted graph or local safety"
    return ← failRow "assumption or empty generators"
  if d.key == "examples/museum_capacity.spock ticketed_entry" then controls M t gs
  let refs ← IO.ofExcept (r.getObjValAs? (List String) "refinement")
  let temps ← IO.ofExcept (r.getObjValAs? (List String) "temporal")
  let other := f.ignored.filter fun k => k != "symmetry" && k != "expect"
  if !refs.isEmpty || !temps.isEmpty || !other.isEmpty || !f.props.isEmpty || !f.propErrs.isEmpty then
    return ← failRow s!"{size} states passed safety checks, additional requests unsupported {other} {refs} {temps}"
  IO.println s!"CERTIFIED {d.key} | states={size} generators={gs.length}"
  return true

def census (file : String) : IO Unit := do
  let mut pending := inventory.filter fun d => decide (d.evidence = .assumed)
  unless pending.length == 15 do throw <| IO.userError "expected 15 nontrivial declarations"
  let mut count := 0
  for line in ← IO.FS.lines file do
    let j ← IO.ofExcept (Lean.Json.parse line)
    let graph ← IO.ofExcept (_root_.Surface.decodeGraph j)
    let rows ← IO.ofExcept (j.getObjValAs? (List Lean.Json) "inventory")
    for name in graph.models do
      let key := graph.entry ++ " " ++ name
      if let some d := inventory.find? (fun d => d.key == key) then
        if d.evidence = .identityOnly then continue
        unless pending.any (·.key == key) do throw <| IO.userError s!"duplicate {key}"
        pending := pending.filter (·.key != key)
        let [r] := rows.filter (fun r => (r.getObjValAs? String "model").toOption == some name)
          | throw <| IO.userError s!"missing or duplicate requests for {key}"
        if ← runOne graph name d r then count := count+1
  unless pending.isEmpty do throw <| IO.userError s!"missing {pending.map (·.key)}"
  IO.println s!"TOTAL certified={count} failing={15-count}"

end Pipeline.Ledger.Symmetry

def main : List String → IO Unit
  | ["--experimental-symmetry", file] => Pipeline.Ledger.Symmetry.census file
  | _ => throw <| IO.userError "expected --experimental-symmetry GRAPHS"
