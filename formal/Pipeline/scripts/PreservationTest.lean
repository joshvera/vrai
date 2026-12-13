import Lean
import Pipeline.Surface.Tr.Preservation.Match
import Pipeline.Surface.Tr.Preservation.Chain

/-! Experimental #249. Check the actual accepted models separately from the proofs. -/

open Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Preservation
open Pipeline.Surface.Tr.Fragment.Preservation.Cases Surface

#eval show Lean.CoreM Unit from do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Number.translate, ``Number.term, ``Guard.translate, ``checked_result,
      ``IntegerResult.casesOf, ``Number.evaluate, ``Guard.evaluate, ``Same.append,
      ``alternatives, ``Body.preserves, ``selected_block, ``selected_step, ``retained_next,
      ``observed_iff, ``strict_boundary, ``mixed_error, ``first_arm, ``mixed_body,
      ``next_decl, ``mixed_step, ``strict_body, ``strict_step, ``match_steps,
      ``Recording.Slots.split, ``Recording.strict_block, ``Recording.mixed_block,
      ``strict_trace, ``mixed_trace, ``Trace.advance, ``Trace.front, ``Trace.accepted,
      ``strict_accepted, ``mixed_accepted, ``Corresponds.outcome, ``strict_control, ``mixed_control,
      ``Recording.require_result, ``Recording.field_add_flat, ``Recording.chain_test, ``chain_trace,
      ``chain_accepted, ``chain_recordings, ``chain_source, ``chain_outcomes, ``chain_control,
      ``chain_comparison, ``chain_receiver, ``mixed_dropped_error] do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
    IO.println s!"{name}: {axioms.toList}"

private def check (name : String) (g : Graph) (n : Int) (ns : List Int) (err : Bool) :
    IO Pipeline.Model := do
  let some src := Fragment.bounded g "demo" | throw (IO.userError s!"{name}: invalid source")
  let .ok t := accept g "demo" | throw (IO.userError s!"{name}: translation refused")
  let m := t.model.M
  let r := row "n" n
  unless decide (initial src = ([row "n" 0], false)) &&
      decide (m.evA (fun _ => none) m.init = ([.int 0], false)) && m.deadlock &&
      decide (m.cfg = Pipeline.Surface.elabCfg) do
    throw (IO.userError s!"{name}: unexpected initializer or settings")
  let a := successors src r
  let b := m.evA (targetEnv n) m.next
  unless decide (a = (ns.map (row "n"), err)) && decide (b = (ns.map TypedTLA.Val.int, err)) &&
      decide (expansion a = if err then none else some a.1) do
    throw (IO.userError s!"{name}: expected {ns}, error={err}, source={repr a}, typed={repr b}")
  unless predicate src.layout src.constraint r == some true &&
      predicate src.layout src.invariant r == some (decide (n < 2)) &&
      decide (m.constraints.map (m.ev (targetEnv n)) = [.ok (.bool true)]) &&
      decide (m.invs.map (m.ev (targetEnv n)) = [.ok (.bool (decide (n < 2)))]) do
    throw (IO.userError s!"{name}: unexpected predicates")
  IO.println s!"{name} n={n} -> {ns}, error={err}"
  return m

/-- Change exactly the operator on the accepted next action. Refuse a
missing mutation site or a control where the new action merely errors. -/
private def mutation : IO Unit := do
  for (n,ns) in [((-1 : Int), [1]), (0, []), (1, [])] do
    let m ← check "strict" (guarded strict) n ns false
    let .req (.lt l r) body := m.next | throw (IO.userError "strict guard not found")
    let mutant := TypedTLA.Action.req (.le l r) body
    let changed := m.evA (targetEnv n) mutant
    unless decide (changed = (if n == 0 then [.int 1] else ns.map TypedTLA.Val.int, false)) do
      throw (IO.userError s!"wrong non-strict result at {n}: {repr changed}")
  IO.println "mutant admitted exactly the additional boundary transition 0 -> 1 on these inputs"

/-- Corrupt one read of the real final state, then change only the
comparison in the uncorrupted model. Check both overflow sites. -/
private def chainMutations : IO Unit := do
  let g := guarded chainGuard
  let some src := Fragment.bounded g "demo" | throw (IO.userError "invalid chain")
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "chain refused")
  let .ok t := trFull st | throw (IO.userError "chain translation failed")
  let bad := { st with tyAt := st.tyAt.insert (0,128,132) .int }
  let some (.int) := (Fragment.Capture.stepCx bad).tyAtRec 0 ⟨128,132⟩
    | throw (IO.userError "receiver mutation masked")
  let .error _ := trFull bad | throw (IO.userError "wrong receiver accepted")
  let m := t.model.M
  let .req (.lt l r) body := m.next | throw (IO.userError "chain comparison missing")
  let mutant := TypedTLA.Action.req (.le l r) body
  for n in [(-3 : Int), -2, 9223372036854775806, 9223372036854775807] do
    let (ns,err) := chainOutcome n
    let expected := (ns.map TypedTLA.Val.int,err)
    let changed := if n == -2 then ([TypedTLA.Val.int 1],false) else expected
    unless decide (successors src (row "n" n) = (ns.map (row "n"),err)) &&
        decide (m.evA (targetEnv n) m.next = expected) &&
        decide (m.evA (targetEnv n) mutant = changed) do
      throw (IO.userError s!"unexpected chain result at {n}")

#eval show IO Unit from do
  chainMutations
  mutation
  let _ ← check "false" (guarded (.mk (.bool false) ⟨141,146⟩)) 0 [] false
  let _ ← check "true" (guarded (.mk (.bool true) ⟨141,145⟩)) 0 [1] false
  let _ ← check "overflow" (guarded overflow) 0 [] true
  let _ ← check "mixed" (graph [] mixed) 0 [1] true
  let _ ← check "disabled" (graph [] (choice [result 119 1, disabled])) 0 [1] false
  let _ ← check "ordered" (graph [] (choice [result 119 1, branch overflow,
    result 185 2, result 200 1, result 215 3])) 2 [1,2,1,3] true
  let _ ← check "constructor" (graph [] (matching "A")) 0 [] false
  let _ ← check "wildcard" (graph [] (matching "B")) 0 [1] false
  let short := Expr.mk (.binary .and (.mk (.bool false) ⟨125,130⟩) overflow) ⟨125,168⟩
  let _ ← check "short circuit" (guarded short) 0 [] false
  let sub := Expr.mk (.binary .sub (Fragment.Witness.field 129) (.mk (.int 1) ⟨138,139⟩)) ⟨129,139⟩
  let lt := Expr.mk (.binary .lt sub (.mk (.int 0) ⟨143,144⟩)) ⟨129,144⟩
  let _ ← check "underflow" (guarded lt) (-9223372036854775808) [] true
  let _ ← check "minimum" (guarded lt) (-9223372036854775807) [1] false
  let _ ← check "after error" (graph [] (choice [branch overflow, result 185 1])) 0 [1] true
  let unused := Stmt.let_ (.mk (.path (Fragment.Witness.path "x" 122)) ⟨122,123⟩) none
    overflow ⟨118,169⟩
  let _ ← check "strict unused let" (graph [unused] (result 185 1)) 0 [] true
  let bind := fun lo e => Stmt.let_ (.mk (.path (Fragment.Witness.path "x" (lo+4)))
    ⟨lo+4,lo+5⟩) none e ⟨lo,lo+18⟩
  let shadow := graph [bind 118 (Fragment.Witness.field 126),
    bind 140 (.mk (.int 2) ⟨148,149⟩)] (Fragment.Witness.ret 168 178 (Fragment.Witness.ref "x" 175))
  let _ ← check "nearest binder" shadow 7 [2] false
  let _ ← check "lexical" (Fragment.Witness.graph "__s") 7 [7] false
