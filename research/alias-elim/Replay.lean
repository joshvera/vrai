import Pipeline.Lowering.Compare

open TypedTLA Pipeline.Lowering

-- Typed reductions from codex/lowering-six at 5de0e6a9 and ca95ba6 (early).
structure Fixture where
  id : String
  left : Action
  right : Action
  control : Action
  candidates : List Val
  controlCandidates : List Val

def singleton (e : Expr) : Expr := .setInsert e .setEmpty

/-- Project one returned field, preserving the map binder for keyed initializers. -/
def constructorAlias (id : String) (keyed : Bool) (value changed : Expr) (v w : Val) : Fixture :=
  let finish (x : Var) : Action :=
    .ret (if keyed then .mapOf "k" (singleton (.intLit 0)) (.var x)
      else .pair (.var x) (.boolLit false))
  let result (value : Val) : Val :=
    if keyed then .map [(.int 0, value)] else .pair value (.bool false)
  ⟨id, .letAct "ctor" value (finish "ctor"),
    .letAct "ctor" value (.letAct "h" (.var "ctor") (finish "h")),
    .letAct "ctor" changed (.letAct "h" (.var "ctor") (finish "h")),
    [result v], [result w]⟩

/-- Project the `write` call out of the choice over keys, keeping its parameter alias. -/
def keyedWrite (id : String) : Fixture :=
  let chooseKey := Action.oneOf "key" (.setInsert (.intLit 0) .setEmpty)
  let write (x : Var) : Action := .ret (.add (.var x) (.intLit 1))
  ⟨id, chooseKey (write "key"),
    chooseKey (.letAct "write.k" (.var "key") (write "write.k")),
    chooseKey (.letAct "write.k" (.var "key") (.ret (.add (.var "write.k") (.intLit 2)))),
    [.int 1], [.int 2]⟩

def fixtureSet (early : Bool) : List Fixture :=
  let cell (id : String) (keyed : Bool := false) :=
    constructorAlias id keyed (.intLit 0) (.intLit 1) (.int 0) (.int 1)
  let requireState (x : Var) (tag : Int) :=
    let guard := if early then Expr.eq (.var x) (.intLit tag)
      else .forallIn "p" (singleton (.intLit tag)) (.eq (.var x) (.var "p"))
    Action.req guard (.ret (.var x))
  let byz := Fixture.mk "bcast_byz/no_bcast:init"
    (.letAct "computed" (.intLit 0) (requireState "computed" 0))
    (.letAct "computed" (.intLit 0) (.letAct "s" (.var "computed") (requireState "s" 0)))
    (.letAct "computed" (.intLit 0) (.letAct "s" (.var "computed") (requireState "s" 1)))
    [.int 0] []
  let chooseProcess := Action.oneOf "p" (singleton (.intLit 0))
  let received (x : Var) (tag : Int) :=
    if early then Action.ret (.pair (.var x) (.intLit tag))
    else Action.oneOf "msgs" (singleton (singleton (.intLit 0)))
      (.req (.letIn "s" (.var "msgs") (.forallIn "member" (singleton (.var x))
        (.mem (.var "member") (.var "s")))) (.ret (.pair (.var x) (.intLit tag))))
  let folklore := Fixture.mk "bcast_folklore/four:next"
    (chooseProcess (received "p" 0))
    (chooseProcess (.letAct "receive.p" (.var "p") (received "receive.p" 0)))
    (chooseProcess (.letAct "receive.p" (.var "p") (received "receive.p" 1)))
    [.pair (.int 0) (.int 0)] [.pair (.int 0) (.int 1)]
  [cell "init_order/m:init",
   constructorAlias "keyed_log/mem:init" (!early)
     .seqEmpty (.seqSingle (.intLit 1)) (.seq []) (.seq [.int 1]),
   keyedWrite "keyed_log/mem:next",
   cell "keyed_log/tail:init" (!early),
   keyedWrite "keyed_log/tail:next",
   cell "two_counters/m:init",
   byz, folklore]

/-- A one-field state lifts to its field. Both IR actions therefore lift to ret 0. -/
def zeroProgram : SpockIR.Program :=
  let body := SpockIR.Step.yield (.mk (.struct 0 [.mk (.int 0) 0]) 1)
  { tys := #[.int, .defn 0], types := #[⟨"State", .struct [⟨"n", 0⟩]⟩]
    consts := #[], fns := #[], state := 0
    actions := #[⟨"init", 0, [], body⟩, ⟨"next", 1, [⟨"self", 1⟩], body⟩]
    model := { name := "zero", init := 0, next := 1, hidden := [], log := none
               assumptions := [], invariants := [], inductive_ := [], stepProperties := []
               constraints := [], stepConstraints := [], properties := .arr #[], fairness := .arr #[]
               symmetry := [], view := none, deadlock := true, terminal := none
               fair := [], refinements := [] } }

/-- Only next has self. An unknown next source also detects a fallback to the spike. -/
def checkModelRouting : IO Bool := do
  let alias (z : Var) := Action.letAct "unused" (.var z) (.ret (.intLit 0))
  let meaning : Pipeline.Surface.Meaning :=
    { state := "State", invNames := [], stabs := [], ignored := []
      model := { init := alias "self", next := alias "self", invs := [], cfg := Pipeline.Surface.elabCfg } }
  let unknown := { meaning with model := { meaning.model with next := alias "missing" } }
  let results (parts : List Spike.Part) := parts.map fun p => (p.name, p.ok)
  let ordinary ← IO.ofExcept (Spike.compareModel zeroProgram meaning)
  let enabled ← IO.ofExcept (Spike.compareModel zeroProgram meaning true)
  let undefinedNext ← IO.ofExcept (Spike.compareModel zeroProgram unknown true)
  let expected (init next : Bool) := [("init", init), ("next", next), ("deadlock", true)]
  IO.println s!"model default={results ordinary} experimental={results enabled} missing={results undefinedNext}"
  let m := meaning.model
  let env := Pipeline.Model.env (.int 7)
  return results ordinary == expected true true && results enabled == expected false true &&
    results undefinedNext == expected false false &&
    decide (m.evA (fun _ => none) m.init = ([], true) ∧ m.evA env m.next = ([.int 0], false) ∧
      m.evA env unknown.model.next = ([], true))

def replay (experimental early : Bool) : IO UInt32 := do
  let c := Pipeline.Surface.elabCfg
  let compareRight (D : List Var) (a b : Action) :=
    if experimental then (Spike.partA "action" a b (experimentalAliases := some D)).ok
    else aeqA c D [] a b
  let empty : ValEnv := fun _ => none
  let eval := evalActionM c empty
  let fixtures := fixtureSet early
  let ids := fixtures.map (·.id)
  unless ids == ["init_order/m:init", "keyed_log/mem:init", "keyed_log/mem:next",
      "keyed_log/tail:init", "keyed_log/tail:next", "two_counters/m:init",
      "bcast_byz/no_bcast:init", "bcast_folklore/four:next"] do
    throw (IO.userError "expected all eight lowering-six parts")
  let mut passed ← if experimental then checkModelRouting else pure true
  for f in fixtures do
    let original := aeqA c [] [] f.left f.right
    let matched := compareRight [] f.left f.right
    let changed := compareRight [] f.left f.control
    let witness := decide (eval f.left = (f.candidates, false) ∧
      eval f.right = (f.candidates, false) ∧ eval f.control = (f.controlCandidates, false) ∧
      f.candidates ≠ f.controlCandidates)
    IO.println s!"{f.id} original={original} match={matched} changed={changed} witness={witness}"
    passed := passed && !original && (matched == experimental) && !changed && witness
  let zero := Action.ret (.intLit 0)
  let one := Action.ret (.intLit 1)
  let missing := Action.letAct "unused" (.var "missing") zero
  let undefinedMatch := compareRight [] zero missing
  let defaultMatch := (Spike.partA "action" zero missing).ok
  IO.println s!"default spike undefined={defaultMatch}"
  IO.println s!"undefined match={undefinedMatch} left={repr (eval zero)} right={repr (eval missing)}"
  passed := passed && defaultMatch && !undefinedMatch && decide (eval zero = ([.int 0], false) ∧
    eval missing = ([], true))
  let outer := empty.extend "z" (.int 0)
  let evalZ := evalActionM c outer
  let alias := Action.letAct "x" (.var "z")
  let shadow := alias (.letAct "z" (.intLit 1) (.ret (.var "x")))
  let safe := Action.letAct "fresh" (.intLit 1) (.ret (.var "z"))
  let captured := Action.letAct "z" (.intLit 1) (.ret (.var "z"))
  let checkZ := compareRight ["z"]
  IO.println s!"capture one={checkZ one shadow} captured={checkZ captured shadow} safe={checkZ safe shadow} result={repr (evalZ shadow)}"
  passed := passed && !checkZ one shadow && !checkZ captured shadow && (checkZ safe shadow == experimental) &&
    decide (evalZ shadow = ([.int 0], false) ∧ evalZ safe = evalZ shadow ∧
      evalZ captured = ([.int 1], false) ∧ evalZ one = evalZ captured)
  let expr := alias (.ret (.letIn "z" (.intLit 1) (.var "x")))
  let safeExpr := Action.ret (.letIn "fresh" (.intLit 1) (.var "z"))
  let rebound := alias (.letAct "x" (.intLit 1) (.ret (.var "x")))
  let chain := alias (.letAct "y" (.var "x") (.ret (.var "y")))
  let chainOK := checkZ (.ret (.var "z")) chain
  IO.println s!"expression={checkZ safeExpr expr} rebound={checkZ captured rebound} chain={chainOK}"
  passed := passed && (checkZ safeExpr expr == experimental) &&
    (checkZ captured rebound == experimental) && (chainOK == experimental) &&
    decide (evalZ expr = ([.int 0], false) ∧ evalZ rebound = ([.int 1], false) ∧
      evalZ chain = ([.int 0], false))
  let branches (x : Var) := Action.any [.ret (.var x), one, .ret (.var x), .ret (.var "missing")]
  let ordered := checkZ (branches "z") (alias (branches "x"))
  IO.println s!"any match={ordered} result={repr (evalZ (alias (branches "x")))}"
  passed := passed && (ordered == experimental) && decide (evalZ (alias (branches "x")) =
    ([.int 0, .int 1, .int 0], true))
  IO.println s!"fixtures={ids.length} passed={passed}"
  return if passed then 0 else 1

def main : List String → IO UInt32
  | ["--experimental-alias-elim"] => replay true false
  | ["--experimental-alias-elim", "--early"] => replay true true
  | ["--baseline"] => replay false false
  | ["--baseline", "--early"] => replay false true
  | _ => do
    IO.eprintln "pass --experimental-alias-elim for the experimental comparison or --baseline for aeqA"
    return 64
