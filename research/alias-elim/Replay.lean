import Pipeline.Lowering.Compare

open TypedTLA Pipeline.Lowering

-- Typed reductions from codex/lowering-six at 5de0e6a9, through fixtureSet.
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

def fixtureSet : List Fixture :=
  let cell (id : String) (keyed : Bool := false) :=
    constructorAlias id keyed (.intLit 0) (.intLit 1) (.int 0) (.int 1)
  let requireState (x : Var) (tag : Int) :=
    Action.req (.forallIn "p" (singleton (.intLit tag)) (.eq (.var x) (.var "p")))
      (.ret (.var x))
  let byz := Fixture.mk "bcast_byz/no_bcast:init"
    (.letAct "computed" (.intLit 0) (requireState "computed" 0))
    (.letAct "computed" (.intLit 0) (.letAct "s" (.var "computed") (requireState "s" 0)))
    (.letAct "computed" (.intLit 0) (.letAct "s" (.var "computed") (requireState "s" 1)))
    [.int 0] []
  let chooseProcess := Action.oneOf "p" (singleton (.intLit 0))
  let received (x : Var) (tag : Int) :=
    Action.oneOf "msgs" (singleton (singleton (.intLit 0)))
      (.req (.letIn "s" (.var "msgs") (.forallIn "member" (singleton (.var x))
        (.mem (.var "member") (.var "s")))) (.ret (.pair (.var x) (.intLit tag))))
  let folklore := Fixture.mk "bcast_folklore/four:next"
    (chooseProcess (received "p" 0))
    (chooseProcess (.letAct "receive.p" (.var "p") (received "receive.p" 0)))
    (chooseProcess (.letAct "receive.p" (.var "p") (received "receive.p" 1)))
    [.pair (.int 0) (.int 0)] [.pair (.int 0) (.int 1)]
  [cell "init_order/m:init",
   constructorAlias "keyed_log/mem:init" true
     .seqEmpty (.seqSingle (.intLit 1)) (.seq []) (.seq [.int 1]),
   keyedWrite "keyed_log/mem:next",
   cell "keyed_log/tail:init" true,
   keyedWrite "keyed_log/tail:next",
   cell "two_counters/m:init",
   byz, folklore]

def compareRight (D : List Var) (a b : Action) : Bool :=
  (Spike.partA "action" a b (experimentalAliases := some D)).ok

def main (args : List String) : IO UInt32 := do
  unless args == ["--experimental-alias-elim"] do
    throw (IO.userError "pass --experimental-alias-elim for the experimental action comparison")
  let c := Pipeline.Surface.elabCfg
  let empty : ValEnv := fun _ => none
  let eval := evalActionM c empty
  let ids := fixtureSet.map (·.id)
  unless ids == ["init_order/m:init", "keyed_log/mem:init", "keyed_log/mem:next",
      "keyed_log/tail:init", "keyed_log/tail:next", "two_counters/m:init",
      "bcast_byz/no_bcast:init", "bcast_folklore/four:next"] do
    throw (IO.userError "expected all eight lowering-six parts")
  let mut passed := true
  for f in fixtureSet do
    let original := aeqA c [] [] f.left f.right
    let matched := compareRight [] f.left f.right
    let changed := compareRight [] f.left f.control
    let witness := decide (eval f.left = (f.candidates, false) ∧
      eval f.right = (f.candidates, false) ∧ eval f.control = (f.controlCandidates, false) ∧
      f.candidates ≠ f.controlCandidates)
    IO.println s!"{f.id} original={original} match={matched} changed={changed} witness={witness}"
    passed := passed && !original && matched && !changed && witness
  let zero := Action.ret (.intLit 0)
  let one := Action.ret (.intLit 1)
  let missing := Action.letAct "unused" (.var "missing") zero
  let undefinedMatch := compareRight [] zero missing
  IO.println s!"default spike undefined={(Spike.partA "action" zero missing).ok}"
  IO.println s!"undefined match={undefinedMatch} left={repr (eval zero)} right={repr (eval missing)}"
  passed := passed && !undefinedMatch && decide (eval zero = ([.int 0], false) ∧
    eval missing = ([], true))
  let outer := empty.extend "z" (.int 0)
  let evalZ := evalActionM c outer
  let alias := Action.letAct "x" (.var "z")
  let shadow := alias (.letAct "z" (.intLit 1) (.ret (.var "x")))
  let safe := Action.letAct "fresh" (.intLit 1) (.ret (.var "z"))
  let captured := Action.letAct "z" (.intLit 1) (.ret (.var "z"))
  let checkZ := compareRight ["z"]
  IO.println s!"capture one={checkZ one shadow} captured={checkZ captured shadow} safe={checkZ safe shadow} result={repr (evalZ shadow)}"
  passed := passed && !checkZ one shadow && !checkZ captured shadow && checkZ safe shadow &&
    decide (evalZ shadow = ([.int 0], false) ∧ evalZ safe = evalZ shadow ∧
      evalZ captured = ([.int 1], false) ∧ evalZ one = evalZ captured)
  let expr := alias (.ret (.letIn "z" (.intLit 1) (.var "x")))
  let safeExpr := Action.ret (.letIn "fresh" (.intLit 1) (.var "z"))
  let rebound := alias (.letAct "x" (.intLit 1) (.ret (.var "x")))
  let chain := alias (.letAct "y" (.var "x") (.ret (.var "y")))
  let chainOK := checkZ (.ret (.var "z")) chain
  IO.println s!"expression={checkZ safeExpr expr} rebound={checkZ captured rebound} chain={chainOK}"
  passed := passed && checkZ safeExpr expr && checkZ captured rebound && chainOK &&
    decide (evalZ expr = ([.int 0], false) ∧ evalZ rebound = ([.int 1], false) ∧
      evalZ chain = ([.int 0], false))
  let branches (x : Var) := Action.any [.ret (.var x), one, .ret (.var x), .ret (.var "missing")]
  let ordered := checkZ (branches "z") (alias (branches "x"))
  IO.println s!"any match={ordered} result={repr (evalZ (alias (branches "x")))}"
  passed := passed && ordered && decide (evalZ (alias (branches "x")) =
    ([.int 0, .int 1, .int 0], true))
  IO.println s!"fixtures={ids.length} passed={passed}"
  return if passed then 0 else 1
