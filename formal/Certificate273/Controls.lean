import Supplied

/-! Synthetic mutations exercise the semantic checker only. None are
alternative inputs admitted by the binding layer. -/
namespace Certificate273.Controls
open SpockIR

def configured (m : Model) : Ctx := { ctx with prog.model := m }
def changed (i : ActionId) (extra : Step) : Ctx :=
  { ctx with prog.actions := program.actions.modify i fun a =>
    { a with body := .any [a.body, extra] } }

/-- A successful branch followed by an invalid action call. -/
def err : Step := .bind 0 99 [] .stop
example : check (changed program.model.init err) supplied = false := by decide +kernel
example : check (changed program.model.next err) supplied = false := by decide +kernel

example : check (configured { program.model with deadlock := true }) supplied = false := by
  decide +kernel
example : check (configured { program.model with constraints := [99] }) supplied = false := by
  decide +kernel
example : check (configured { program.model with stepConstraints := [99] }) supplied = false := by
  decide +kernel

/-- Only Done satisfies "terminated". No admitted start. -/
example : check (configured { program.model with constraints := [1] }) [] = false := by
  decide +kernel

def state (x : Int) (pc : Nat) : Val :=
  .struct 2 [.int x, .map [(.atom 0 0, .ctor 1 pc [])], .map [(.atom 0 0, .int 0)]]

/-- Filter out Done by negating terminated. Write still has a raw
successor. It is not a deadlock and the excluded value need not be listed. -/
def beforeDone : Ctx :=
  { ctx with
    prog.model.constraints := [1]
    prog.model.deadlock := true
    prog.fns := program.fns.modify 1 fun f => { f with body := .mk (.unary .not f.body) 0 } }

example : check beforeDone [state 0 0, state 0 1] = true := by decide +kernel

/-- Extra raw candidate Done with x = 0. The invariant itself as a
constraint excludes exactly the bad state. The admitted graph is intact. -/
def bad : Step :=
  let key : Expr := .mk (.atom 0 0) 2
  let zero : Expr := .mk (.int 0) 1
  let pc : Expr := .mk (.map [(key, .mk (.ctor 1 2 []) 3)]) 4
  let reg : Expr := .mk (.map [(key, zero)]) 5
  .yield (.mk (.struct 2 [zero, pc, reg]) 6)

def excluding (i : ActionId) : Ctx :=
  { (changed i bad) with prog.model.constraints := [0] }

example : (excluding program.model.init).initStates.toOption.map (List.map fields) =
    some [some (0, 0, 0), some (0, 2, 0)] := by decide +kernel
example : ((excluding program.model.next).successors (state 0 0)).toOption.map (List.map fields) =
    some [some (0, 1, 0), some (0, 2, 0)] := by decide +kernel
example : ((excluding program.model.init).stateIn (state 0 2)).toOption = some false := by
  decide +kernel

example : check (configured { program.model with constraints := [0] }) supplied = true := by
  decide +kernel
example : check (excluding program.model.init) supplied = false := by decide +kernel
example : check (excluding program.model.next) supplied = false := by decide +kernel

example : check ctx (state 0 2 :: supplied) = false := by decide +kernel
example : check ctx (.struct 2 [.int 1, .map [(.atom 9 0, .ctor 1 2 [])],
    .map [(.atom 0 0, .int 0)]] :: supplied) = false := by decide +kernel

/-- Distinguish the Cert graph check from the raw evaluator obligations. -/
example : closure (changed program.model.next err) supplied = true := by decide +kernel
example : closure (excluding program.model.next) supplied = true := by decide +kernel
example : closure beforeDone [state 0 0, state 0 1] = true := by decide +kernel

/-- Cert must reject a missing start or target, even with the right number
of nodes. The wrong key differs only by its atom type. -/
example : closure ctx [state 0 1, state 1 2] = false := by decide +kernel
example : closure ctx [state 0 0, state 1 2, state 1 2] = false := by decide +kernel
example : closure ctx [state 0 0, state 0 1, .struct 2 [.int 1,
    .map [(.atom 9 0, .ctor 1 2 [])], .map [(.atom 0 0, .int 0)]]] = false := by decide +kernel

end Certificate273.Controls
