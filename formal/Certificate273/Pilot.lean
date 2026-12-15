import Check
import Pin

namespace Certificate273
open SpockIR

def ctx : Ctx := ⟨program, #[]⟩

theorem loaded : Ctx.load program = .ok ctx := by rfl

theorem requested : program.model.name = "one_proc" ∧ program.model.invariants = [0] ∧
    (program.fns[0]?.map (·.name)) = some "State::no_lost_update" :=
  ⟨rfl, rfl, rfl⟩

/-- Untrusted explicit exploration for this unconstrained IR. Fuel is a cap,
independent of the report. A cut frontier or evaluation error yields no list. -/
def explore (c : Ctx) : Nat → List Val → List Val → Option (List Val)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | n + 1, x :: queue, seen => do
    if SpockCert.memB x seen then explore c n queue seen
    else
      let ys ← (c.successors x).toOption
      explore c n (queue ++ ys) (x :: seen)

def generate (c : Ctx) : Option (List Val) := do
  let xs ← c.initStates.toOption
  explore c 100 xs []

/-- As in F0018, the search itself proves nothing. -/
def direct (c : Ctx) : Bool :=
  match generate c with
  | none => false
  | some states => check c states

end Certificate273
