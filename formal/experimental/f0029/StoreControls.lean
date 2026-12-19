import Stores
import LostUpdateDifferential

namespace F0029.Stores
open Machine Machine.Controls LostUpdate.Differential Pipeline

-- The bad entry follows all three domains. Report the original entry
-- span and the absolute index, even after peeling the atom bindings.
#guard match snapshot.files with
  | [f] => match Frame.named f.ast.items "small" with
    | [m] => match m.entries with
      | a :: b :: c :: i :: n@(.set _ _ sp) :: rest =>
        match Frame.read (a :: b :: c :: n :: i :: rest) with
        | .error e => e == .order 3 sp "init" "next"
        | .ok _ => false
      | _ => false
    | _ => false
  | _ => false

-- A deadlock-only request is substantive. Disable get responses without
-- changing the binder that checks their argument shape.
def blocked := change kv "get_resp" fun f =>
  match f.body with
  | .mk (.require _ s :: tail) e b =>
    {f with body := .mk (.require (.mk (.bool false) s) s :: tail) e b}
  | _ => f

#guard (produce blocked "three_keys").any fun c =>
  let tr := findBad c.model 4
  replayDead c.model tr && c.clean tr && !replayErr c.model tr

def dirty := LostUpdate.Controls.changeRecord snapshot "rollback_tx" "written" fun
  | .mk (.method receiver _ _) _ => receiver
  | e => e

-- With coincident positions the plain checker succeeds, but recording
-- self and its field at one span would require two different types.
def collision := LostUpdate.Controls.changeRecord snapshot "rollback_tx" "written" fun
  | .mk _ s => .mk (.field (.mk .selfValue s) ⟨"written",s⟩) s

#guard plain collision "small" && (produce collision "small").isSome &&
  (_root_.Surface.Check.checkModel collision "small" true).toOption.isNone

#guard (produce dirty "small").any fun c =>
  let tr := findBad c.model 4
  replayInv c.model tr 0 && c.clean tr && !replayErr c.model tr

-- Change only the domain of the second parameter. All three domains
-- erase to core atoms. A transaction ID cannot serve as a store key.
def badKey := change snapshot "add" fun f =>
  match f.params with
  | .mk _ t _ :: .mk k _ s :: rest =>
    {f with params := f.params.take 1 ++ .mk k t s :: rest}
  | _ => f

#guard (produce badKey "small").isNone && !plain badKey "small" && (reference badKey "small").isNone

def compareAt (g : _root_.Surface.Graph) (n : String) (fuel : Nat) : Bool :=
  plain g n && match produce g n, reference g n with
  | some c, some (t,m) => decide (c.source.plan.state.core = t) && agree c.model m fuel
  | _,_ => false

#guard compareAt blocked "three_keys" 4
#guard compareAt dirty "small" 4
#guard [(kv,"three_keys"),(snapshot,"small")].all fun (g,n) =>
  let tiny := relabel g (·.take 1)
  compareAt tiny n 32 && (Machine.Controls.result tiny n).any fun m => verifyK m 32

end F0029.Stores
