import LostUpdateDifferential
import DrawSamples

/- Observations of production, never a premise or an import of a verdict. -/
namespace F0029.LostUpdate.Differential
open Machine TypedTLA Pipeline

def closed (m : Model) := m.assumes.map (m.ev (fun _ => none))

def samePolicy (a b : Model) : Bool :=
  a.plain && b.plain && a.deadlock == b.deadlock && a.invs.length == b.invs.length &&
  decide (closed a = closed b) && (closed a).all isTrue

def stepAt (a b : Model) (v : Val) : Bool :=
  decide (a.evA (Model.env v) a.next = b.evA (Model.env v) b.next) &&
  decide (observations a v = observations b v)

/-- Compare unfiltered transitions and all state predicates even for
successors which the filter will exclude. -/
def statePolicy (a b : Model) : Bool :=
  samePolicy {a with constraints := []} {b with constraints := []} &&
    decide (a.cfg = b.cfg) && !a.constraints.isEmpty &&
    a.constraints.length == b.constraints.length

def stateTests (a b : Model) (v : Val) : Bool :=
  decide (a.constraints.map (a.ev (Model.env v)) = b.constraints.map (b.ev (Model.env v))) &&
    decide (a.stateIn v = b.stateIn v) && decide (observations a v = observations b v)

def compareConstrained (a b : Model) : Bool :=
  let i := a.evA (fun _ => none) a.init
  statePolicy a b && decide (i = b.evA (fun _ => none) b.init) && !i.2 && !i.1.isEmpty &&
    i.1.all (fun v => stateTests a b v && stepAt a b v &&
      (a.evA (Model.env v) a.next).1.all (stateTests a b))

-- CohortWitness proves these particular starts on the raw fixtures.
-- Dropping the domain size for a separate run is only a differential.
def probes (path : String) : List Val :=
  if path == "specs/game_of_life.spock" then Draws.grids.map Prod.snd
  else if path == "specs/bakery.spock" then Draws.tickets.map Prod.snd
  else []

def reduced (g : _root_.Surface.Graph) := Machine.Controls.transform g fun
  | .const x (.mk (.int _) s) sp =>
    .const x (.mk (.int (if x.text == "MAX_NAT" then 0 else 1)) s) sp
  | e => e

def reducedAgree (g : _root_.Surface.Graph) (n : String) : Bool := Id.run do
  let small := reduced g
  let some c := produce small n | return false
  let some (t,b) := reference small n | return false
  return plain small n && decide (t = c.source.plan.state.core) && samePolicy c.model b &&
    !(c.model.evA (fun _ => none) c.model.init).1.isEmpty && agree c.model b 4

def compareSelection (g : _root_.Surface.Graph) (n : String) (a b : Model) : Bool := Id.run do
  unless samePolicy a b do return false
  if g.entry == "specs/least_circular_substring.spock" then
    let i := a.evA (fun _ => none) a.init
    let j := b.evA (fun _ => none) b.init
    return !i.2 && !j.2 && !i.1.isEmpty && i.1.length == j.1.length &&
      (i.1.zip j.1).all (fun (v,w) => decide (v = w) && stepAt a b v)
  let vs := probes g.entry
  if !vs.isEmpty then
    return vs.all (fun v =>
      let r := a.evA (Model.env v) a.next
      !r.2 && !r.1.isEmpty && (observations a v).all isTrue &&
        stepAt a b v && r.1.all (stepAt a b)) && reducedAgree g n
  if ["specs/bosco.spock","specs/nbacc_ray97.spock","specs/simple_regular.spock",
      "specs/queens.spock","specs/btree.spock","specs/die_hardest.spock","specs/paxos_commit.spock",
      "specs/pcon_proof.spock","specs/slush.spock","specs/voucher_transaction.spock",
      "specs/stale_shrink.spock"].contains g.entry then
    let r := a.evA (fun _ => none) a.init
    let depth := if g.entry == "specs/stale_shrink.spock" then 5 else 1
    let xs := (SearchK.search a depth).toList
    return !r.2 && !r.1.isEmpty && decide (r = b.evA (fun _ => none) b.init) &&
      decide (xs = (SearchK.search b depth).toList) && xs.all (stepAt a b)
  let fuel := if ["specs/kvstore.spock","specs/key_value_store.spock"].contains g.entry then 4 else 32
  return agree a b fuel

end F0029.LostUpdate.Differential
