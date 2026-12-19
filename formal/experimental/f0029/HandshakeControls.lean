import Handshake
import LostUpdateDifferential

namespace F0029.Handshake
open Machine Machine.Controls LostUpdate.Differential Pipeline

def compare (g : _root_.Surface.Graph) : Bool :=
  plain g "three_data" && match produce g "three_data", reference g "three_data" with
    | some c, some (t,m) => decide (c.source.plan.state.core = t) && agree c.model m
    | _,_ => false

#guard compare flat && compare nested

def fieldType (g : _root_.Surface.Graph) (key : String)
    (edit : _root_.Surface.TypeExpr → _root_.Surface.TypeExpr) :=
  editItems g (·.map fun
    | .struct s => .struct {s with fields := s.fields.map fun f =>
        if f.name.text == key then {f with ty := edit f.ty} else f}
    | x => x)

-- Leave the initial choice and transitions unchanged. Narrow one field's
-- declared range. Dropping the generated check should mask the violation.
def narrow (g : _root_.Surface.Graph) (key : String) := fieldType g key fun
  | .mk (.range a _ true) sp => .mk (.range a a true) sp
  | ty => ty

def catches (g : _root_.Surface.Graph) :=
  (produce g "three_data").any fun c =>
    let m := c.model
    let tr := findBad m 32
    m.invs.length == 1 && !verifyK m 32 && c.clean tr && replayInv m tr 0 &&
    verifyK {m with invs := []} 32

#guard [flat,nested].all fun g => ["rdy","ack"].all fun k => catches (narrow g k)
#guard [flat,nested].all fun g => ["rdy","ack"].all fun k => compare (narrow g k)

-- Check the two projections independently on states where they differ.
def distinguishes (g : _root_.Surface.Graph) (rdy ack : Bool) :=
  (Machine.Controls.result g "three_data").any fun m =>
    let test x y b :=
      let s := TypedTLA.Val.pair (.atom 0) (.pair (.int x) (.int y))
      decide (observations m s = [.ok (.bool b)])
    test 0 0 true && test 1 0 rdy && test 0 1 ack && test 2 0 false && test 0 2 false

#guard [flat,nested].all fun g =>
  distinguishes g true true && distinguishes (narrow g "rdy") false true &&
    distinguishes (narrow g "ack") true false

-- A user request at raw position 0 has core position 1 here. Duplicate
-- requests keep separate positions even when they name the same method.
def duplicates (g : _root_.Surface.Graph) :=
  let g := methods g fun fs => fs ++ fs.filterMap fun f =>
    if f.name.text != "rcv" then none else
    let s := f.span
    some {f with
      kind := .fn
      name := ⟨"fails",s⟩
      ret := .mk (.path ⟨[⟨"Bool",s⟩],s⟩ []) s
      body := .mk [] (.mk (.bool false) s) s}
  editItems g (·.map fun
    | .model m =>
      let s := m.span
      let e := _root_.Surface.Expr.mk (.path ⟨[⟨"State",s⟩,⟨"fails",s⟩],s⟩) s
      .model {m with entries := m.entries ++ [.set ⟨"invariants",s⟩ (.mk (.seq [e,e]) s) s]}
    | x => x)

#guard [flat,nested].all fun g => (produce (duplicates g) "three_data").any fun c =>
  let m := c.model
  let tr := findBad m 32
  m.invs.length == 3 && c.source.index 0 == 1 && c.source.index 1 == 2 &&
    !replayInv m tr 0 && replayInv m tr 1 && replayInv m tr 2 && c.clean tr

#guard [flat,nested].all fun g => compare (duplicates g)

#guard (Machine.Controls.result (fieldType nested "chan" fun
  | .mk _ s => .mk (.path ⟨[⟨"Bool",s⟩],s⟩ []) s) "three_data").isNone
#guard (Machine.Controls.result (change nested "send" fun f => {f with params := []}) "three_data").isNone
#guard (Machine.Controls.result (methods flat (·.filter fun f => f.name.text != "rcv")) "three_data").isNone

def blocked (g : _root_.Surface.Graph) := change g "send" fun f =>
  match f.body with
  | .mk [.require (.mk _ s) r] e b => {f with body := .mk [.require (.mk (.bool false) s) r] e b}
  | _ => f

#guard [flat,nested].all fun g =>
  compare (blocked g) && (Machine.Controls.result (blocked g) "three_data").any fun m =>
    let tr := findBad m 32
    !verifyK m 32 && replayDead m tr && !replayInv m tr 0 && !replayErr m tr

-- Four ranges per field, keeping the action binders fixed. Production
-- and the new frontend must also agree on the unsafe selections.
def bounds (g : _root_.Surface.Graph) (key : String) (seed : Nat) := fieldType g key fun
  | .mk (.range (.mk _ a) (.mk _ b) true) sp =>
    let lo := Int.ofNat (seed % 2)
    let hi := lo + Int.ofNat (seed / 2)
    .mk (.range (.mk (.int lo) a) (.mk (.int hi) b) true) sp
  | ty => ty

#guard [flat,nested].all fun g => (List.range 16).all fun seed =>
  let a := seed % 4
  let b := seed / 4
  let input := bounds (bounds g "rdy" a) "ack" b
  compare input && (Machine.Controls.result input "three_data").any fun m =>
    verifyK m 32 == (a == 2 && b == 2)

end F0029.Handshake
