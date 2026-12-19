import CohortLarge
import CohortReplay
import ModelMeaningControls

namespace F0029.Cohort.Controls
open Machine Machine.Controls Surface TypedTLA

-- Fresh positions for synthetic expressions prevent the production
-- recording pass from conflating unlike nodes in the differential.
def point (i : Nat) : Span := ⟨100000 + i,100001 + i⟩
def number (n : Int) : Surface.Expr := .mk (.int n) (point 1)
def divide : Surface.Expr :=
  .mk (.binary .div (number 1) (.mk (.int 0) (point 3))) ⟨100001,100004⟩

-- Insert two typed nullary functions. One returns false and one faults.
def assumptions (names : List String) : Graph :=
  let g := editItems consensus (·.flatMap fun
    | .fn f =>
      let add := fun (key : String) i e =>
        Item.fn {f with name := ⟨key,point i⟩, body := .mk [] e (point (i+1)),span := point (i+2)}
      [.fn f,add "never" 10 (.mk (.bool false) (point 9)),
        add "broken" 20 (.mk (.binary .eq divide (.mk (.int 0) (point 5))) ⟨100001,100006⟩)]
    | x => [x])
  transform g fun
    | .set id e sp =>
      let refs := names.zipIdx.map fun (x,i) =>
        let s := point (100 + i)
        Raw.path ⟨x,s⟩ s s
      .set id (if id.text == "assumptions" then .mk (.seq refs) (point 90) else e) sp
    | x => x

def observes (names : List String) (expected : Load) :=
  (produce (assumptions names) "inductive").any fun c =>
    c.load == expected && c.source.load == expected && c.model.assumes.length == names.length &&
    (c.source.frame.header.assumptions.refs.map (·.id.text)) == names &&
    !c.clean [] && !Pipeline.verifyK c.model 6

#guard observes ["value_nonempty","value_nonempty","never","broken"] (.rejected 2)
#guard observes ["value_nonempty","broken","never"] (.fault 1)
#guard (produce (assumptions ["value_nonempty","missing"]) "inductive").isNone

-- The same disabled model must diagnose the unused initializer first.
def preflight (rhs : Surface.Expr) :=
  let ty := Surface.TypeExpr.mk (.path ⟨[⟨"Int",point 70⟩],point 70⟩ []) (point 70)
  editItems (assumptions ["never","broken"]) fun items =>
    .const ⟨⟨"UNUSED",point 71⟩,ty,some rhs,point 72⟩ :: items

#guard (produce (preflight divide) "inductive").any fun c =>
  c.load == .constantFault "UNUSED" && c.source.load == .constantFault "UNUSED"
#guard (produce (preflight (number 7)) "inductive").any fun c =>
  c.load == .rejected 0 && c.source.load == .rejected 0

def single := transform consensus fun
  | x@(.set k (.mk (.seq [e]) _) sp) => if k.text == "assumptions" then .set k e sp else x
  | e => e

#guard (produce single "inductive").any fun c =>
  c.model.assumes.length == 1 && c.load == .ready && Pipeline.verifyK c.model 6

-- The new binding occurs in neither action nor the requested predicate.
def unused (value : Surface.Expr) := editItems hanoi (·.flatMap fun
  | .const c => if c.name.text == "D" then
      [.const c,.const {c with name := ⟨"UNUSED",point 40⟩, value := some value, span := point 41}]
    else [.const c]
  | i => [i])

#guard (produce (unused (number 2)) "three_disks").any fun c =>
  c.load == .ready && c.clean threeDisksTrace
#guard (produce (unused divide) "three_disks").any fun c =>
  c.load == .constantFault "UNUSED" && c.source.initial.2 &&
    (c.model.evA (fun _ => none) c.model.init).2 && !c.clean threeDisksTrace
#guard (produce (unused (.mk (.bool true) default)) "three_disks").isNone
#guard (produce (unused (Raw.path ⟨"UNUSED",default⟩ default default)) "three_disks").isNone
#guard (produce (transform hanoi fun
  | .const x e s => .const {x with text := "D"} e s
  | e => e) "three_disks").isNone

def unusedAlias (upper : Surface.Expr) := editItems hanoi (·.flatMap fun
  | .type c => if c.name.text == "Tower" then
      [.type c,.type {c with
        name := ⟨"Unused",point 50⟩,
        def_ := .alias (.mk (.range (number 1) upper true) (point 51))}]
    else [.type c]
  | i => [i])

#guard (produce (unusedAlias (number 7)) "three_disks").isSome
#guard (produce (unusedAlias (.mk (.bool true) (point 52))) "three_disks").isNone

-- Drop one constructor in the actual action match.
def partialStep := change bakery "step" fun f =>
  let .mk stmts e sp := f.body
  match e with
  | .mk (.match_ v (_ :: arms)) t => {f with body := .mk stmts (.mk (.match_ v arms) t) sp}
  | _ => f

#guard (produce partialStep "two_procs").isNone

def within (c : Checked hanoi n) (tower disk : Int) (expected : Bool) :=
  let v := Val.map [(.int tower,.set [.int disk])]
  let r := c.model.invs.head?.map (c.model.ev (Pipeline.Model.env v))
  decide (r = some (.ok (.bool expected)))

#guard within threeDisks 3 3 true && within threeDisks 4 3 false &&
  within threeDisks 3 4 false && within fiveDisks 3 4 true &&
  within fiveDisks 3 6 false && within fiveDisks 0 1 false && within fiveDisks 1 0 false

-- A false generated check is not a failure at a requested index.
def badSender (m : Pipeline.Model) (side : Val → Val) : Bool := Id.run do
  let some (.pair pc (.pair rcvd (.pair _ fd))) := (m.evA (fun _ => none) m.init).1.head?
    | return false
  let state := fun n => Val.pair pc (.pair rcvd (.pair (.set [side (.int n)]) fd))
  let results := fun n => m.invs.map (m.ev (Pipeline.Model.env (state n)))
  return decide (results 2 = [.ok (.bool true)]) && decide (results 3 = [.ok (.bool false)])

#guard badSender nbacc.model .inl && badSender nbacc.model .inr
#guard !Pipeline.replayInv fiveDisks.model threeDisksTrace 1
#guard !Pipeline.replayInv threeDisks.model threeDisksTrace 0
#guard !Pipeline.replayInv river.model riverTrace.dropLast 0
#guard !Pipeline.replayInv river.model riverTrace.reverse 0

#print axioms Frame.Selected.exact
#print axioms produce_iff
#print axioms Checked.load_eq
#print axioms Checked.assumptionAt
#print axioms Checked.safe_iff
#print axioms Checked.violation
end F0029.Cohort.Controls
