import Pipeline.Surface.Tr.Whole.Paired.Replay
import Pipeline.Surface.Tr.Whole.Paired.PetersonSource

/-! Six arms for Peterson and four for Lock. The acquired bit comes
from the existential test, independently of the PC mapping. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Paired
open _root_.Surface TypedTLA

namespace Peterson
abbrev Pc := Ty.sum .bool (.sum .bool (.sum .bool (.sum .bool (.sum .bool .bool))))
abbrev S := Ty.pair (.map .int Pc) (.pair (.map .int .bool) .int)
abbrev T := Ty.pair (.map .int (.sum .bool (.sum .bool (.sum .bool .bool)))) .int
variable {st : Check.St}
def c : X := .fst (.snd self)
def turn : X := .snd (.snd self)

def initial : A := .ret (.pair (.mapOf "init.p" domain (tag 5 0))
  (.pair (.mapOf "init.p" domain (.boolLit false)) (.intLit 1)))
def generated : X := .and (checkKeys pcs) (.and (checkKeys c) (.mem turn domain))

def abstractInit : A := .ret (.pair (.mapOf "init.p" domain (tag 3 0)) (.intLit 1))
def lockTypes : X := .and (checkKeys pcs) (.mem (.snd self) (.rangeSet (.intLit 0) (.intLit 1)))

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem first (h : Lookup rows st) :
    (stepActOf st S (src_init,0,"State::init") (fun _ => none) false).map (·.a) = .ok initial := by
  replay_recording h

theorem importedInit (h : Lookup rows st) :
    (stepActOf st T (Records.Lock.initial,1,"lock::State::init")
      (fun _ => none) false).map (·.a) = .ok abstractInit := by
  replay_recording h

theorem layout (h : Lookup rows st) : Front.lay st Front.layDepth (.def_ 1) = some S := by
  replay_recording h

theorem importedLayout (h : Lookup rows st) : Front.lay st Front.layDepth (.def_ 3) = some T := by
  replay_recording h
theorem declaredTypes (h : Lookup rows st) :
    (typeOkOf st (.def_ 1) S 0).map (·.map (·.e)) = .ok (some generated) := by
  replay_recording h

theorem specTypes (h : Lookup rows st) :
    (typeOkOf st (.def_ 3) T 1).map (·.map (·.e)) = .ok (some lockTypes) := by
  replay_recording h

def casesOf (e : X) : List X → X
  | [] => .boolLit false
  | [x] => .letIn (Pipeline.Surface.Tr.generated "ignore") e x
  | x :: y :: rest =>
    let m := Pipeline.Surface.Tr.generated "m"
    .matchSum e (Pipeline.Surface.Tr.generated "ignore") x m (casesOf (.var m) (y :: rest))

private abbrev scrutinee := Pipeline.Surface.Tr.generated "s"

def select (count i : Nat) (action : A) : A :=
  .req (casesOf (.var scrutinee)
    ((List.range count).map fun j => .boolLit (j == i))) action

def step (key : String) (actions : List A) : A :=
  .oneOf "next.p" domain (.letAct (key ++ ".p") (.var "next.p")
    (.letAct scrutinee (.mapIdx pcs (.var (key ++ ".p"))) (.any actions)))

def other (p : X) : X :=
  .letIn "other.p" p (.ite (.eq (.var "other.p") (.intLit 1)) (.intLit 2) (.intLit 1))

def next : A :=
  let key := "State::step"
  let p := TypedTLA.Expr.var (key ++ ".p")
  let ret := fun i flags owner =>
    TypedTLA.Action.ret (.pair (.mapUpdate pcs p (tag 5 i)) (.pair flags owner))
  let arm := select 6
  step key [arm 0 (ret 1 c turn),
    arm 1 (ret 2 (.mapUpdate c p (.boolLit true)) turn),
    arm 2 (ret 3 c (other p)),
    arm 3 (.req (.or (.not (.mapIdx c (other p))) (.eq turn p)) (ret 4 c turn)),
    arm 4 (ret 5 c turn),
    arm 5 (ret 0 (.mapUpdate c p (.boolLit false)) turn)]

def abstractNext : A :=
  let key := "lock::State::step"
  let p := TypedTLA.Expr.var (key ++ ".p")
  let ret := fun i lock => TypedTLA.Action.ret (.pair (.mapUpdate pcs p (tag 3 i)) lock)
  let arm := select 4
  step key [arm 0 (ret 1 (.snd self)),
    arm 1 (.req (.eq (.snd self) (.intLit 1)) (ret 2 (.intLit 0))),
    arm 2 (ret 3 (.snd self)), arm 3 (ret 0 (.intLit 1))]

theorem importedNext (h : Lookup rows st) :
    (stepActOf st T (Records.Lock.later,1,"lock::State::next")
      (Model.selfTy T) true).map (·.a) = .ok abstractNext := by
  replay_recording h

theorem later (h : Lookup rows st) :
    (stepActOf st S (src_next,0,"State::next") (Model.selfTy S) true).map (·.a) = .ok next := by
  replay_recording h

def atLabels (p : X) (labels : List Nat) : X :=
  .mem (.mapIdx pcs p) ((labels.map (tag 5)).foldr TypedTLA.Expr.setInsert .setEmpty)

def lockCs (p : X) : X :=
  .letIn "State::lock_cs.p" p (atLabels (.var "State::lock_cs.p") [4,5])

def invariant : X :=
  let p := TypedTLA.Expr.var "inv.p"
  let i := TypedTLA.Expr.var "inv.i"
  let j := TypedTLA.Expr.var "inv.j"
  .and (.and
    (.forallIn "inv.p" domain (.eq (.mapIdx c p) (atLabels p [2,3,4,5])))
    (.forallIn "inv.p" domain (.imp (lockCs p) (.or (.eq turn p) (atLabels (other p) [0,1,2])))))
    (.forallIn "inv.i" domain (.forallIn "inv.j" domain
      (.imp (.not (.eq i j)) (.not (.and (lockCs i) (lockCs j))))))

def lockMap : X :=
  let pc := "as_lock_pc.pc"
  let p := TypedTLA.Expr.var "as_lock.p"
  .letIn "as_lock.taken" (.existsIn "as_lock.p" domain (lockCs p))
    (.pair (.mapOf "as_lock.p" domain (.letIn pc (.mapIdx pcs p)
        (casesOf (.var pc) ([0,1,1,1,2,3].map (tag 3)))))
      (.ite (.var "as_lock.taken") (.intLit 0) (.intLit 1)))

theorem image (h : Lookup rows st) :
    (mapping st S T "State::as_lock" src_as_lock).map (·.e) = .ok lockMap := by
  replay_recording h

theorem safe (h : Lookup rows st) :
    (statePredFn st S (fun _ => none) (src_inv,0,"State::inv")).map (·.e) = .ok invariant := by
  replay_recording h
end Peterson

end Pipeline.Surface.Tr.Fragment.Whole.Paired
