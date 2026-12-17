import Pipeline.Surface.Tr.Whole.Paired.Replay
import Pipeline.Surface.Tr.Whole.Paired.RacySource

/-! Exact Typed TLA trees. Both halves read the same recording. The
domain bounds of the imported map are recorded in the entry unit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Paired
open _root_.Surface TypedTLA

namespace Racy
abbrev S := Ty.pair (.map .int (.sum .bool (.sum .bool .bool))) (.pair .int (.map .int .int))
abbrev T := Ty.pair (.map .int (.sum .bool .bool)) .int
variable {st : Check.St}

def initial : A :=
  .ret (.pair (.mapOf "init.t" domain (tag 2 0))
    (.pair (.intLit 0) (.mapOf "init.t" domain (.intLit 0))))

def next : A :=
  let read := "State::get_counter.t"
  let write := "State::inc_counter.t"
  let counter := TypedTLA.Expr.fst (.snd self)
  let tmp := TypedTLA.Expr.snd (.snd self)
  .oneOf "next.t" domain (.any [
    .letAct read (.var "next.t") (.req (.eq (.mapIdx pcs (.var read)) (tag 2 0))
      (.ret (.pair (.mapUpdate pcs (.var read) (tag 2 1))
        (.pair counter (.mapUpdate tmp (.var read) counter))))),
    .letAct write (.var "next.t") (.req (.eq (.mapIdx pcs (.var write)) (tag 2 1))
      (.ret (.pair (.mapUpdate pcs (.var write) (tag 2 2))
        (.pair (.add (.mapIdx tmp (.var write)) (.intLit 1)) tmp))))])

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem later (h : Lookup rows st) :
    (stepActOf st S (src_next,0,"State::next") (Model.selfTy S) true).map (·.a) = .ok next := by
  replay_recording h
def mapExpr : X :=
  let m := Pipeline.Surface.Tr.generated "m"
  let ignored := Pipeline.Surface.Tr.generated "ignore"
  let arg := "as_abstract_pc.pc"
  .pair (.mapOf "as_abstract.t" domain
    (.letIn arg (.mapIdx pcs (.var "as_abstract.t"))
      (.matchSum (.var arg) ignored (tag 1 0) m
        (.matchSum (.var m) ignored (tag 1 0) m (.letIn ignored (.var m) (tag 1 1)))))) (.fst (.snd self))

def generated : X := .and (checkKeys pcs) (checkKeys (.snd (.snd self)))

theorem image (h : Lookup rows st) :
    (mapping st S T "State::as_abstract" src_as_abstract).map (·.e) = .ok mapExpr := by
  replay_recording h

theorem declaredTypes (h : Lookup rows st) :
    (typeOkOf st (.def_ 1) S 0).map (·.map (·.e)) = .ok (some generated) := by
  replay_recording h

theorem specTypes (h : Lookup rows st) :
    (typeOkOf st (.def_ 3) T 1).map (·.map (·.e)) = .ok (some (checkKeys pcs)) := by
  replay_recording h
def abstractInit : A := .ret (.pair (.mapOf "init.t" domain (tag 1 0)) (.intLit 0))
def abstractNext : A :=
  let t := TypedTLA.Expr.var "next.t"
  .oneOf "next.t" domain (.req (.eq (.mapIdx pcs t) (tag 1 0))
    (.ret (.pair (.mapUpdate pcs t (tag 1 1)) (.add (.snd self) (.intLit 1)))))

theorem first (h : Lookup rows st) :
    (stepActOf st S (src_init,0,"State::init") (fun _ => none) false).map (·.a) = .ok initial := by
  replay_recording h

theorem importedInit (h : Lookup rows st) :
    (stepActOf st T (Records.Threads.first,1,"increment_abstract::State::init")
      (fun _ => none) false).map (·.a) = .ok abstractInit := by
  replay_recording h

theorem importedNext (h : Lookup rows st) :
    (stepActOf st T (Records.Threads.later,1,"increment_abstract::State::next")
      (Model.selfTy T) true).map (·.a) = .ok abstractNext := by
  replay_recording h

theorem layout (h : Lookup rows st) : Front.lay st Front.layDepth (.def_ 1) = some S := by
  replay_recording h

theorem importedLayout (h : Lookup rows st) : Front.lay st Front.layDepth (.def_ 3) = some T := by
  replay_recording h
end Racy

end Pipeline.Surface.Tr.Fragment.Whole.Paired
