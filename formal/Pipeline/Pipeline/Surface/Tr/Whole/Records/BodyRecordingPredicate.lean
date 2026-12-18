import Pipeline.Surface.Tr.Whole.Records.BodyRecordingIntrinsic
import Pipeline.Surface.Tr.Whole.Records.BodyNestedValue

/-! F0019, #440. A predicate tail follows the committed value bindings.
The charged occurrence can be the tail itself or one of its operands. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St V)
open Slots (Focus Good quiet)
open BodyExpr.Ordinary (Intrinsic)

variable {policy : Policy} {k : Focus} {n : Nat} {ss : List SStmt} {tail : SExpr}
  {entry b : St}

/-- Each earlier let is disjoint from the charged tail occurrence.
Keep the binding's checker state, including any new locals, and
preserve the observation from block entry to the actual tail. -/
theorem predicatePrefix (ok : Passive policy) (values : ValueRules policy k.key)
    (bodies : Intrinsic policy k.key)
    (prev : BodyLayout.TailSlot.Prefix (checkDepth-1) false b entry ss)
    (cost : Slots.Cost k.key.span (BodyLimits.Occurrence.visit n (.expr tail)) 1)
    (room : Slots.Room k.key.span (Slots.suffixSites n ss tail) 1)
    (initial : Slots.State k entry) :
    Slots.State k b ∧ b.record = entry.record ∧
      Slots.Room k.key.span (BodyLimits.Occurrence.visit n (.expr tail)) 1 ∧
      CommittedInterval policy entry b := by
  have bound : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet k.key j) e →
      Walks policy (quiet k.key j) (Check.exprBodyAt d e (some .int)) :=
    fun d _ j e => bodies (quiet k.key j).mode d (by omega) e (some .int)
  have calls := BlockCalls.ofExpressions (k := k) ok values bound (bodies.checked values k.mode)
  induction prev with
  | here =>
    rw [Slots.suffixNil] at room
    exact ⟨initial,rfl,room,.empty⟩
  | @next stmt t a rest head _ ih =>
    have remaining : Slots.Cost k.key.span (Slots.suffixSites n rest tail) 1 :=
      Slots.Cost.seq (Slots.growsList fun _ => Slots.growsStmt) cost
    rw [Slots.suffixCons] at room
    obtain ⟨front,later⟩ := room.split Slots.growsStmt remaining
    have good : Good k stmt := Slots.child.stmt (d := n) fun _ => front.none Slots.growsStmt
    obtain ⟨mid,flag⟩ := Slots.afterHead good initial head
    obtain ⟨last,on,available,interval⟩ := ih later mid
    have checked := calls.binding ok (d := checkDepth-1) (by decide) stmt good
    exact ⟨last,on.trans flag,available,((checked head (activeOfState initial)).2).seq interval⟩

variable {q : Block} {pos : Span} {out u : St} {e : SExpr} {v : V}

private theorem predicateEnd {d : Nat} {a : St} {value : Option V}
    (prev : BodyLayout.TailSlot.Prefix d false b entry ss)
    (run : (Check.exprAt d tail (some .bool)).run b = .ok (v,out))
    (trace : BodyStmt.Suffixes d .bool tail a false value entry ss) : a = out := by
  induction prev with
  | here =>
    cases trace with
    | value last => rw [run] at last; cases last; rfl
  | next head _ ih =>
    cases trace with
    | cons hit _ more => rw [head] at hit; cases hit; exact ih more

/-- The prefix, tail and scope exit belong to the same committed call.
The charge can come from any protected operand inside the tail. -/
theorem predicateBlock (plain : q.start.structLets = false)
    (action : q.sig.action = false) (result : q.sig.result = .bool)
    (body : q.item.body = .mk ss tail pos)
    (enter : Check.enter.run q.start = .ok ((),entry))
    (prev : BodyLayout.TailSlot.Prefix (checkDepth-1) false b entry ss)
    (run : (Check.exprAt (checkDepth-1) tail (some .bool)).run b = .ok (v,out))
    (child : BodyLayout.InsideValue b out tail e u) :
    ExitAt q out ∧ Slots.Cost e.sp (Slots.bodySites q.item) 1 ∧ Slots.Local q e u := by
  have ordinary := Slots.ordinaryRoot (.inr result)
  constructor
  · intro t call
    obtain ⟨a,_,trace,left⟩ := Slots.ordinarySuffixRun plain ordinary body enter call
    rw [action,result] at trace
    rw [← predicateEnd prev run trace]
    exact left
  have inside := child.returned (.value run)
  refine Slots.fromOrdinarySuffix plain ordinary body enter inside.costSuffix ?_
  intro mode k h on room a value trace
  rw [action,result] at trace
  exact prev.keep inside h on room trace

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
