import Pipeline.Surface.Tr.Whole.Records.BodyExprCache
import Pipeline.Surface.Tr.Whole.Records.BodyExprReach
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRhsSlots

/-! F0019, #440. Transport a cached constant type from the declaration
passes to the checker input of an expression in a committed block. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.ConstantCache
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open Lexical (Keeps)

variable {key : String} {ty : Check.Ty} {st b a u z : St}
  {rs : BodyLimits.RequestRoots st} {g : Graph} {model : String} {h : History g model st}
  {c : Cx} {d n : Nat} {w : Option Check.Ty} {x : SExpr}

/-- A predicate binding may check an annotation and a destructuring
pattern. Action statements instead use the full step checker. -/
theorem binding (i : Nat) (stmt : SStmt) :
    Keeps (Has key ty) (BodyStmt.binding i stmt) := by
  have ih := step key ty i
  cases stmt <;> unfold BodyStmt.binding <;> constant_cache_effect

theorem statements {tail act xs Γ}
    (p : Phases h) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail act d b xs n Γ c) (cached : Has key ty p.declared) :
    Has key ty b := by
  induction path with
  | root entry _ =>
    obtain ⟨_,_,pos,_,_,_,enter,_⟩ := BodyStmt.RhsSlots.selectedEntry h selected entry
    obtain ⟨_,atPos,hit⟩ := Option.bind_eq_some_iff.mp pos.position
    exact Safe.enter (atBlock p (List.mem_of_getElem? atPos) hit cached) enter
  | suffix _ head _ ih =>
    cases act with
    | false => exact binding _ _ ih head
    | true => exact (step key ty _).stepStmtAt _ ih head

/-- An ordinary return starts after the failed action-call probe.
Guards and predicate tails start at the statement suffix itself. -/
theorem boundary (p : Phases h) (selected : BodyLimits.roots st = .ok rs)
    (root : Boundary rs c d b x w) (cached : Has key ty p.declared) :
    Has key ty b := by
  cases root with
  | predicate path | binding path | matching path => exact statements p selected path cached
  | action site =>
    cases site with
    | guard path => exact statements p selected path cached
    | returned path _ probe =>
      exact (step key ty d).actionCallAt x (statements p selected path cached) probe

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.ConstantCache
