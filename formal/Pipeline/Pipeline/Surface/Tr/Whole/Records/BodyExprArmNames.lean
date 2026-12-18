import Pipeline.Surface.Tr.Whole.Records.BodyExprShort
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatScope

/-! F0019, #440. A later alternative runs above the first alternative's
exports. Compare its writes to the arm body over the caller's tail. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St)
open BodyRecords (ReflectsLocals)
open BodyStmt
open BodyStmt.MatchRhs
open BodyStmt.MatchRhs.Sibling
open BodyHistory

variable {a b z u m : St} {fs : List Check.Field} {binds : List (Nat × String)}
  {c : Cx} {d n : Nat} {arms : List _root_.Surface.Arm} {input target : Check.Ty}
  {w hint : Option Check.Ty} {pat : _root_.Surface.Pattern} {e : SExpr}

theorem Exports.absent {name} (out : Exports a u) (miss : BodyBindings.visible a name = none) :
    BodyBindings.visible u name = none := by
  cases hit : BodyBindings.visible u name with
  | none => rfl
  | some pair =>
    obtain ⟨ty,o⟩ := pair
    obtain ⟨_,present⟩ := out.names name ty o hit
    cases miss.symm.trans present

theorem FieldWrites.under (writes : FieldWrites fs binds a z) (outer : Guard.Ambient) :
    FieldWrites fs binds (Guard.under outer a) (Guard.under outer z) := by
  induction writes with
  | nil => exact .nil
  | cons hit _ ih =>
    rw [Guard.underPush] at ih
    exact .cons hit ih

/-- Reversing sibling agreement requires replacing its temporary
outer scopes. They can still contain bindings from the first pattern. -/
theorem RowAt.siblingLocals {start : St}
    (row : RowAt d arms input target b w pat e a u hint)
    (prev : ReflectsLocals b c) (writes : FieldWrites fs binds start z)
    (home : header z = header a) (agree : Agrees z u) :
    ReflectsLocals u (binds.foldl (fun scope item => scope.bind item.2) c) := by
  obtain ⟨_,run⟩ := row.pattern
  have frame := patternFrame run
  have back : Exports u (Guard.under (some a.body.scopes.tail) z) :=
    exportsOf (frame.1.trans home.symm) (fun x => (agree x).symm) frame.2
  exact (writes.under (some a.body.scopes.tail)).reflects row prev fun _ => back.absent

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
