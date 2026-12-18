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

/-- Only a nonempty binding list can hide a missing checker name.
Follow the actual probe to a positional or named leaf, including
later siblings at any depth. -/
theorem RowAt.flatLocals {ctor : Check.Ctor} {cs}
    (row : RowAt d arms input target b w pat e a u hint)
    (prev : ReflectsLocals b c) (flat : flatPattern c input pat = true)
    (hit : patBinds ctor.name (ctor.fields.map c.patternField) n pat = some (.ok binds))
    (room : n+2 ≤ d) (valid : ArmIndices c.st input a u hint) (home : a.cur = c.unit)
    (registry : Guard.Registry c.st) (unit : c.unit < c.st.units.size)
    (clear : c.st.opaqueTys = []) (names : ConstructorNames c.st input)
    (table : c.ctorInfo input = .ok cs) (member : (ctor.name,ctor.fields) ∈ cs) :
    ReflectsLocals u (binds.foldl (fun scope item => scope.bind item.2) c) := by
  cases binds with
  | nil => exact fun name absent => prev name (row.absentBefore absent)
  | cons binding rest =>
    obtain ⟨_,_,_,_,_,_,_,_,entered⟩ := row.start
    have empty : locals a = [] := by cases entered; rfl
    obtain ⟨_,run⟩ := row.pattern
    obtain ⟨leaf,i,route,single,known,pick⟩ := flatRoute flat hit
    obtain ⟨j,s,v,last,depth,start,_,check,state,ty,post,agree⟩ :=
      route.visit empty run room valid.state valid.input valid.tables
    have cur : s.cur = a.cur := congrArg Prod.fst start
    have sites := Guard.orderedPrefixes (a := c) registry state ty check (cur.trans home) post
    have finish := (patternFrame check).1.trans start
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
    rw [Nat.add_comm 3] at check sites
    obtain ⟨kind,sp⟩ := leaf
    cases kind
    case positional =>
      rw [flatPattern] at known
      obtain ⟨_,_,writes⟩ := positionalChecked names table member known unit clear check sites pick
      exact row.siblingLocals prev writes finish agree
    case named =>
      rw [flatPattern] at known
      obtain ⟨_,_,writes⟩ := namedChecked names table member known unit clear check sites pick
      exact row.siblingLocals prev writes finish agree
    case or => exact False.elim (single _ _ rfl)
    case path =>
      rw [patBinds] at pick
      dsimp only at pick
      split at pick <;> cases pick
    all_goals rw [patBinds.eq_def] at pick; cases pick

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
