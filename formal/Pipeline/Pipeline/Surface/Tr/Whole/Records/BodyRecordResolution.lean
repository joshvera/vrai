import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueTables
import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdered

/-! F0019, #440. A successful constructor resolution selects an actual
row, including an unqualified name taken from the global registry. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open BodyHistory.Pass (step)
open BodyStmt.Guard (Registry variants variantRun foundIndex)

variable {st b mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {d fuel i : Nat} {p : _root_.Surface.Path} {e : SExpr} {t : Check.Ty}

/-- A global constructor's owner was already allocated at the start
of the visit. Later entries in the type table cannot supply the row. -/
theorem Visit.registry (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) : Registry b := by
  have valid := (here.path.index selected).1
  have earlier := ((step (d+2)).exprAt _ _).progress (b := true) here.effective
  have later := (earlier.tables rfl).trans (here.following selected).toTables
  rw [here.finalState] at later
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  intro key id i hit
  have bound : id < b.types.size := valid.ctors _ _ hit (id,i) (by simp)
  obtain ⟨cs,k,decl,slot⟩ := BodyStmt.Guard.registered history selected key id i
    (by rwa [later.globals])
  refine ⟨cs,k,?_,slot⟩
  simpa only [variants,getElem!_def,later.rows id bound] using decl

private def RowAt (z : St) (t : Check.Ty) (i : Nat) : Prop :=
  ∃ cs k, variants z t = some cs ∧ cs[i]? = some k

private theorem foundRow {cs : List Check.Ctor} {name : String}
    (decl : variants b t = some cs)
    (index : cs.findIdx? (·.name == name) = some i) : RowAt b t i := by
  obtain ⟨k,slot⟩ := foundIndex index
  exact ⟨cs,k,decl,slot⟩

set_option maxHeartbeats 1600000 in
private theorem resolveRow (registered : Registry b)
    (hit : (Check.resolveCtorAt (d+1) p w).run b = .ok (some (t,i),mid)) :
    RowAt mid t i := by
  have scope : (Check.scopedPath p).run b = .ok (Check.scopedPath.go b b.cur p.segments,b) := rfl
  rw [Check.resolveCtorAt.eq_def] at hit
  simp only [StateT.run_bind,scope,BodyHistory.okBind,StateT.run_get,pure_bind] at hit
  generalize Check.scopedPath.go b b.cur p.segments = pair at hit
  obtain ⟨j,xs⟩ := pair
  match xs with
  | [] | _::_::_::_ => dsimp only at hit; cases hit
  | [x] =>
    cases w <;> simp only [StateT.run_bind,variantRun,BodyHistory.okBind] at hit
    case' some expected =>
      split at hit
      case' h_1 cs decl =>
        split at hit
        case h_1 tag index =>
          cases hit
          exact foundRow decl index
    all_goals
      split at hit
      · obtain ⟨_,_,bad,_⟩ := bindRun hit
        contradiction
      simp only [StateT.run_bind,StateT.run_get,pure_bind] at hit
      split at hit
      · rename_i id tag key
        cases hit
        exact registered _ _ _ key
      · contradiction
      · split at hit <;> cases hit
  | [y,x] =>
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at hit
    generalize b.units[j]!.pre ++ y.text = key at hit
    split at hit
    case' isTrue =>
      split at hit
      case' h_1 id =>
        simp only [StateT.run_bind,StateT.run_get,pure_bind] at hit
        split at hit
        case' isTrue =>
          simp only [StateT.run_bind,variantRun,BodyHistory.okBind] at hit
          split at hit
          case h_1 cs decl =>
            split at hit
            · rename_i tag index
              cases hit
              exact foundRow decl index
            · obtain ⟨_,_,bad,_⟩ := bindRun hit
              contradiction
    all_goals
      simp only [StateT.run_bind,StateT.run_get,pure_bind] at hit
      split at hit
      case h_3 => cases hit
      case' h_2 =>
        obtain ⟨_,_,_,hit⟩ := bindRun hit
      all_goals
        simp only [StateT.run_bind,variantRun,BodyHistory.okBind] at hit
        split at hit
        · rename_i cs decl
          split at hit
          · rename_i tag index
            cases hit
            exact foundRow decl index
          · contradiction
        · cases hit

theorem registryIndex {j : Nat} {a : St} (registered : Registry b)
    (hit : (Check.resolveCtorAt j p w).run b = .ok (some (t,i),a)) :
    ∃ cs k, variants a t = some cs ∧ cs[i]? = some k := by
  cases j with
  | zero => rw [Check.resolveCtorAt.eq_def] at hit; contradiction
  | succ j => exact resolveRow registered hit

/-- Resolution can fill an alias cache or specialize a type. Read the
row from the state returned by resolution, before the field check. -/
theorem Visit.resolvedIndex {j : Nat} {a : St}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (hit : (Check.resolveCtorAt j p w).run b = .ok (some (t,i),a)) :
    ∃ cs k, variants a t = some cs ∧ cs[i]? = some k :=
  registryIndex (here.registry selected) hit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
