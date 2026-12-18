import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatArms
import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdered

/-! F0019, #440. Retain checker indices and the table suffix at the
same row as the scoped arm, including a seed visited out of order. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyExpr (ArmSteps ArmRow armPattern armBody)

variable {d i : Nat} {arms : List _root_.Surface.Arm} {t target : Check.Ty}
  {a b z st : St} {w : Option Check.Ty} {indices : List Nat} {rows : List ArmRow}

private theorem progress (steps : ArmSteps d arms t target b indices w z rows) :
    Pass.Progress true b z := by
  induction steps with
  | nil => exact .refl _
  | cons enter pat body leave _ _ ih =>
    exact (Pass.Safe.enter.progress enter).trans
      ((((Pass.step d).patternAt _ _ _).progress pat).trans
        ((((Pass.step d).exprAt _ _).progress body).trans
          ((Pass.Safe.leave.progress leave).trans ih)))

structure ArmIndices (st : St) (t : Check.Ty) (u m : St) (hint : Option Check.Ty) : Prop where
  state : Index.State (Index.extent u) u
  input : Index.Good (Index.extent u) t
  tables : Pass.Tables m st
  body : Index.State (Index.extent m) m
  expected : Index.Good (Index.extent m) hint

private theorem selectRow (steps : ArmSteps d arms t target b indices w z rows)
    (mem : i ∈ indices) (valid : Index.State (Index.extent b) b)
    (input : Index.Good (Index.extent b) t) (dest : Index.Good (Index.extent b) w)
    (later : Pass.Tables z st) :
    ∃ pre post s hint u m, indices = pre ++ i :: post ∧
      BodyExpr.Prefix d arms t b pre w s hint ∧ Check.enter.run s = .ok ((),u) ∧
      (∃ pat, (Check.patternAt d (armPattern arms[i]!) t none).run u = .ok (pat,m)) ∧
      (∃ y last, (Check.exprAt d (armBody arms[i]!) hint).run m = .ok (y,last) ∧
        BodyExpr.LayoutEq y.ty target) ∧ ArmIndices st t u m hint := by
  induction steps with
  | nil => contradiction
  | @cons _ _ _ _ _ _ _ _ hint _ _ _ enter pat body leave layout tail ih =>
    obtain ⟨l₁,s₁,_⟩ := Index.Safe.enter (Index.Extent.refl _) valid enter
    have field := Index.Bound.more l₁ input
    obtain ⟨l₂,s₂,_⟩ := (Index.step d).patternAt _ _ none field Index.Good.none
      (Index.Extent.refl _) s₁ pat
    have expected := Index.Bound.more l₂ (Index.Bound.more l₁ dest)
    rcases List.mem_cons.mp mem with rfl | next
    · have finish := (Pass.Safe.leave.progress leave).trans (progress tail)
      have post := (((Pass.step d).exprAt _ _).progress body).trans finish
      exact ⟨[],_,_,_,_,_,rfl,.nil,enter,⟨_,pat⟩,⟨_,_,body,layout⟩,
        s₁,field,(post.tables rfl).trans later,s₂,expected⟩
    obtain ⟨l₃,s₃,val⟩ := (Index.step d).exprAt _ _ expected (Index.Extent.refl _) s₂ body
    obtain ⟨l₄,s₄,_⟩ := Index.Safe.leave (Index.Extent.refl _) s₃ leave
    have ty := Index.Bound.more l₄ (Index.Bound.more l₃ (Index.Bound.more l₂ field))
    obtain ⟨pre,post,s,hint,u,m,rfl,start,rest⟩ := ih next s₄ ty (by
      cases hint with
      | some _ => exact Index.Bound.more l₄ (Index.Bound.more l₃ expected)
      | none => exact Index.Good.some (Index.Good.siblingTy (Index.Bound.more l₄ (Index.Good.val val)))) later
    exact ⟨_::pre,post,s,hint,u,m,rfl,.cons enter pat body leave start,rest⟩

theorem checkedRow {sp result p e site}
    (schedule : BodyExpr.ArmSchedule d arms t sp a w result z)
    (valid : Index.State (Index.extent a) a)
    (input : Index.Good (Index.extent a) t) (dest : Index.Good (Index.extent a) w)
    (later : Pass.Tables z st) (mem : _root_.Surface.Arm.mk p e site ∈ arms) :
    ∃ u m hint, BodyExpr.RowAt d arms t result.ty a w p e u m hint ∧
      ArmIndices st t u m hint := by
  obtain ⟨i,lt,hit⟩ := List.getElem_of_mem mem
  have eq : arms[i]! = .mk p e site := by rw [getElem!_pos arms i lt,hit]
  obtain ⟨order,rows,last,perm,steps,finish,_⟩ := schedule
  obtain ⟨pre,post,s,hint,u,m,rfl,start,enter,test,body,ok⟩ :=
    selectRow steps (perm.perm.mem_iff.mpr (List.mem_range.mpr lt)) valid input dest
      (((Pass.Safe.exhaustive _ _ _).tables finish).trans later)
  rw [eq] at test body
  exact ⟨u,m,hint,⟨⟨pre,i,post,s,site,perm,start,eq,enter⟩,test,body⟩,ok⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
