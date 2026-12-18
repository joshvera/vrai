import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleRange
import Pipeline.Surface.Tr.Whole.Records.BodyExprCoverage
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingSteps

/-! F0019, #440. Carry one role observation through the other arms
of a checked match in inference order, including their local scopes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory.RecordingFrame
open BodyHistory.Slots
open BodyLimits.Occurrence
open BodyExpr (armBody armPattern)

variable {c : Cx} {sp loc : Span} {k : Focus} {n d : Nat} {t target : Check.Ty}
  {arms : List _root_.Surface.Arm} {is : List Nat} {b a u m z : St}
  {w hint : Option Check.Ty} {x e : SExpr} {p : _root_.Surface.Pattern}

/-- The recursive calls needed for one role. Only ask for expression
walks at source arms whose body does not contain that pattern site. -/
structure ArmInputs (c : Cx) (sp : Span) (k : Focus) (d n : Nat)
    (arms : List _root_.Surface.Arm) : Prop where
  supported : Tables (site c sp) c.st
  aliases : Alias.Children c sp k d
  body : ∀ row ∈ arms, ByRole.Apart sp (visit n (.expr (armBody row))) .pattern →
    ∀ w, SiteWalk c sp k (Check.exprAt d (armBody row) w)

structure ArmCalls (c : Cx) (sp : Span) (k : Focus) (d n : Nat)
    (arms : List _root_.Surface.Arm) : Prop extends ArmInputs c sp k d n arms where
  limit : d ≤ checkDepth

theorem ArmCalls.resolve (calls : ArmCalls c sp k d n arms) :
    ∀ i, i < d → ∀ path w, Walks (scopedRole c sp) k (Check.resolveCtorAt i path w) :=
  let targets := calls.aliases.targets calls.supported calls.limit
  (targets.intervals calls.supported calls.limit).resolve calls.supported calls.limit

private theorem armParts {row : _root_.Surface.Arm}
    (away : ByRole.Apart sp (visit (n+1) (.arm row)) .pattern) :
    ByRole.Apart sp (visit n (.pat (armPattern row))) .pattern ∧
    ByRole.Apart sp (visit n (.expr (armBody row))) .pattern := by
  cases row
  rw [visit.eq_def] at away
  exact away.seq ByRole.growsVisit ByRole.growsVisit

/-- Preserve the watched role across one reached sibling. The body
receives the state after the successful pattern check, with its locals. -/
theorem ArmCalls.sibling {row : _root_.Surface.Arm} {ip y}
    (calls : ArmCalls c sp k d n arms) (mem : row ∈ arms)
    (away : ByRole.Apart sp (visit (n+1) (.arm row)) .pattern)
    (enter : Check.enter.run b = .ok ((),a))
    (pat : (Check.patternAt d (armPattern row) t none).run a = .ok (ip,u))
    (body : (Check.exprAt d (armBody row) w).run u = .ok (y,m))
    (leave : Check.leave.run m = .ok ((),z)) :
    Carries (policy c sp) (Ready c k) b z := by
  obtain ⟨left,right⟩ := armParts away
  have checked : Carries (policy c sp) (Ready c k) a u :=
    apartPattern calls.resolve left pat
  exact (enterScope enter).trans (checked.trans
    ((calls.body row mem right w body).trans (leaveScope leave)))

theorem ArmCalls.earlier (calls : ArmCalls c sp k d n arms)
    (checks : BodyExpr.Prefix d arms t b is w z hint)
    (away : ∀ i ∈ is, arms[i]! ∈ arms ∧ ByRole.Apart sp (visit (n+1) (.arm arms[i]!)) .pattern) :
    Carries (policy c sp) (Ready c k) b z := by
  induction checks with
  | nil => exact .refl _
  | cons enter pat body leave _ ih =>
    obtain ⟨mem,sep⟩ := away _ (.head _)
    exact (calls.sibling mem sep enter pat body leave).trans
      (ih (fun j hj => away j (.tail _ hj)))

theorem ArmCalls.later {rows} (calls : ArmCalls c sp k d n arms)
    (checks : BodyExpr.ArmSteps d arms t target b is w z rows)
    (away : ∀ i ∈ is, arms[i]! ∈ arms ∧ ByRole.Apart sp (visit (n+1) (.arm arms[i]!)) .pattern) :
    Carries (policy c sp) (Ready c k) b z := by
  induction checks with
  | nil => exact .refl _
  | cons enter pat body leave _ _ ih =>
    obtain ⟨mem,sep⟩ := away _ (.head _)
    exact (calls.sibling mem sep enter pat body leave).trans
      (ih (fun j hj => away j (.tail _ hj)))

/-- Split the actual schedule at the chosen pattern check. The first
interval includes the scrutinee and all earlier rows. The second starts
at this row's body and ends after exhaustiveness. -/
theorem ArmCalls.around {y v : V}
    (calls : ArmCalls c sp k d n arms)
    (subject : ByRole.Apart sp (visit (n+1) (.expr x)) .pattern →
      SiteWalk c sp k (Check.exprAt d x none))
    (first : (Check.exprAt d x none).run b = .ok (y,a))
    (plan : BodyExpr.ArmSchedule d arms y.ty loc a w v z)
    (row : BodyExpr.RowAt d arms y.ty target a w p e u m hint)
    (cost : Charged sp p)
    (room : ByRole.Room sp (visit (n+2) (.expr (.mk (.match_ x arms) loc))) 1 .pattern) :
    Carries (policy c sp) (Ready c k) b u ∧ Carries (policy c sp) (Ready c k) m z := by
  obtain ⟨out,post,checked,_⟩ := row.body
  obtain ⟨pre,i,tail,start,site,mid,last,rows,pats,order,prior,hit,enter,leave,suffix,finish⟩ :=
    row.suffix plan checked
  obtain ⟨scrut,body,sides⟩ := armSeparation order hit cost room
  have source (j) (mem : j ∈ pre ++ i :: tail) : arms[j]! ∈ arms := by
    have lt := List.mem_range.mp (order.perm.mem_iff.mp mem)
    rw [getElem!_pos arms j lt]
    exact List.getElem_mem _
  have before := calls.earlier prior (fun j h =>
    ⟨source j (List.mem_append_left _ h),sides j (List.mem_append_left _ h)⟩)
  have after := calls.later suffix (fun j h =>
    ⟨source j (List.mem_append_right _ (.tail _ h)),sides j (List.mem_append_right _ h)⟩)
  have member := source i (List.mem_append_right _ (.head _))
  rw [hit] at member
  have own := calls.body _ member body hint checked
  exact ⟨(subject scrut first).trans (before.trans (enterScope enter)),
    own.trans ((leaveScope leave).trans (after.trans (atSite (Walks.exhaustive _ _ _) finish)))⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
