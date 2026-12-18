import Pipeline.Surface.Tr.Whole.Records.BodyRecordActions
import Pipeline.Surface.Tr.Whole.Records.BodySlotCommitted

/-! F0019, #440. Protect the scrutinee's type across the source arms,
including branches skipped by ordered translation. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (Before scopeRun checkBlock)
open BodyHistory.Slots
open BodyLimits.Occurrence

variable {start b u z : St} {n d : Nat} {e tail : SExpr} {sp : Span}
  {xs : Arms} {ss rest : List SStmt} {k : Focus}

private theorem beforeCost (before : Before d start ss b rest)
    (cost : Cost sp (suffixSites n rest tail) 1) :
    Cost sp (suffixSites n ss tail) 1 := by
  induction before with
  | here => exact cost
  | next _ _ ih =>
    apply ih
    rw [suffixCons]
    exact Cost.seq growsStmt cost

private theorem beforeSite (before : Before d start ss b rest)
    (cost : Cost k.key.span (suffixSites n rest tail) 1)
    (initial : State k start) (room : Room k.key.span (suffixSites n ss tail) 1) :
    State k b ∧ Room k.key.span (suffixSites n rest tail) 1 := by
  induction before with
  | here => exact ⟨initial,room⟩
  | next _ head ih =>
    obtain ⟨prior,space⟩ := ih (by rw [suffixCons]; exact Cost.seq growsStmt cost)
    rw [suffixCons] at space
    obtain ⟨first,more⟩ := space.split growsStmt cost
    have free := child.stmt (k := k) (fun _ => first.none growsStmt)
    exact ⟨((step d).stepStmtAt _ free prior head).1,more⟩

private theorem afterArms {seen t state}
    (runs : ArmRuns d t state sp u seen xs z)
    (apart : Apart k.key.span (xs.forM fun a => visit n (.arm a))) (initial : State k u) :
    State k z := by
  induction runs with
  | done cover => exact (Safe.exhaustive _ _ _ initial cover).1
  | @cons b a m y next z p pat body pos rest seen enter pattern branch leave later ih =>
    change Apart k.key.span (visit n (.arm (.mk p body pos)) >>= fun _ =>
      rest.forM fun a => visit n (.arm a)) at apart
    obtain ⟨first,more⟩ := apart.seq growsVisit (growsList fun _ => growsVisit)
    have free := child.arm (k := k) (fun _ => first)
    have inside := (Safe.enter initial enter).1
    have written := ((step d).patternAt _ _ _ inside pattern).1
    have done := ((step d).stepBranchAt _ _ (Good.takeArm_mk free) written branch).1
    exact ih more (Safe.leave done leave).1

private theorem matchCost :
    Cost e.sp (suffixSites (n+1) [] (.mk (.match_ e xs) sp)) 1 := by
  rw [suffixNil,visit.eq_def]
  exact Cost.seq growsAdd (Cost.seq (costRoot n e) (growsList fun _ => growsVisit))

private theorem matchSite {mode : Mode} {v : V} {state}
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (runs : ArmRuns d v.ty state sp u [] xs z)
    (initial : State (focus mode e.sp) b) (active : b.record = true)
    (room : Room e.sp (suffixSites (n+1) [] (.mk (.match_ e xs) sp)) 1) :
    State (save (focus mode e.sp) u) z ∧ Recorded (focus mode e.sp) e u := by
  rw [suffixNil,visit.eq_def] at room
  have arms := growsList (sp := e.sp) (l := xs) (f := fun a => visit n (.arm a))
    (fun _ => growsVisit)
  have pair := (room.split growsAdd (Cost.seq (costRoot n e) arms)).2
  obtain ⟨one,rest⟩ := pair.split (costRoot n e) arms
  have saved : Recorded (focus mode e.sp) e u :=
    ⟨atExpression initial ⟨rfl,rfl⟩ rfl rfl one
      (fun r => (BodyExpr.expectedResult r).1) expr,d,none,b,v,active,.inl expr⟩
  exact ⟨afterArms runs (rest.none arms) saved.atNode,saved⟩

/-- The source walk counts this scrutinee in the selected declaration.
With one occurrence available, earlier statements cannot write its slot
and every arm preserves the type saved immediately after the check. -/
theorem stepSlot {q : BodyHistory.Block} {v : V} {s : Span}
    (action : q.sig.action = true)
    (body : q.item.body = .mk ss (.mk (.match_ e xs) sp) s)
    (entered : Check.enter.run q.start = .ok ((),start))
    (before : Before (checkDepth-1) start ss b [])
    (expr : (Check.exprAt (checkDepth-2) e none).run b = .ok (v,u))
    (runs : ArmRuns (checkDepth-2) v.ty q.sig.result sp u [] xs z)
    (finish : (BodyStmt.steps (checkDepth-1) q.sig.result [] (.mk (.match_ e xs) sp)).run b =
      .ok ((),z)) :
    Cost e.sp (bodySites q.item) 1 ∧ Local q e u := by
  have cost : Cost e.sp (suffixSites (checkDepth-1) [] (.mk (.match_ e xs) sp)) 1 :=
    matchCost (n := checkDepth-2)
  constructor
  · rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
    exact beforeCost before cost
  intro mode key initial active room y run
  rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
  rw [checkBlock,action,ite_eq_left rfl,body,Check.stepBlock,
    show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.stepBlockRun] at run
  obtain ⟨_,_,entry,loop,leave⟩ := scopeRun run
  rw [entered] at entry
  cases entry
  have same := before.rest loop
  rw [finish] at same
  cases same
  obtain ⟨here,available⟩ := beforeSite before cost (Safe.enter initial entered).1 room
  have record : b.record = true := before.progress.record.trans (by cases entered; exact active)
  obtain ⟨last,saved⟩ := matchSite (n := checkDepth-2) expr runs here record available
  exact ⟨(Safe.leave last leave).1,saved⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
