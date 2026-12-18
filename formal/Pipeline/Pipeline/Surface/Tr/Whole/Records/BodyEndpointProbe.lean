import Pipeline.Surface.Tr.Whole.Records.BodyEndpointCall
import Pipeline.Surface.Tr.Whole.Records.BodyProbeSurvival

/-! F0019, #440. An action probe in a computed bound has no value slot
of its own. Retain the receiver and argument visits across the target
of steps_to and the reference write that closes either predicate. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory
open BodyLimits (ScanCx)
open BodyLimits.Failure (CallForm)
open ActionPredicate

variable {c : ScanCx} {x : Expr} {s sp : Span} {args : List Arg} {p : _root_.Surface.Path}

def EndpointProbe (c : ScanCx) (x : Expr) : Prop :=
  ∃ d b a call, (Check.actionCallAt d x).run b = .ok (some call,a) ∧ EndpointRegion c b a

theorem EndpointValue.enabled (seen : EndpointValue c (.mk (.call (.mk (.path p) sp) args) s))
    (en : Check.pathText p = "enabled") :
    ∃ id x, args = [.mk id x] ∧ EndpointProbe c x := by
  obtain ⟨_,_,_,_,_,body,_,reg⟩ := seen.body
  obtain ⟨d,run⟩ := callBody body
  obtain ⟨_,_,_,_,rfl,probe,last⟩ := ActionPredicate.enabled en run
  obtain ⟨_,valid,_⟩ := (Index.step d).actionCallAt _ (Index.Extent.refl _) reg.valid probe
  have close := (Index.Safe.addRef _) (Index.Extent.refl _) valid last
  exact ⟨_,_,rfl,_,_,_,_,probe,reg.before (Index.Extent.trail close.1)⟩

theorem EndpointValue.stepsTo (seen : EndpointValue c (.mk (.call (.mk (.path p) sp) args) s))
    (st : Check.pathText p = "steps_to") :
    ∃ id x other y, args = [.mk id x,.mk other y] ∧ EndpointProbe c x ∧ EndpointValue c y := by
  obtain ⟨_,_,_,_,_,body,_,reg⟩ := seen.body
  obtain ⟨d,run⟩ := callBody body
  obtain ⟨_,_,_,_,_,_,_,_,rfl,probe,target,last⟩ := steps st run
  obtain ⟨_,valid,good⟩ := (Index.step d).actionCallAt _ (Index.Extent.refl _) reg.valid probe
  have dest := Index.Good.some (Index.Good.result (Index.Good.unsome good))
  obtain ⟨more,ready,_⟩ := (Index.step d).exprAt _ _ dest (Index.Extent.refl _) valid target
  have close := (Index.Safe.addRef _) (Index.Extent.refl _) ready last
  have pre := reg.before (Index.Extent.trail close.1)
  have progress := ((Pass.step d).actionCallAt _).progress (b := true) probe
  exact ⟨_,_,_,_,rfl,⟨_,_,_,_,probe,pre.before (Index.Extent.trail more)⟩,
    (pre.after progress (probeOwner probe) valid).full target dest⟩

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem EndpointProbe.inputs {pos recv} (probe : EndpointProbe c x) (form : CallForm x pos recv args) :
    (∀ {a}, recv = some a → EndpointValue c a) ∧
    (∀ {id e}, Arg.mk id e ∈ args → EndpointValue c e) := by
  obtain ⟨d,_,_,_,run,reg⟩ := probe
  obtain ⟨_,_,_,_,_,site,_⟩ := BodyStmt.Calls.probeWrite run
  cases site <;> cases form
  · cases d with
    | zero => rw [Check.actionCallAt] at run; contradiction
    | succ d =>
      obtain ⟨_,_,first,trace⟩ := ActionPredicate.methodTrace run reg.valid
      obtain ⟨_,visit⟩ := ValueRun.full first
      obtain ⟨pre,owner⟩ := visit.progressOwner
      refine ⟨?_,fun hit => reg.argument pre owner trace hit⟩
      intro a same
      cases same
      rw [Check.actionCallAt.eq_def] at run
      dsimp -zeta only [Expr.k,Expr.sp] at run
      apply reg.receiver run
      intro v m ok
      have _ih := Index.step d
      checker_index
  · exact ⟨fun eq => by contradiction,fun hit =>
      reg.argument (.refl _) rfl (directTrace run reg.valid) hit⟩
  obtain ⟨_,pre,keep,trace⟩ := specializedTrace run reg.valid
  refine ⟨fun eq => by contradiction,fun hit => reg.argument pre ?_ trace hit⟩
  exact PathVisit.inactiveOwner fun {_} off h =>
    keep (fun _ _ => Slots.AllowedAt.source (fun live => (off live).elim)) h

/-- The action name is written after its arguments, before any target
visit. Preserve the exact key even when its declaration was specialized
during the probe. A conflicting resolution is diagnosed before dispatch. -/
theorem EndpointProbe.resolved {g m} (probe : EndpointProbe c x)
    (hc : Check.checkModel g m true = .ok c.st) :
    ∃ sp recv args key ps t, ∃ a z : Check.St, BodyStmt.Calls.CallSite x sp recv args ∧
      a.callables.get? key = some (.action ps t) ∧ BodyStmt.Calls.Link a z ∧
      Index.TypeTrail z c.st ∧ (BodyLimits.Failure.resolutionClash c sp = false →
        BodyLimits.resolved c sp = some (.fn key)) := by
  obtain ⟨d,_,_,_,run,reg⟩ := probe
  obtain ⟨sp,_,_,_,u,site,_,link,sig,note⟩ := BodyStmt.Calls.probeWrite run
  refine ⟨_,_,_,_,_,_,_,_,site,sig,link,reg.later,?_⟩
  have effect := ((Pass.step d).actionCallAt _).progress (b := true) run
  have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
  have active := wrote.record.symm.trans (effect.record.trans reg.active)
  have home := wrote.cur.symm.trans (effect.cur.trans reg.home)
  obtain ⟨owner,mode⟩ := Prod.mk.inj ((PathVisit.resOwner note).symm.trans (probeOwner run))
  intro clean
  refine PathVisit.selected (a := u) ?_ ?_ clean
  · rw [← home]
    split
    · rename_i on
      have within := owner.trans (reg.owner (mode.symm.trans on))
      exact (Pass.ResFrame.specialized note active on within).later reg.later.resolutions
    exact (Pass.ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))).later
      reg.later.resolutions
  intro off
  obtain ⟨history⟩ := checkedHistory hc
  rw [reg.ordinary (mode.symm.trans off)]
  exact (Slots.emptyKey history c.unit sp).2.owner _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
