import Pipeline.Surface.Tr.Whole.Records.BodyReplayPair
import Pipeline.Surface.Tr.Whole.Records.BodyValueDescent

/-! F0019, #440. The first and second path checks must agree at the
scanner's selected name slot, even when the type is stored elsewhere. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V Res)
open BodyHistory BodyHistory.Pass
open BodyLimits (ScanCx typed resolved)
open BodyLimits.Failure (resolutionClash visit)

variable {c : ScanCx} {sp pos : Span} {kind : ExprKind} {i j n : Nat}
  {b u a z : St} {w w' : Option Check.Ty} {v r : V} {err : BodyLimits.Problem}
  {g : Graph} {m : String} {leaf : Child}

theorem PathVisit.Note.selected {name : Res} (note : PathVisit.Note c pos b z name)
    (later : During z c.st) (clean : resolutionClash c pos = false) :
    resolved c pos = some name := by
  obtain ⟨a,_,_,unit,active,write,post,within,free⟩ := note
  apply PathVisit.selected (a := a) _ free clean
  rw [← unit]
  split
  · exact (ResFrame.specialized write active (by assumption) (within (by assumption))).later
      (post.during.trans later).resolutions
  exact (ResFrame.ordinary write active (Bool.eq_false_iff.mpr (by assumption))).later
    (post.during.trans later).resolutions

namespace StatementSlot

/-- In ordinary mode, a resolution present after the first pass is
still present after the second. Thus the final no-shadow evidence
applies separately to both writes. -/
theorem ReplayRegion.path (reg : ReplayRegion c b u a z (.mk kind sp))
    (form : PathVisit.Form kind pos)
    (first : (Check.exprAt i (.mk kind sp) w).run b = .ok (v,u))
    (second : (Check.exprAt j (.mk kind sp) w').run a = .ok (r,z))
    (saved : Saved c z sp) (clear : resolutionClash c pos = false) :
    ∃ name, (∀ k, name ≠ Res.fn k) ∧ PathVisit.Present c.st name ∧
      PathVisit.Note c pos b u name ∧ PathVisit.Note c pos a z name ∧
      resolved c pos = some name := by
  have one := ((Pass.step i).exprAt _ _).progress (b := true) first
  have two := ((Pass.step j).exprAt _ _).progress (b := true) second
  have middle := reg.between.trans two.during
  have later := middle.trans reg.tables
  have active := one.record.trans (reg.sameFlag.trans (two.record.symm.trans saved.active))
  obtain ⟨within,flags⟩ := Prod.mk.inj ((PathVisit.exprOwner first).trans
    (reg.sameOwner.trans (PathVisit.exprOwner second).symm))
  obtain ⟨_,left⟩ := ValueRun.full first
  obtain ⟨_,right⟩ := ValueRun.full second
  obtain ⟨_,_,_,prior⟩ := form.note left (reg.sameUnit.trans reg.home) later active
    (fun on => within.trans (saved.stable.1 (flags.symm.trans on)).1)
    (fun off => (saved.noShadow (flags.symm.trans off)).earlier middle.resolutions)
  obtain ⟨_,value,present,last⟩ := form.note right reg.home reg.tables saved.active
    (fun on => (saved.stable.1 on).1) saved.noShadow
  have hit := last.selected reg.tables clear
  cases Option.some.inj ((prior.selected later clear).symm.trans hit)
  exact ⟨_,value,present,prior,last,hit⟩

theorem TwiceAt.pathRemaining {loc} (twice : TwiceAt c (.mk kind sp) w w')
    (form : PathVisit.Form kind pos) (hc : Check.checkModel g m true = .ok c.st)
    (failed : visit (i+1) c n (.value (.mk kind sp)) = .error err)
    (missing : err.kind = .missingRecord)
    (bad : PathVisit.Issue c (valueBudget c n sp) sp pos loc .missingRecord) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,first,second,_,_,reg⟩ := twice
  rcases reg.root first second with ⟨saved,_,ty,_⟩ | clash
  · obtain ⟨_,value,present,_,_,read⟩ := reg.path form first second saved (form.noClash hc failed missing)
    exact bad.impossible hc value present read ⟨_,ty⟩
  rcases valueFailure hc failed with ⟨_,_,tag,_⟩ | good
  · rw [missing] at tag; contradiction
  exact (SiteLimit.instanceClash (a := c) (sp := sp) clash).rejects good.clean

/-- A missing recording cannot end at a path. Its only recursive child
is a constant assignment in the declaring unit with the caller's key. -/
theorem TwiceAt.pathChild {idx q} {hist : History g m c.st} {rs : BodyLimits.RequestRoots c.st}
    (twice : TwiceAt c (.mk kind sp) w w') (form : PathVisit.Form kind pos)
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (caller : At hist idx q) (key : c.key = q.key)
    (path : ChildPath i (.job c n (.value (.mk kind sp))) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ∃ a : ScanCx, ∃ k fuel x, a.st = c.st ∧ a.key = q.key ∧ k < i ∧ ValueRecording a x ∧
      ChildPath k (.job a fuel (.value x)) j leaf := by
  cases path with
  | here =>
    cases gap with
    | path which missing _ why => exact False.elim (twice.pathRemaining which hc bad missing why)
    | missing _ _ why => cases why <;> cases form
    | emptyType =>
      rename_i lit _ _ _
      cases lit with
      | values shape => cases shape <;> cases form
      | pairs => cases form
    | compound other | nonValue other => cases other <;> cases form
    | record => cases form
  | down edge rest =>
    cases edge with
    | path _ next =>
      obtain ⟨_,_,_,state,owner,hit,tail⟩ := next.constantChild selected caller rfl key rest gap
      exact ⟨_,_,_,_,state,owner,Nat.lt_succ_self _,hit,tail⟩
    | branch h => cases h <;> cases form
    | compound other | operand other => cases other <;> cases form
    | entry =>
      rename_i lit _
      cases lit with
      | values shape => cases shape <;> cases form
      | pairs => cases form
    | member | record => cases form

end StatementSlot
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
