import Pipeline.Surface.Tr.Whole.Records.BodyReplayPair
import Pipeline.Surface.Tr.Whole.Records.BodyValueDescent

/-! F0019, #440. The first and second path checks must agree at the
scanner's selected name slot, even when the type is stored elsewhere. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St Res)
open BodyHistory BodyHistory.Pass
open BodyLimits (ScanCx typed resolved)
open BodyLimits.Failure (resolutionClash visit)

variable {c : ScanCx} {sp pos : Span} {kind : ExprKind} {i j n : Nat}
  {b u a z : St} {w w' : Option Check.Ty} {err : BodyLimits.Problem}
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

theorem ValueRun.progressOwner {x : Expr} (run : ValueRun i b x w z) :
    Progress true b z ∧ PathVisit.owner z = PathVisit.owner b := by
  obtain ⟨_,run|run⟩ := run
  · exact ⟨((Pass.step _).exprAt _ _).progress (b := true) run,PathVisit.exprOwner run⟩
  exact ⟨((Pass.step _).exprInnerAt _ _).progress (b := true) run,
    PathVisit.inactiveOwner fun {_} off h =>
      ((Slots.step _).exprInnerAt _ _ (Or.inr (fun on => (off on).elim)) h run).1⟩

namespace StatementSlot

variable {x : Expr}

/-- Keep the original endpoints. A right operand can finish at
exprInnerAt, so it need not have a post-coercion exprAt result. -/
def Replayed (c : ScanCx) (x : Expr) : Prop :=
  ∃ b u a z d i w w', ValueRun d b x w u ∧ ValueRun i a x w' z ∧
    Index.Good (Index.extent b) w ∧ Index.Good (Index.extent a) w' ∧ ReplayRegion c b u a z x

/-- Resolution does not read the type slot. In ordinary mode the
second visit supplies non-overlap. In specialized mode use the owner
of the replay even if its result type clashed. -/
theorem Replayed.resolution {x} (twice : Replayed c x) : ResolutionRoot c x := by
  obtain ⟨b,u,a,z,_,_,_,_,one,two,_,_,reg⟩ := twice
  obtain ⟨post,eq⟩ := two.progressOwner
  obtain ⟨within,flags⟩ := Prod.mk.inj eq
  refine ⟨_,_,_,_,two,reg.home,reg.tables,?_,fun h => within.trans (reg.owner (flags.symm.trans h)),?_⟩
  · -- An inactive first pass would make the protection obligation
    -- vacuous, while preservation still requires an active recording.
    by_cases active : b.record = true
    · exact post.record.trans (reg.sameFlag.symm.trans active)
    exact (reg.keep (y := x) (t := z) ⟨.refl _,fun n => Slots.costRoot n x,
      fun _ on => False.elim (active on)⟩).active
  intro ordinary
  have clean : ¬ Clash z x.sp := fun h => Bool.noConfusion (ordinary.symm.trans h.1)
  exact (reg.keep (.atValue one two clean)).noShadow ordinary

theorem TwiceAt.replayed (twice : TwiceAt c x w w') : Replayed c x := by
  obtain ⟨_,_,_,_,_,_,_,_,one,two,g,g',reg⟩ := twice
  obtain ⟨_,first⟩ := ValueRun.full one
  obtain ⟨_,second⟩ := ValueRun.full two
  exact ⟨_,_,_,_,_,_,_,_,first,second,g,g',reg⟩

theorem ReplayRegion.atValue (reg : ReplayRegion c b u a z x)
    (first : ValueRun i b x w u) (second : ValueRun j a x w' z) :
    SiteLimit c x.sp 64 .siteConflict ∨ (Saved c z x.sp ∧ CheckedValue c x) := by
  by_cases clash : Clash z x.sp
  · obtain ⟨progress,owner⟩ := second.progressOwner
    exact .inl (.instanceClash (clash.later progress.cur owner reg.home reg.owner reg.tables))
  have saved := reg.keep (.atValue first second clash)
  exact .inr ⟨saved,second.checkedValue saved⟩

/-- In ordinary mode, a resolution present after the first pass is
still present after the second. Thus the final no-shadow evidence
applies separately to both writes. -/
theorem ReplayRegion.path (reg : ReplayRegion c b u a z (.mk kind sp))
    (form : PathVisit.Form kind pos)
    (first : ValueRun i b (.mk kind sp) w u) (second : ValueRun j a (.mk kind sp) w' z)
    (saved : Saved c z sp) (clear : resolutionClash c pos = false) :
    ∃ name, (∀ k, name ≠ Res.fn k) ∧ PathVisit.Present c.st name ∧
      PathVisit.Note c pos b u name ∧ PathVisit.Note c pos a z name ∧
      resolved c pos = some name := by
  obtain ⟨one,oneOwner⟩ := first.progressOwner
  obtain ⟨two,twoOwner⟩ := second.progressOwner
  have middle := reg.between.trans two.during
  have later := middle.trans reg.tables
  have active := one.record.trans (reg.sameFlag.trans (two.record.symm.trans saved.active))
  obtain ⟨within,flags⟩ := Prod.mk.inj (oneOwner.trans (reg.sameOwner.trans twoOwner.symm))
  obtain ⟨_,_,_,prior⟩ := form.note first (reg.sameUnit.trans reg.home) later active
    (fun on => within.trans (saved.stable.1 (flags.symm.trans on)).1)
    (fun off => (saved.noShadow (flags.symm.trans off)).earlier middle.resolutions)
  obtain ⟨_,value,present,last⟩ := form.note second reg.home reg.tables saved.active
    (fun on => (saved.stable.1 on).1) saved.noShadow
  have hit := last.selected reg.tables clear
  cases Option.some.inj ((prior.selected later clear).symm.trans hit)
  exact ⟨_,value,present,prior,last,hit⟩

theorem Replayed.pathRemaining {loc} (twice : Replayed c (.mk kind sp))
    (form : PathVisit.Form kind pos) (hc : Check.checkModel g m true = .ok c.st)
    (failed : visit (i+1) c n (.value (.mk kind sp)) = .error err)
    (missing : err.kind = .missingRecord)
    (bad : PathVisit.Issue c (valueBudget c n sp) sp pos loc .missingRecord) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,first,second,_,_,reg⟩ := twice
  rcases reg.atValue first second with clash | ⟨saved,checked⟩
  · rcases valueFailure hc failed with ⟨_,_,tag,_⟩ | good
    · rw [missing] at tag; contradiction
    exact clash.rejects good.clean
  obtain ⟨_,value,present,_,_,read⟩ := reg.path form first second saved (form.noClash hc failed missing)
  exact bad.impossible hc value present read checked.recorded

/-- A missing recording cannot end at a path. Its only recursive child
is a constant assignment in its value unit with the caller's key. -/
theorem Replayed.pathChild {idx q} {hist : History g m c.st} {rs : BodyLimits.RequestRoots c.st}
    (twice : Replayed c (.mk kind sp)) (form : PathVisit.Form kind pos)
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
