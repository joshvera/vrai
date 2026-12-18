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

open _root_.Surface.Check (St)
open BodyLimits.Failure (resolutionClash)
open BodyStmt.Calls (CallSite)

/-- Use only the resolution and callable tables at the exit. Later
declarations can still extend the constant and constructor tables. -/
def EndpointCallValue (c : ScanCx) (e : Expr) : Prop :=
  ∃ d b w z, ValueRun d b e w z ∧ b.cur = c.unit ∧ Pass.ResFrame z c.st ∧
    Pass.CallFrame z c.st ∧ z.record = true ∧
    ((z.inMono || z.synthetic) = true → z.within = some c.key) ∧
    ((z.inMono || z.synthetic) = false → c.key = "")

theorem EndpointRegion.callValue {d b z w} (reg : EndpointRegion c b z)
    (run : ValueRun d b x w z) (calls : Pass.CallFrame z c.st) : EndpointCallValue c x := by
  obtain ⟨post,mode⟩ := run.progressOwner
  obtain ⟨key,on⟩ := Prod.mk.inj mode
  exact ⟨_,_,_,_,run,reg.home,reg.later.resolutions,calls,post.record.trans reg.active,
    fun h => key.trans (reg.owner (on.symm.trans h)),fun h => reg.ordinary (on.symm.trans h)⟩

variable {g : Graph} {m : String} {rs : BodyLimits.RequestRoots c.st}

/-- The callable read is independent of the final resolution lookup.
Only the latter consults the recording mode or the conflict flag. -/
theorem predicateSignature {d b w z id rest loc}
    (pred : Check.pathText p = "enabled" ∨ Check.pathText p = "steps_to")
    (run : ValueRun d b (.mk (.call (.mk (.path p) loc) (.mk id x :: rest)) s) w z)
    (calls : Pass.CallFrame z c.st)
    (history : History g m c.st) (selected : BodyLimits.roots c.st = .ok rs) :
    ∃ sp recv args key ps t, CallSite x sp recv args ∧
      c.st.callables.get? key = some (.action ps t) ∧
      (b.cur = c.unit → Pass.ResFrame z c.st → z.record = true →
        ((z.inMono || z.synthetic) = true → z.within = some c.key) →
        ((z.inMono || z.synthetic) = false → c.key = "") →
        resolutionClash c sp = false → BodyLimits.resolved c sp = some (.fn key)) ∧
      ∃ i q, At history i q ∧ q.key = key ∧
        Declaration c.st key q.item q.start.cur ⟨ps,true,t⟩ := by
  obtain ⟨_,_,_,_,_,_,_,site,sig,link,read⟩ := probeRead pred run
  have saved := link.toCallFrame.trans calls
  refine ⟨_,_,_,_,_,_,site,saved.read (Pass.unique
    (BodyLimits.roots_distinctDeclarations selected)).order sig,?_,
    saved.committed history selected sig rfl⟩
  intro unit res active owner ordinary
  apply read unit res active owner
  intro off pos _
  rw [ordinary off]
  exact (Slots.emptyKey history pos.1 ⟨pos.2.1,pos.2.2⟩).2.owner pos

/-- Follow the signature and resolution of the same action through
the target check, the predicate's own type writes and the first
writer's suffix. The final declaration belongs to a completed job. -/
theorem endpointAction (origin : OriginFrom (EndpointCallValue c) x)
    (history : History g m c.st) (selected : BodyLimits.roots c.st = .ok rs) :
    ∃ sp recv args key ps t, CallSite x sp recv args ∧
      c.st.callables.get? key = some (.action ps t) ∧
      (resolutionClash c sp = false → BodyLimits.resolved c sp = some (.fn key)) ∧
      ∃ i q, At history i q ∧ q.key = key ∧
        Declaration c.st key q.item q.start.cur ⟨ps,true,t⟩ := by
  obtain ⟨_,_,_,_,_,pred,_,_,_,_,run,unit,res,calls,active,owner,ordinary⟩ := origin
  obtain ⟨_,_,_,_,_,_,site,sig,read,job⟩ := predicateSignature (c := c) pred run calls history selected
  exact ⟨_,_,_,_,_,_,site,sig,read unit res active owner ordinary,job⟩

/-- A probe cannot take the scanner's missing-key value fallback.
Its inputs stay in the endpoint and its body enters a selected action. -/
theorem EndpointValue.predicatePath {kind i n j leaf err}
    (seen : EndpointValue c (.mk kind s)) (calls : EndpointCallValue c (.mk kind s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (form : ActionPredicate.Form kind)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf) (gap : Frontier err j leaf) :
    (∃ k f e, k < i ∧ EndpointValue c e ∧ ChildPath k (.job c f (.value e)) j leaf) ∨
      ∃ k child, k < i ∧ StatementSlot.BlockTarget c.st child ∧ ChildPath k child j leaf := by
  cases form with
  | predicate name =>
    obtain ⟨_,_,_,lt,step⟩ := routeFrom name calls seen.enabled seen.stepsTo path gap
    rcases step with ⟨origin,probe,tail⟩ | ⟨hit,tail⟩
    · have ⟨_,_,_,_,run,_⟩ := probe
      obtain ⟨_,_,_,rfl,rfl,edge,rest⟩ := dispatchOf run tail gap
      have smaller := Nat.lt_of_succ_lt lt
      rcases followInputs (P := EndpointValue c) (fun form => probe.inputs form) edge rest gap with
        ⟨miss,_⟩ | ⟨_,_,val,more⟩ | ⟨_,_,_,target,more⟩
      · obtain ⟨history⟩ := checkedHistory hc
        obtain ⟨_,_,_,_,_,_,site,sig,read,_⟩ := endpointAction origin history selected
        exact (noFallbackOfAction site sig read miss).elim
      · exact .inl ⟨_,_,_,smaller,val,more⟩
      exact .inr ⟨_,_,smaller,.body target,more⟩
    exact .inl ⟨_,_,_,lt,hit,tail⟩

namespace Conditions

private theorem loopPass (d : Nat) (rows : Array Row) (is : List Nat) (acc : Acc) :
    Pass.Safe (loop d rows is acc) := by
  have _ih := Pass.step d
  unfold loop
  checker_effect

/-- An expected type disables sibling inference, so the first guard
follows the context probe, even with more flattened alternatives. -/
theorem firstGuard {b z : St} {d v test yes no pos ty}
    (run : (Check.exprAt d (.mk (.if_ test yes (some no)) pos) (some ty)).run b = .ok (v,z)) :
    ∃ n r a, Pass.Progress true b r ∧ ValueRun n r test (some .bool) a ∧ Pass.Progress true a z := by
  obtain ⟨d,seen⟩ := ValueRun.full run
  obtain ⟨_,_,body,_⟩ := seen.body
  have later := (seen.afterBody body).1
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    cases d with
    | zero => rw [Check.ifExprAt] at body; contradiction
    | succ d =>
      obtain ⟨rows,sites,last,chain,check⟩ := checked body
      have head : ∃ tail, rows.toList = (test,yes) :: tail := by
        generalize rows.toList = xs at chain
        generalize pos :: sites.toList = locs at chain
        cases chain with
        | last bad => exact False.elim (bad _ _ _ rfl)
        | more => exact ⟨_,rfl⟩
      obtain ⟨tail,eq⟩ := head
      have size : rows.size = tail.length + 1 := by rw [← Array.length_toList,eq]; rfl
      have row : rows[0]! = (test,yes) := by
        have h := congrArg (fun xs => xs[0]?) eq
        simpa [show 0 < rows.size by omega] using h
      unfold Conditions.check at check
      obtain ⟨_,_,context,check⟩ := bindRun check
      simp only [Option.isNone_some,Bool.false_and,Bool.false_eq_true,↓reduceIte] at check
      unfold complete at check
      obtain ⟨out,_,branches,rest⟩ := bindRun check
      obtain ⟨_,_,finish,closing⟩ := bindRun rest
      have lastSteps := (((Pass.step d).exprAt _ _).progress (b := true) finish).trans
        (closePass.progress closing)
      unfold loop at branches
      rw [size,List.range_eq_range',List.range'_succ,List.forIn_cons] at branches
      obtain ⟨_,_,one,others⟩ := bindRun branches
      obtain ⟨_,_,guard,arm⟩ := bindRun one
      rw [row] at guard
      obtain ⟨_,hit⟩ := ValueRun.full guard
      refine ⟨_,_,_,(Pass.Safe.needsContext _).progress context,hit,Pass.Progress.trans ?_ (lastSteps.trans later)⟩
      split at arm
      · obtain ⟨_,_,branch,done⟩ := bindRun arm
        have progress := ((Pass.step d).blockAt _ _).progress (b := true) branch
        split at done <;> cases done <;>
          exact progress.trans ((loopPass d rows _ _).progress others)
      cases arm
      exact (loopPass d rows _ _).progress others

end Conditions

/-- Recover the first guard's action from the stored endpoint alone.
The later use of a shared key need not have the first writer's scope. -/
theorem guardSignature {st key u adj yes no pos id rest loc}
    (hc : Check.checkModel g m true = .ok st)
    {roots : BodyLimits.RequestRoots st} (selected : BodyLimits.roots st = .ok roots)
    (stored : st.boundExprs.get? key = some (.mk (.if_
      (.mk (.call (.mk (.path p) loc) (.mk id x :: rest)) s) yes (some no)) pos,u,adj))
    (pred : Check.pathText p = "enabled" ∨ Check.pathText p = "steps_to") :
    ∃ sp recv args k ps t, CallSite x sp recv args ∧
      st.callables.get? k = some (.action ps t) ∧
      ∃ w : History g m st, ∃ index q, At w index q ∧ q.key = k ∧
        Declaration st k q.item q.start.cur ⟨ps,true,t⟩ := by
  obtain ⟨_,_,_,_,_,run,_,_,_,_,_,calls⟩ :=
    endpointCallSnapshot hc selected stored (by intro _ _ h; cases h)
  obtain ⟨_,_,_,_,guard,suffix⟩ := Conditions.firstGuard run
  obtain ⟨history⟩ := checkedHistory hc
  obtain ⟨_,_,_,_,_,_,site,sig,_,job⟩ :=
    predicateSignature (c := endpoint (BodyLimits.stateScope st u) key u) pred guard
      (suffix.toEffect.calls.trans calls) history selected
  exact ⟨_,_,_,_,_,_,site,sig,history,job⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
