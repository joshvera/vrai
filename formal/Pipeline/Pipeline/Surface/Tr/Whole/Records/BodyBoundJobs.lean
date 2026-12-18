import Pipeline.Surface.Tr.Whole.Records.BodyBoundVisits

/-! F0019, #440. A queued method can force a bound while resolving
its owner, before reaching a statement. Follow the actual entry
selected by the committed checker visit in both cases. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)


variable {ρ : SlotRole} {n : FocusFor ρ} {key : String} {s t : St}
  {v : Visit} {q : BodyHistory.Block}

theorem Frame.localState (h : Frame key n s) (j : Job) :
    Frame key (n.home (Slots.home j)) (j.localState s) := by
  cases j <;> exact ⟨⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin⟩,rfl,h.stored⟩

theorem Safe.callableKey a b c : Safe key n (Check.callableKey a b c) := by
  unfold Check.callableKey
  bound_flow

theorem Frame.block (entry : Frame key n v.before) (atBlock : blockAt v = some q) :
    Frame key (n.home (Slots.home v.job)) q.start := by
  unfold blockAt lookup at atBlock
  cases first : v.job.key.run (v.job.localState v.before) with
  | error => rw [first] at atBlock; contradiction
  | ok r =>
    obtain ⟨name,z⟩ := r
    rw [first,okBind] at atBlock
    dsimp only at atBlock
    have query : Safe key (n.home (Slots.home v.job)) v.job.key := by
      cases v.job <;> unfold Job.key <;> bound_flow
    have read := (query (entry.localState _) first).1
    cases found : signature (z.callables.get? name) with
    | none => rw [found] at atBlock; contradiction
    | some sig =>
      rw [found] at atBlock
      change (enter v.job name sig z).toOption = some q at atBlock
      cases enterRun : enter v.job name sig z with
      | error => rw [enterRun] at atBlock; contradiction
      | ok r =>
        rw [enterRun] at atBlock
        cases atBlock
        unfold enter at enterRun
        obtain ⟨⟨o,y⟩,owner,rest⟩ := bindResult enterRun
        obtain ⟨⟨args,u⟩,pars,last⟩ := bindResult rest
        cases parametersUnchanged pars
        cases last
        have resolve : Safe key (n.home (Slots.home v.job)) v.job.owner := by
          cases v.job <;> unfold Job.owner <;> bound_flow
        have before := (resolve read owner).1
        apply before.move <;> cases v.job <;> rfl

variable {err : BodyLimits.Problem} {value : Check.BoundPayload}
  {g : Graph} {m : String} {st : St} {hist : History g m st}

theorem Frame.payload {i} (h : Frame key ((ordinaryName err.unit err.span).home i) t)
    (found : t.boundExprs.get? key = some value) : OutsideName err value.2.1 value.1 :=
  h.stored _ _ _ found

theorem expression {d x want result}
    (entry : Frame key ((ordinaryName err.unit err.span).home s.cur) s)
    (clear : OutsideName err s.cur x) (run : (Check.exprAt d x want).run s = .ok (result,t))
    (hit : Inserted key value s t) : OutsideName err value.2.1 value.1 :=
  Frame.payload (((step d).exprAt _ _ clear entry run).1) hit.present

theorem jobSource (mem : v ∈ hist.visits) (outside : OutsideDispatch hist err)
    (entry : Frame key ((ordinaryName err.unit err.span).home v.before.cur) v.before)
    (site : JobSource v key value) : OutsideName err value.2.1 value.1 := by
  cases site with
  | owner shape run hit =>
    exact Frame.payload (Safe.namedType _ (entry.localState v.job) run).1 hit.present
  | body pos run hit =>
    have good := outside.body mem pos
    exact Frame.payload (Safe.checkBlock good (entry.block pos) run).1 hit.present

theorem Inputs.start (h : Inputs n s) (absent : s.boundExprs.get? key = none) :
    Frame key (n.home s.cur) s :=
  ⟨⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin⟩,rfl,
    fun _ _ _ found => nomatch absent.symm.trans found⟩

theorem Inputs.expression (h : Inputs (ordinaryName err.unit err.span) s)
    {d x want result} (clear : OutsideName err s.cur x)
    (run : (Check.exprAt d x want).run s = .ok (result,t))
    (hit : Inserted key value s t) : OutsideName err value.2.1 value.1 :=
  Flow.expression (h.start hit.absent) clear run hit

theorem Inputs.job (h : Inputs (ordinaryName err.unit err.span) v.before)
    (mem : v ∈ hist.visits) (outside : OutsideDispatch hist err)
    (hit : Inserted key value v.before v.after) : OutsideName err value.2.1 value.1 :=
  jobSource mem outside (h.start hit.absent) (BoundOrigin.job (hist.completed v mem) hit)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
