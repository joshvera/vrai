import Pipeline.Surface.Tr.Whole.Records.BodyBoundInputs

/-! F0019, #440. A metadata pass may append implementations between
two ordinary signatures. Check the actual registry at each cut, even
when a later instantiation will share the same endpoint key. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open NamedDispatch.HeaderName

variable {g : Graph} {m : String} {st s t : St} {hist : History g m st}
  {err : BodyLimits.Problem} {p : Phases hist} {rs : BodyLimits.RequestRoots st}
  {key : String} {value : Check.BoundPayload}

structure Ready (st s : St) : Prop extends TypeScope st s where
  consts : st.consts = s.consts
  units : s.units = st.units
  impls : Pass.Located s

theorem Ready.after {js} (h : Ready st s) (stage : Pass.Stage s t js) : Ready st t :=
  ⟨⟨h.names.trans stage.tables.names.symm,h.types.trans stage.tables.generic.symm,
    h.structs.trans stage.trail.env.generic.symm⟩,
    h.consts.trans (congrArg Prod.fst stage.plan).symm,stage.tables.units.trans h.units,
    stage.located h.impls⟩

theorem Ready.inputs (ready : Ready st s) (model : ModelWrite p err)
    (selected : BodyLimits.roots st = .ok rs) (outside : OutsideDispatch hist err) :
    Inputs (ordinaryName err.unit err.span) s :=
  Flow.inputs model selected outside ready.toTypeScope ready.consts ready.units ready.impls

theorem walk (model : ModelWrite p err) (selected : BodyLimits.roots st = .ok rs)
    (outside : OutsideDispatch hist err) (steps : Pass.LocatedWalk s t)
    (ready : Ready st s)
    (entry : Frame key ((ordinaryName err.unit err.span).home s.cur) s) :
    Ready st t ∧ Frame key ((ordinaryName err.unit err.span).home t.cur) t := by
  induction steps with
  | @metadata a b same keep =>
    have late := keep ready.impls
    unfold Pass.HeaderMeta at same
    have tables : Ready st b := by
      refine ⟨?_,?_,?_,late⟩
      · rw [same]; exact ⟨ready.names,ready.types,ready.structs⟩
      · rw [same]; exact ready.consts
      · rw [same]; exact ready.units
    have data := tables.inputs model selected outside
    refine ⟨tables,⟨⟨data.names,data.consts,data.structs,data.types,data.impls,data.builtin⟩,rfl,?_⟩⟩
    intro e u adj found
    rw [same] at found
    exact entry.stored _ _ _ found
  | append _ _ left right =>
    obtain ⟨mid,frame⟩ := left ready entry
    exact right mid frame
  | @one a b j reg =>
    have facts : a.cur = j.1 ∧ Pass.Valid a j ∧ Pass.Stage a b [j] := by
      cases reg with
      | install unit valid _ _ _ _ stage => exact ⟨unit,valid,stage⟩
    obtain ⟨unit,valid,stage⟩ := facts
    have lt := List.mem_range.mp valid.1
    have src : j.2.2.2 ∈ sourceFns a j.1 :=
      (fromFile a j.1).subset (List.mem_map.mpr ⟨j.2,valid.2,rfl⟩)
    unfold sourceFns at src
    rw [ready.units] at lt src
    have good := functionsAway model selected lt src
    rw [← unit] at good
    refine ⟨ready.after stage,?_⟩
    rw [stage.cur]
    exact entry.registration good reg

theorem headerStart (p : Phases hist)
    (front : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s))
    (calls : Check.declareCallables.run s = .ok ((),t)) : Ready st s := by
  obtain ⟨a,b,c,types,consts,givens,_,_,_,defs⟩ := Prefix.before front
  have setup := p.setup
  rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)] at setup
  unfold declarations at setup
  rw [StateT.run_bind,types,okBind,StateT.run_bind,consts,okBind,
    StateT.run_bind,givens,okBind,StateT.run_bind,defs,okBind,StateT.run_bind,calls,okBind] at setup
  obtain ⟨_,_,derived,rest⟩ := bindRun setup
  obtain ⟨_,_,specs,finish⟩ := bindRun rest
  have post : Pass.Progress true t p.declared :=
    ((Pass.Safe.declareDerived.progress derived).trans (Pass.Safe.declareSpecs.progress specs)).trans
      (Pass.Safe.defineConsts.progress finish)
  have total := (Pass.declare calls).after post
  have env := total.trail.env.trans
    ((Pass.direct p.calls).effect.toEffect.env.trans (Pass.logs p).1.env)
  have later := (Pass.intervals p).total
  have tables := total.tables.trans later.toTables
  have loc : Pass.Located (BodyEntry.recordingStart st) := by
    simp [Pass.Located,BodyEntry.recordingStart]
  have init := Pass.Safe.declareTypes _ (.refl _) types
  have defsOk := (Pass.Safe.checkGivens.progress givens).trans (Pass.Safe.defineTypes _ (.refl _) defs)
  exact ⟨⟨env.names,tables.generic,env.generic⟩,later.constants.trans (congrArg Prod.fst total.plan),
    tables.units.symm,defsOk.located ((Pass.installConstants consts).2.2.1 (init.located loc))⟩

theorem registered (model : ModelWrite p err) (selected : BodyLimits.roots st = .ok rs)
    (outside : OutsideDispatch hist err)
    (front : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s))
    (calls : Check.declareCallables.run s = .ok ((),t)) (hit : Registered s t st key value) :
    OutsideName err value.2.1 value.1 := by
  have ready := headerStart p front calls
  obtain ⟨absent,present,_⟩ := hit.interval
  obtain ⟨_,last⟩ := walk model selected outside (Pass.locatedWalk calls).2 ready
    ((ready.inputs model selected outside).start absent)
  exact last.payload present

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
