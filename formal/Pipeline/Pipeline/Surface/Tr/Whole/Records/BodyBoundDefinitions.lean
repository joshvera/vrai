import Pipeline.Surface.Tr.Whole.Records.BodyBoundSchedule

/-! F0019, #440. During definition filling, only fields, constructor
payloads and aliases can create a new bound. Use file membership at
the actual iteration, before any callable has been registered. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open NamedDispatch.HeaderName

variable {g : Graph} {m : String} {st s t : St} {hist : History g m st}
  {err : BodyLimits.Problem} {p : Phases hist} {rs : BodyLimits.RequestRoots st}
  {key : String} {value : Check.BoundPayload}

variable {ρ : SlotRole} {n : FocusFor ρ}

theorem Safe.fields a (_a : Good n a) : Safe key n (Check.fields a) := by
  unfold Check.fields
  bound_flow

theorem Safe.setKind a b : Safe key n (Check.setKind a b) := by
  unfold Check.setKind
  bound_flow

set_option maxHeartbeats 3000000 in
theorem definitions (units : s.units = st.units)
    (fields : ∀ {i} {a : StructItem}, i < st.units.size → Item.struct a ∈ st.units[i]!.file.items →
      Good (n.home i) a.fields)
    (types : ∀ {i} {a : TypeItem}, i < st.units.size → Item.type a ∈ st.units[i]!.file.items →
      Good (n.home i) a)
    (entry : Frame key n s) (run : Check.defineTypes.run s = .ok ((),t)) :
    Frame key n t := by
  unfold Check.defineTypes at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,_,loop,last⟩ := bindRun run
  cases last
  clear run
  rw [units] at loop
  refine (BodyExpr.Registry.members (P := fun a => a.units = st.units ∧ Frame key n a)
    ?_ ⟨units,entry⟩ loop).2
  intro i inside acc a pre r z one
  obtain ⟨⟨⟩,_,body,last⟩ := bindRun one
  cases last
  obtain ⟨y,inner,rfl⟩ := Pass.inUnitEffect body
  obtain ⟨_,_,read,items⟩ := bindRun inner
  cases read
  obtain ⟨⟨⟩,_,rows,done⟩ := bindRun items
  cases done
  clear one loop inner body items
  suffices h : y.units = st.units ∧ Frame key (n.home i) y from
    ⟨h.1,⟨⟨h.2.names,h.2.consts,h.2.structs,h.2.types,h.2.impls,h.2.builtin⟩,
      pre.2.home,h.2.stored⟩⟩
  refine BodyExpr.Registry.members (P := fun w => w.units = st.units ∧ Frame key (n.home i) w)
    ?_ (s := {a with cur := i}) ⟨pre.1,pre.2.switch i⟩ rows
  intro item mem acc w prior v q hit
  have eff : Pass.Progress false w q := by
    refine (show ∀ p, Pass.From false p _ from ?_) w (.refl _) hit
    checker_effect
  refine ⟨(congrArg BodyLimits.Cache.Source.units eff.input).trans prior.1,?_⟩
  change item ∈ a.units[i]!.file.items at mem
  rw [pre.1] at mem
  have lt := List.mem_range.mp inside
  cases item <;> dsimp only at hit
  all_goals try cases hit; exact prior.2
  case struct =>
    have good := fields lt mem
    refine ((show Safe key (n.home i) _ from ?_) prior.2 hit).1
    bound_flow
  case type =>
    rename_i t
    have good : Good (n.home i) t := types lt mem
    refine ((show Safe key (n.home i) _ from ?_) prior.2 hit).1
    bound_flow

theorem definitionStart {a b c} (p : Phases hist)
    (types : Check.declareTypes.run (BodyEntry.recordingStart st) = .ok ((),a))
    (consts : (Check.declareConsts false).run a = .ok ((),b))
    (givens : Check.checkGivens.run b = .ok ((),c))
    (defs : Check.defineTypes.run c = .ok ((),s)) : Ready st c := by
  have front : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s) := by
    unfold Index.beforeHeaders
    rw [StateT.run_bind,types,okBind,StateT.run_bind,consts,okBind,
      StateT.run_bind,givens,okBind,defs]
  have setup := p.setup
  rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)] at setup
  unfold declarations at setup
  rw [StateT.run_bind,types,okBind,StateT.run_bind,consts,okBind,
    StateT.run_bind,givens,okBind,StateT.run_bind,defs,okBind] at setup
  obtain ⟨⟨⟩,_,calls,_⟩ := bindRun setup
  have ready := headerStart p front calls
  obtain ⟨names,ts,ss⟩ := definitionTables defs
  have progress := Pass.Safe.defineTypes _ (.refl _) defs
  have init := Pass.Safe.declareTypes _ (.refl _) types
  have loc : Pass.Located (BodyEntry.recordingStart st) := by
    simp [Pass.Located,BodyEntry.recordingStart]
  refine ⟨⟨ready.names.trans names,ready.types.trans ts,ready.structs.trans ss⟩,
    ready.consts.trans progress.constants,?_,?_⟩
  · exact (congrArg BodyLimits.Cache.Source.units progress.input).symm.trans ready.units
  · exact (Pass.Safe.checkGivens.progress (b := true) givens).located
      ((Pass.installConstants consts).2.2.1 (init.located loc))

theorem defined (model : ModelWrite p err) (selected : BodyLimits.roots st = .ok rs)
    (outside : OutsideDispatch hist err) (ready : Ready st s)
    (run : Check.defineTypes.run s = .ok ((),t)) (hit : Inserted key value s t) :
    OutsideName err value.2.1 value.1 := by
  have entry := (ready.inputs model selected outside).start hit.absent
  refine Frame.payload (definitions ready.units ?_ ?_ entry run) hit.present
  · exact fun lt mem _ h => outside.declaration (.field lt mem h)
  · exact fun lt mem => datatype outside lt mem

/-- If the endpoint spends a name with an unsigned reference in the
model, lowering itself was the first writer. The assignment pass
above also excludes values supplied in the model itself. -/
theorem inModel (model : ModelWrite p err) (selected : BodyLimits.roots st = .ok rs)
    (outside : OutsideDispatch hist err) (src : Source p key value)
    (used : ¬ OutsideName err value.2.1 value.1) :
    Inserted key value p.defined p.lowered := by
  cases src with
  | types types consts givens defs _ hit =>
    exact (used (defined model selected outside
      (definitionStart p types consts givens defs) defs hit)).elim
  | header front calls hit => exact (used (registered model selected outside front calls hit)).elim
  | constant start _ types _ hit => exact (used (constant model selected outside start types hit)).elim
  | job mem hit _ => exact (used (visit model selected outside mem hit)).elim
  | model hit => exact hit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory BodyHistory.Slots BodyLimits.Occurrence

/-- Both writes occur in the same model pass, with the same unit
and complete resolution span. The first write need not be the last
reader of the endpoint. -/
theorem BoundDispatch.lowering {g m st err} {rs : BodyLimits.RequestRoots st}
    (miss : BoundDispatch g m st err) (selected : BodyLimits.roots st = .ok rs) :
    ∃ (w : History g m st) (p : Phases w), ∃ key e adj,
      ModelWrite p err ∧ OutsideDispatch w err ∧
      BoundOrigin.Inserted key (e,err.unit,adj) p.defined p.lowered ∧
      ∀ d, ByRole.Cost err.span (visit d (.expr e)) 1 .resolution := by
  obtain ⟨w,p,key,e,adj,model,outside,_,src,paid⟩ := miss.source selected
  exact ⟨w,p,key,e,adj,model,outside,BoundOrigin.Flow.inModel model selected outside src
    (BoundOrigin.chargedName (err := err) paid),paid⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
