import Pipeline.Surface.Tr.Whole.Records.BodyBoundWalk

/-! F0019, #440. Recover the syntax tables at each constant pass and
at model entry. A constant's value can run in a different unit from
its declaration, including inside a model or an imported given. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open NamedDispatch.HeaderName

variable {g : Graph} {m : String} {st s t : St} {hist : History g m st}
  {err : BodyLimits.Problem} {p : Phases hist} {rs : BodyLimits.RequestRoots st}
  {key : String} {value : Check.BoundPayload}

theorem constantStart (p : Phases hist)
    (run : ConstantRows.headers.run (BodyEntry.recordingStart st) = .ok ((),s)) : Ready st s := by
  unfold ConstantRows.headers at run
  obtain ⟨⟨⟩,a,types,rest⟩ := bindRun run
  obtain ⟨⟨⟩,b,consts,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,c,givens,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,z,defs,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,e,calls,rest⟩ := bindRun rest
  obtain ⟨_,_,derived,specs⟩ := bindRun rest
  have front : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),z) := by
    unfold Index.beforeHeaders
    rw [StateT.run_bind,types,okBind,StateT.run_bind,consts,okBind,
      StateT.run_bind,givens,okBind,defs]
  have post : Pass.Progress true e s :=
    (Pass.Safe.declareDerived.progress derived).trans (Pass.Safe.declareSpecs.progress specs)
  exact (headerStart p front calls).after ((Pass.declare calls).after post)

theorem constant (model : ModelWrite p err) (selected : BodyLimits.roots st = .ok rs)
    (outside : OutsideDispatch hist err)
    (start : ConstantRows.headers.run (BodyEntry.recordingStart st) = .ok ((),s))
    (types : ConstantRows.Visits ConstantRows.checkType s s.constOrder t)
    (write : ConstantAt ConstantRows.checkType s t s.constOrder key value ∨
      ConstantAt ConstantRows.checkValue t p.declared s.constOrder key value) :
    OutsideName err value.2.1 value.1 := by
  rcases write with first | second
  · obtain ⟨_,k,_,y,z,_,prefixChecks,run,_,hit⟩ := first
    have ready := (constantStart p start).after (prefixChecks.progress ConstantRows.typeSafe).stage
    have frame := (ready.inputs model selected outside).start hit.absent
    unfold ConstantRows.checkType at run
    obtain ⟨_,_,unit,done⟩ := bindRun run
    cases done
    obtain ⟨out,check,rfl⟩ := Pass.inUnitEffect unit
    exact Frame.payload (Safe.constTy _ _ (frame.switch _) check).1 hit.present
  obtain ⟨k,row,x,found,val,_,_,v,hit⟩ := assignment p start types second
  have prefixChecks := (v.types.progress ConstantRows.typeSafe).trans
    (v.prefixChecks.progress ConstantRows.valueSafe)
  have ready := (constantStart p v.setup).after prefixChecks.stage
  have input := ready.inputs model selected outside
  have entry : Inputs (ordinaryName err.unit err.span) (ConstantRows.entering v.before row) :=
    ⟨input.names,input.consts,input.structs,input.types,input.impls,input.builtin⟩
  exact entry.expression (outside.assignment found val) v.run hit

theorem modelStart (p : Phases hist) : Ready st p.defined := by
  have later := (Lookup.schedule p).2.1.trans (Lookup.schedule p).2.2
  have env := ((Pass.model p).trail.trans (Pass.logs p).2.1).env
  have idx := (BodyExpr.Registry.firstDrain p (BodyExpr.Registry.registered p)).1
  refine ⟨⟨later.names,later.generic,env.generic⟩,later.constants,later.units.symm,?_⟩
  exact indexedLocated idx later.units.symm

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
