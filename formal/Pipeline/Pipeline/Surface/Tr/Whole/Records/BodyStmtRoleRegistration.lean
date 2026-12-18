import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleSetup

/-! F0019, #440. Pattern support through the declaration tables.
Use the slot checker for recursive type elaboration. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Registration
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory BodyHistory.Slots

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {k : FocusFor .pattern}

section
attribute [local instance] aliasAt settingAt

theorem typeHeaders : Slots.Safe (k.home 0) Check.declareTypes := by
  unfold Check.declareTypes Check.declareGeneric Check.pushType Check.declareTypeName
    Check.givenType Check.modelHasInductive
  checker_slots

attribute [local instance] Good.deferredValue in
theorem constHeaders : Slots.Safe (k.home 0) (Check.declareConsts false) := by
  unfold Check.declareConsts Check.givenConst Check.modelHasInductive
  checker_slots
end

theorem givenHeaders : Slots.Safe (k.home 0) Check.checkGivens := by
  intro s pre a t run
  exact ⟨givenState rfl run ▸ pre,trivial⟩

theorem typeBodies : Slots.Safe (k.home 0) Check.defineTypes := by
  unfold Check.defineTypes Check.fields Check.setKind
  checker_slots

attribute [local instance] Good.opaqueReturns in
theorem callHeaders : Slots.Safe (k.home 0) Check.declareCallables := by
  unfold Check.declareCallables Check.fnItems Check.monoImpl Check.builtinHead Check.callableKey
  checker_slots

theorem derivedHeaders : Slots.Safe (k.home 0) Check.declareDerived := by
  unfold Check.declareDerived Check.callableKey
  checker_slots

theorem specHeaders : Slots.Safe (k.home 0) Check.declareSpecs := by
  unfold Check.declareSpecs
  checker_slots

variable {c : Cx} {sp : Span} {g : Graph} {m : String} {w : History g m c.st}

/-- The boundaries are shared by the support and interval proofs. -/
structure Runs (s t : St) where
  named : St
  assigned : St
  supplied : St
  defined : St
  registered : St
  derived : St
  installed : St
  names : Check.declareTypes.run s = .ok ((),named)
  constants : (Check.declareConsts false).run named = .ok ((),assigned)
  givens : Check.checkGivens.run assigned = .ok ((),supplied)
  types : Check.defineTypes.run supplied = .ok ((),defined)
  calls : Check.declareCallables.run defined = .ok ((),registered)
  fields : Check.declareDerived.run registered = .ok ((),derived)
  specs : Check.declareSpecs.run derived = .ok ((),installed)
  values : Check.defineConsts.run installed = .ok ([],t)

theorem schedule (ph : Phases w) : Nonempty (Runs w.source ph.declared) := by
  have run := ph.setup
  unfold declarations at run
  obtain ⟨⟨⟩,_,a,h⟩ := bindRun run
  obtain ⟨⟨⟩,_,b,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,d,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,e,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,f,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,i,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,j,v⟩ := bindRun h
  exact ⟨⟨_,_,_,_,_,_,_,a,b,d,e,f,i,j,v⟩⟩

theorem sourceState (w : History g m c.st) (charge : BodyCharge c.st c.unit sp)
    (inj : BodyLimits.SpanInjective c.st) : State ((site c sp).home 0) w.source := by
  refine ⟨(charge.initial w inj).change,?_,?_,?_,?_⟩
  · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]; rfl
  · intro _ h; contradiction
  · intro _ h; contradiction
  · intro _ h; contradiction

theorem Runs.headerState {ph : Phases w} (r : Runs w.source ph.declared)
    (init : State ((site c sp).home 0) w.source) :
    State ((site c sp).home 0) r.installed := by
  have a := (typeHeaders init r.names).1
  have b := (constHeaders a r.constants).1
  have d := (givenHeaders b r.givens).1
  have e := (typeBodies d r.types).1
  have f := (callHeaders e r.calls).1
  have i := (derivedHeaders f r.fields).1
  exact (specHeaders i r.specs).1

theorem Runs.tables (ph : Phases w) (r : Runs w.source ph.declared)
    (init : State ((site c sp).home 0) w.source) :
    Tables (site c sp) ph.declared := by
  have j := r.headerState init
  have located : Pass.Located w.source := by
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    simp [Pass.Located,BodyEntry.recordingStart]
  exact transfer j.toTables.change (Log.Safe.defineConsts.run r.values).tables
    ((Pass.setupRun ph.setup).2.2.2.1 located)

/-- The remaining checks can visit matches in bounds and assigned
values. They must preserve the selected site even when another slot changes. -/
def Checks (c : Cx) : Prop :=
  ∀ {sp g m} {w : History g m c.st} (ph : Phases w) (r : Runs w.source ph.declared),
    BodyCharge c.st c.unit sp → Tables (site c sp) c.st →
      Interval c sp r.supplied r.defined ∧ Interval c sp r.defined r.registered ∧
      Interval c sp r.installed ph.declared

theorem setup (inj : BodyLimits.SpanInjective c.st) (checks : Checks c) :
    Model.Setup c := by
  intro sp g m w ph charge
  obtain ⟨r⟩ := schedule ph
  have decl := r.tables ph (sourceState w charge inj)
  obtain ⟨defs,calls,vals⟩ := checks ph r charge (finalTables ph decl)
  exact ⟨decl,(reserved r.names r.constants r.givens).seq (defs.seq
    (calls.seq ((installed r.fields r.specs).seq vals)))⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Registration
