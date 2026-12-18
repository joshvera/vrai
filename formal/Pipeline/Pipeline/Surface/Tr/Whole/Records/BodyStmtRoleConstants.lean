import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleRegistration

/-! F0019, #440. The two committed constant loops have different
units. Types use the declaration unit, values use the assignment unit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Registration
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame
open BodyLayout.ConstantRows

variable {c : Cx} {sp : Span} {s t : St} {ks : List String}
  {g : Graph} {m : String} {w : History g m c.st}

theorem Runs.suppliedLocated {ph : Phases w} (r : Runs w.source ph.declared) :
    Pass.Located r.supplied := by
  have start : Pass.Located w.source := by
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    simp [Pass.Located,BodyEntry.recordingStart]
  have named := (Pass.Safe.declareTypes _ (.refl _) r.names).located start
  exact (Pass.Safe.checkGivens.progress (b := true) r.givens).located
    ((Pass.installConstants r.constants).2.2.1 named)

private theorem ordinaryReady (mode : Mode.ofState s = (modelFocus c 0).mode) (back : Backed c s) :
    Ready c (modelFocus c 0) s := by
  refine ⟨Want.resumeSources (Tables.inactive _ ?_) mode,back⟩
  intro j live
  have bad : none = some c.key := live.2
  contradiction

theorem Runs.ready (ph : Phases w) (r : Runs w.source ph.declared)
    (init : State ((site c sp).home 0) w.source) :
    Ready c (modelFocus c 0) r.installed := by
  have defs := Pass.Safe.defineTypes _ (.refl _) r.types
  have after : Pass.Progress true r.registered r.installed :=
    (Pass.Safe.declareDerived.progress r.fields).trans (Pass.Safe.declareSpecs.progress r.specs)
  have located := ((Pass.declare r.calls).after after).located (defs.located r.suppliedLocated)
  apply ordinaryReady (r.headerState init).mode
  intro pos support
  exact transfer support ((Log.Safe.defineConsts.run r.values).tables.symm.trans
    ((Log.sequence ph).history w.completed).tables.symm) located

/-- Before the type-definition pass, specs are still empty. Names,
generics, and constants already have their installed lookup tables.
Impl rows are justified by their own source locations. -/
theorem Runs.beforeTypes (ph : Phases w) (r : Runs w.source ph.declared)
    (init : State ((site c sp).home 0) w.source) :
    Ready c (modelFocus c 0) r.supplied := by
  have named := (typeHeaders init r.names).1
  have assigned := (constHeaders named r.constants).1
  apply ordinaryReady (givenHeaders assigned r.givens).1.mode
  intro pos support
  have src := (r.ready ph init).2 pos support
  have after : Pass.Progress true r.registered r.installed :=
    (Pass.Safe.declareDerived.progress r.fields).trans (Pass.Safe.declareSpecs.progress r.specs)
  have frame := (Pass.declare r.calls).after after
  have stable := frame.trail.env
  have files : Files (site c pos) r.defined.units := by rw [← stable.units]; exact src.files
  have spec : r.supplied.specs = ∅ := by
    have a : r.named.specs = w.source.specs := congrArg Prod.snd (SameRoles.declareTypes rfl r.names)
    have b : r.assigned.specs = r.named.specs :=
      congrArg Prod.snd (SameRoles.declareConsts false rfl r.constants)
    rw [givenState rfl r.givens,b,a,recordingStartOfStable (w := w) (resolvedInputStability w)]
    rfl
  have eq := (Log.Safe.defineTypes.run r.types).tables
  simp only [Log.indexes,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at eq
  obtain ⟨⟨units,consts,names,structs,types,_,model,_⟩,_⟩ := eq
  rw [units] at files
  have located := r.suppliedLocated
  constructor
  · rw [← names,← stable.names]; exact src.names
  · rw [← consts,← show r.installed.consts = r.defined.consts from congrArg Prod.fst frame.plan]
    exact src.consts
  · rw [← structs,← stable.generic]; exact src.structs
  · rw [← types,← frame.tables.generic]; exact src.types
  · rintro key xs hit ⟨u,i⟩ mem
    exact (files u).1 (.impl i) (located.1 key xs hit u i mem).2
  · rintro ⟨u,i⟩ mem
    exact (files u).1 (.impl i) (located.2.1 u i mem).2
  · rw [← model,← show r.installed.model = r.defined.model from
      congrArg BodyLimits.Cache.Source.model stable.input]
    exact src.model
  · rw [spec]; exact Good.emptyTable
  · intro _ v _; cases v <;> exact True.intro
  · exact files

abbrev Keep (c : Cx) (sp : Span) :=
  Carries (policy c sp) (Ready c (modelFocus c 0))

theorem typeLoop (support : Tables (site c sp) c.st) (visits : BodyLayout.ConstantRows.Visits checkType s ks t) :
    Keep c sp s t := by
  induction visits with
  | nil => exact .refl _
  | @cons a key b _ _ one _ ih =>
    refine Carries.trans ?_ ih
    suffices SiteWalk c sp (modelFocus c 0) (checkType a key) from this one
    unfold checkType Check.constTy
    apply SiteWalk.bind
    · apply SiteWalk.inUnit
      rw [show checkDepth = (checkDepth-1)+1 from rfl]
      apply Alias.constantType support
      intro unit ty _ good
      exact (modelChecks support unit).ty (Nat.sub_le _ _) good
    intro _
    exact SiteWalk.ret _

theorem valueLoop (support : Tables (site c sp) c.st) (visits : BodyLayout.ConstantRows.Visits checkValue s ks t)
    (away : ∀ k ∈ ks, ∀ row x, t.consts.get? k = some row → row.value = some x →
      Good ((site c sp).home row.valueUnit) x) : Keep c sp s t := by
  induction visits with
  | nil => exact .refl _
  | @cons a key b _ _ one rest ih =>
    refine Carries.trans ?_ (ih (fun k mem => away k (.tail _ mem)))
    suffices SiteWalk c sp (modelFocus c 0) (checkValue a key) from this one
    unfold checkValue
    rw [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?,
      ← Std.HashMap.get?_eq_getElem?]
    cases found : a.consts.get? key with
    | none => exact SiteWalk.ret _
    | some row =>
      dsimp only [Option.get!_some]
      cases value : row.value with
      | none => exact SiteWalk.ret _
      | some x =>
        have same := ((valueSafe a key).progress (b := true) one).trans (rest.progress valueSafe)
        have good := away key (.head _) row x (same.constants.symm ▸ found) value
        apply SiteWalk.inUnit
        apply SiteWalk.bind (SiteWalk.withBody
          ((modelChecks support row.valueUnit).value (Nat.le_refl checkDepth) good _))
        intro _
        exact SiteWalk.ret _

theorem Runs.constantInterval (ph : Phases w) (r : Runs w.source ph.declared)
    (charge : BodyCharge c.st c.unit sp) (inj : BodyLimits.SpanInjective c.st)
    (support : Tables (site c sp) c.st) : Interval c sp r.installed ph.declared := by
  obtain ⟨mid,types,vals⟩ := passes r.values
  have away := fun k (_ : k ∈ r.installed.constOrder) row x
      (found : ph.declared.consts.get? k = some row) (value : row.value = some x) =>
    charge.assignment ph inj (by rw [(Pass.intervals ph).total.constants]; exact found) value
  exact ((Carries.trans (typeLoop support types) (valueLoop support vals away))
    (r.ready ph (sourceState w charge inj))).2

/-- Only the two header passes can still need a pattern interval. -/
def HeaderChecks (c : Cx) : Prop :=
  ∀ {sp g m} {w : History g m c.st} (ph : Phases w) (r : Runs w.source ph.declared),
    BodyCharge c.st c.unit sp → Tables (site c sp) c.st →
      Interval c sp r.supplied r.defined ∧ Interval c sp r.defined r.registered

theorem phases (inj : BodyLimits.SpanInjective c.st) (headers : HeaderChecks c) :
    PhaseInputs c := by
  apply Model.phaseInputsOfSetup
  apply setup inj
  intro sp g m w ph r charge support
  obtain ⟨types,calls⟩ := headers ph r charge support
  exact ⟨types,calls,r.constantInterval ph charge inj support⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Registration
