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

theorem Runs.ready (ph : Phases w) (r : Runs w.source ph.declared)
    (init : State ((site c sp).home 0) w.source) :
    Ready c (modelFocus c 0) r.installed := by
  have start : Pass.Located w.source := by
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    simp [Pass.Located,BodyEntry.recordingStart]
  have named := (Pass.Safe.declareTypes _ (.refl _) r.names).located start
  have assigned := (Pass.installConstants r.constants).2.2.1 named
  have defs := (Pass.Safe.checkGivens.progress r.givens).trans
    (Pass.Safe.defineTypes _ (.refl _) r.types)
  have after : Pass.Progress true r.registered r.installed :=
    (Pass.Safe.declareDerived.progress r.fields).trans (Pass.Safe.declareSpecs.progress r.specs)
  have located := ((Pass.declare r.calls).after after).located (defs.located assigned)
  refine ⟨Want.resumeSources (Tables.inactive _ ?_) (r.headerState init).mode,?_⟩
  · intro j live
    have bad : none = some c.key := live.2
    contradiction
  · intro pos support
    exact transfer support (((Log.Safe.defineConsts.run r.values).tables.symm).trans
      ((Log.sequence ph).history w.completed).tables.symm) located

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
