import Pipeline.Surface.Tr.FragmentPredicates

/-! # Experimental F0019 / #248, settings and typed model of the capture family -/

namespace Pipeline.Surface.Tr.Fragment
namespace Capture
open _root_.Surface _root_.Surface.Check Witness TypedTLA

/-- Deadlock is explicitly enabled in the expanded entries. The other
settings below are absent, so fairOf cannot discard a fairness request. -/
structure Settings (st : St) : Prop where
  assumptions : setting st "assumptions" = none
  fair : setting st "fairness" = none
  props : setting st "properties" = none
  rankings : setting st "rankings" = none
  inductiveInv : setting st "inductive" = none
  stepConstraints : setting st "step_constraints" = none
  stepProps : setting st "step_properties" = none
  terminal : setting st "terminal" = none
  deadlock : setting st "deadlock" = some (.mk (.bool true) ⟨475,479⟩)

theorem settings_of {st : St} (es : entriesIn st = .ok (expanded, 0)) : Settings st := by
  constructor <;> rw [setting, entriesOf, es] <;> rfl

theorem settings_run {st : St} (h : Settings st) :
    fairOf st .int 0 = [] ∧ deadlockOf st = .ok true ∧
    (refsFor st "assumptions").mapM (assumption st) = .ok [] ∧
    (refsFor st "step_constraints").mapM (stepPred st .int) = .ok [] ∧
    (refsFor st "step_properties").mapM (stepPred st .int) = .ok [] ∧
    (setting st "terminal").mapM (statePred st .int) = .ok none := by
  simp only [fairOf, deadlockOf, refsFor, h.fair, h.deadlock, h.assumptions, h.stepConstraints,
    h.stepProps, h.terminal]
  repeat constructor

def requested (src : Source) : Behavior :=
  ⟨0, src.layout.state, (src.init.decl, 0, "::".intercalate src.init.path),
    (src.next.decl, 0, "::".intercalate src.next.path)⟩

def target (next : Ta .empty (Pipeline.Model.selfTy .int) .int) : Pipeline.Model :=
  { init := .ret (.intLit 0), next := next.a, constraints := [.boolLit true],
    invs := [safeTerm.e], deadlock := true, cfg := elabCfg }

theorem model_of {st : St} {id : Nat} {src : Source}
    {next : Ta .empty (Pipeline.Model.selfTy .int) .int}
    (full : stateless st = false) (layout : stateOf st = .ok (.def_ id, .int))
    (behavior : behaviorOf st = .ok (requested src)) (h : Settings st)
    (first : stepActOf st .int (requested src).init (fun _ => none) false =
      .ok (Ta.ret (Tm.intLit 0)))
    (step : stepActOf st .int (requested src).next (Pipeline.Model.selfTy .int) true = .ok next)
    (noRange : typeOkOf st (.def_ id) .int 0 = .ok none)
    (c : (refsFor st "constraints").mapM (statePred st .int) = .ok [Tm.boolLit true])
    (i : (refsFor st "invariants").mapM (statePred st .int) = .ok [safeTerm]) :
    ∃ t, trModel st = .ok t ∧ t.S = .int ∧ t.M = target next := by
  obtain ⟨fair, deadlock, assumptions, sc, sp, terminal⟩ := settings_run h
  unfold refsFor at assumptions sc sp c i
  simp only [trModel, full, Bool.false_eq_true, ↓reduceIte, layout, behavior, Bind.bind,
    Except.bind, assumptions, first, step, i, c, sc, sp, terminal, deadlock]
  erw [noRange]
  refine ⟨_, rfl, rfl, ?_⟩
  dsimp only
  erw [fair]
  rfl

/-- All four source-selected bodies and the complete model value,
including defaults for every setting absent from the source. -/
def ModelResult (x : String) (src : Source) : Prop :=
  ∃ last id t next, Front.run (graph x) "demo" = .ok last ∧
    stateless last = false ∧ stateOf last = .ok (.def_ id, .int) ∧
    behaviorOf last = .ok (requested src) ∧ Settings last ∧
    typeOkOf last (.def_ id) .int 0 = .ok none ∧
    stepActOf last .int (requested src).init (fun _ => none) false = .ok (Ta.ret (Tm.intLit 0)) ∧
    stepActOf last .int (requested src).next (Pipeline.Model.selfTy .int) true = .ok next ∧
    statePredFn last .int (fun _ => none)
      (src.constraint.decl, 0, "::".intercalate src.constraint.path) = .ok (Tm.boolLit true) ∧
    statePredFn last .int (fun _ => none)
      (src.invariant.decl, 0, "::".intercalate src.invariant.path) = .ok safeTerm ∧
    trModel last = .ok t ∧ t.S = .int ∧ t.M = target next ∧ t.M.Typed t.S

theorem model_ok {x : String} {src : Source} (v : Valid (graph x) "demo" src) :
    ModelResult x src := by
  obtain ⟨id, last, front, layout, noRange, permit, check, c, i⟩ := predicates_ok v
  obtain ⟨s, next, same, _, _, first, step⟩ := steps_ok v
  obtain rfl := Except.ok.inj (front.symm.trans same)
  obtain ⟨u, run, es, _, _, _, behavior⟩ := recorded_behavior v
  obtain rfl := Except.ok.inj (front.symm.trans run)
  obtain ⟨_, _, _, resultEq, _, _, full, _⟩ := state_ok v
  rw [← Except.ok.inj (front.symm.trans resultEq)] at full
  have h := settings_of es
  obtain ⟨t, tr, ty, exactModel⟩ :=
    model_of (src := src) full layout behavior h first step noRange c i
  exact ⟨last, id, t, next, front, full, layout, behavior, h, noRange, first, step,
    permit, check, tr, ty, exactModel, trModel_typed tr⟩

end Capture

theorem Witness.capture_model :
    ∃ src, Valid (Witness.graph "__s") "demo" src ∧ Capture.ModelResult "__s" src := by
  obtain ⟨src, valid⟩ := Witness.capture_valid
  exact ⟨src, valid, Capture.model_ok valid⟩

end Pipeline.Surface.Tr.Fragment
