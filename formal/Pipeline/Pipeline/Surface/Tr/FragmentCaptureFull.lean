import Pipeline.Surface.Tr.FragmentCaptureModel

/-! # Experimental F0019 / #248, capture request names and metadata -/

namespace Pipeline.Surface.Tr.Fragment
namespace Capture
open _root_.Surface _root_.Surface.Check Witness TypedTLA

variable {st : St} {id : Nat}

theorem predicate_names (h : PredicateInputs id st) (es : entriesIn st = .ok (expanded, 0)) :
    (refsFor st "invariants").mapM (refName st) = .ok ["safe"] ∧
    (refsFor st "constraints").mapM (refName st) = .ok ["allowed"] := by
  obtain ⟨c, i⟩ := predicate_entries es
  obtain ⟨allowedRef, safeRef⟩ := predicate_refs h
  simp only [c, i, List.mapM_cons, List.mapM_nil, refName, allowedRef, safeRef,
    Bind.bind, Except.bind]
  exact ⟨rfl, rfl⟩

theorem metadata (es : entriesIn st = .ok (expanded, 0)) :
    propsOf st .int = ([], []) ∧ ignoredOf st true [] = [] ∧ trRankings st .int = .ok [] := by
  have h := settings_of es
  refine ⟨?_, ?_, ?_⟩
  · rw [propsOf, h.props]; rfl
  · rw [ignoredOf, entriesOf, es]; rfl
  · rw [trRankings, h.rankings]; rfl

def withNames (t : TModel) (src : Source) : TFull :=
  { model := t, state := src.layout.state, invNames := [src.invariant.decl.name.text],
    constraintNames := [src.constraint.decl.name.text], stepConstraintNames := [],
    stepPropNames := [], terminalName := none, props := [], propErrs := [], ignored := [],
    stabs := [], leads := [], inductiveInv := some [], rankings := .ok [] }

theorem full_of {src : Source} {t : TModel} (tr : trModel st = .ok t) (ty : t.S = .int)
    (full : stateless st = false) (layout : stateOf st = .ok (.def_ id, .int))
    (behavior : behaviorOf st = .ok (requested src))
    (noRange : typeOkOf st (.def_ id) .int 0 = .ok none)
    (es : entriesIn st = .ok (expanded, 0))
    (i : (refsFor st "invariants").mapM (refName st) = .ok [src.invariant.decl.name.text])
    (c : (refsFor st "constraints").mapM (refName st) = .ok [src.constraint.decl.name.text]) :
    trFull st = .ok (withNames t src) := by
  obtain ⟨m, s, ok⟩ := t
  change s = .int at ty
  subst s
  have h := settings_of es
  obtain ⟨props, ignored, rankings⟩ := metadata es
  have unit : (requested src).init.2.1 = 0 := rfl
  have present : (refsFor st "constraints").isEmpty = false := by
    rw [(predicate_entries es).1]; rfl
  unfold refsFor at i c present
  simp only [trFull,trFullFrom, tr, Bind.bind, Except.bind, full, Bool.false_eq_true, ↓reduceIte,
    behavior, layout, unit, noRange, i, c, h.stepConstraints, h.stepProps, h.terminal,
    h.fair, h.props, h.inductiveInv, props, rankings]
  erw [ignored]
  rw [present]
  rfl

/-- Translate the selected model and all metadata in the same front-end
state. The four equations use the independently requested declarations. -/
theorem full_ok {x : String} {src : Source} (v : Valid (graph x) "demo" src) :
    ∃ last t next, Front.run (graph x) "demo" = .ok last ∧
      trFull last = .ok (withNames t src) ∧ accept (graph x) "demo" = .ok (withNames t src) ∧
      t.S = .int ∧ t.M = target next ∧
      stepActOf last .int (requested src).init (fun _ => none) false = .ok (Ta.ret (Tm.intLit 0)) ∧
      stepActOf last .int (requested src).next (Pipeline.Model.selfTy .int) true = .ok next ∧
      statePredFn last .int (fun _ => none)
        (src.constraint.decl, 0, "::".intercalate src.constraint.path) = .ok (Tm.boolLit true) ∧
      statePredFn last .int (fun _ => none)
        (src.invariant.decl, 0, "::".intercalate src.invariant.path) = .ok safeTerm := by
  obtain ⟨last, id, t, next, front, full, layout, behavior, _, noRange, first, step, permit,
    check, tr, ty, exactModel, _⟩ := model_ok v
  obtain ⟨_, s, same, _, inputs, _⟩ := type_ok v
  obtain rfl := Except.ok.inj (front.symm.trans same)
  obtain ⟨_, _, _, stateRun, _, ready, _, _, _, _, _, _, _, _, _, _, acceptance⟩ := state_ok v
  have eq := Except.ok.inj (front.symm.trans stateRun)
  have es := entries_in ready
  rw [← eq] at es acceptance
  obtain ⟨inv, con⟩ := predicate_names inputs es
  obtain ⟨c, i⟩ := source_predicates v
  have result : trFull last = .ok (withNames t src) := by
    apply full_of tr ty full layout behavior noRange es
    · rw [i]; exact inv
    · rw [c]; exact con
  exact ⟨last, t, next, front, result, acceptance.trans result, ty, exactModel,
    first, step, permit, check⟩

end Capture
end Pipeline.Surface.Tr.Fragment
