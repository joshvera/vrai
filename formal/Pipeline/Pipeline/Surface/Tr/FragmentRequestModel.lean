import Pipeline.Surface.Tr.FragmentRequestResult

/-! # Experimental F0019 / #248, request translation at any target state type -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check TypedTLA
open Capture (requested refsFor withNames)

variable {src : Source} {ps : Paths} {id : Nat} {es : Entries} {last : St}

theorem Result.defaults (r : Result src ps id es last) (S : TypedTLA.Ty) :
    fairOf last S 0 = .ok [] ∧
    (refsFor last "assumptions").mapM (assumption last) = .ok [] ∧
    (refsFor last "step_constraints").mapM (stepPred last S) = .ok [] ∧
    (refsFor last "step_properties").mapM (stepPred last S) = .ok [] ∧
    (setting last "terminal").mapM (statePred last S) = .ok none := by
  simp only [fairOf, refsFor, r.absent "fairness" (by unfold supported; decide),
    r.absent "assumptions" (by unfold supported; decide),
    r.absent "step_constraints" (by unfold supported; decide),
    r.absent "step_properties" (by unfold supported; decide),
    r.absent "terminal" (by unfold supported; decide)]
  repeat constructor

/-- These are exactly the four body obligations and two layout obligations
left by request selection. They refer to the independent bindings. -/
def Terms (src : Source) (id : Nat) (last : St) : Prop :=
  ∃ S i n c v,
    stateOf last = .ok (.def_ id, S) ∧ typeOkOf last (.def_ id) S 0 = .ok none ∧
    stepActOf last S (requested src).init (fun _ => none) false = .ok i ∧
    stepActOf last S (requested src).next (Pipeline.Model.selfTy S) true = .ok n ∧
    statePredFn last S (fun _ => none) (src.constraint.decl, 0, "::".intercalate src.constraint.path) = .ok c ∧
    statePredFn last S (fun _ => none) (src.invariant.decl, 0, "::".intercalate src.invariant.path) = .ok v

theorem Result.model (r : Result src ps id es last) {S : TypedTLA.Ty} {i n c v}
    (layout : stateOf last = .ok (.def_ id, S)) (range : typeOkOf last (.def_ id) S 0 = .ok none)
    (first : stepActOf last S (requested src).init (fun _ => none) false = .ok i)
    (step : stepActOf last S (requested src).next (Pipeline.Model.selfTy S) true = .ok n)
    (allow : statePredFn last S (fun _ => none)
      (src.constraint.decl, 0, "::".intercalate src.constraint.path) = .ok c)
    (safe : statePredFn last S (fun _ => none)
      (src.invariant.decl, 0, "::".intercalate src.invariant.path) = .ok v) :
    ∃ t, trModel last = .ok t ∧ t.S = S ∧
      t.M = { init := i.a, next := n.a, constraints := [c.e], invs := [v.e],
              deadlock := true, cfg := elabCfg } := by
  obtain ⟨fair, assumptions, sc, sp, terminal⟩ := r.defaults S
  have constraints := r.allow.terms S
  have invariants := r.safe.terms S
  rw [allow] at constraints
  rw [safe] at invariants
  unfold refsFor at assumptions sc sp constraints invariants
  simp only [trModel,trModelWith, r.stateful, Bool.false_eq_true, ↓reduceIte, layout, r.behavior,
    Bind.bind, Except.bind, assumptions, first, step, invariants, constraints, sc, sp, terminal,
    r.deadlock, Except.map]
  erw [range]
  erw [fair]
  exact ⟨_, rfl, rfl, rfl⟩

theorem Result.metadata (r : Result src ps id es last) (S : TypedTLA.Ty) :
    propsOf last S = ([], []) ∧ trRankings last S = .ok [] := by
  constructor
  · rw [propsOf, r.absent "properties" (by unfold supported; decide)]; rfl
  · rw [trRankings, r.absent "rankings" (by unfold supported; decide)]; rfl

theorem Result.with_names (r : Result src ps id es last) {t : TModel}
    (tr : trModel last = .ok t) (layout : stateOf last = .ok (.def_ id, t.S))
    (range : typeOkOf last (.def_ id) t.S 0 = .ok none) :
    trFull last = .ok (withNames t src) := by
  obtain ⟨props, rankings⟩ := r.metadata t.S
  have main : (requested src).init.2.1 = 0 := rfl
  have i := r.safe.names
  have c := r.allow.names
  obtain ⟨_, slot, _⟩ := r.allow.oneRef
  have present : (refsFor last "constraints").isEmpty = false := by rw [slot]; rfl
  unfold refsFor at i c present
  simp only [trFull,trFullFrom, tr, Bind.bind, Except.bind, r.stateful, Bool.false_eq_true, ↓reduceIte,
    r.behavior, layout, main, range, i, c, r.absent "step_constraints" (by unfold supported; decide),
    r.absent "step_properties" (by unfold supported; decide),
    r.absent "terminal" (by unfold supported; decide), r.absent "fairness" (by unfold supported; decide),
    r.absent "properties" (by unfold supported; decide),
    r.absent "inductive" (by unfold supported; decide), props, rankings]
  erw [r.ignored]
  rw [present]
  rfl

end Pipeline.Surface.Tr.Fragment.Inventory
