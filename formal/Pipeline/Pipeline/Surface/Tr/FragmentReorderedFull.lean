import Pipeline.Surface.Tr.FragmentReorderedModel

/-! # Experimental F0019 / #248, full translation on a single reordered front state -/

namespace Pipeline.Surface.Tr.Fragment.Positions
open _root_.Surface _root_.Surface.Check
open Witness (PredicateResult selectedModel)
open Capture (withNames requested refsFor)

variable {g : Graph} {f : SourceFile} {src : Source} {p : Positions} {id : Nat}
  {st checked last : St}

theorem Result.metadata (r : p.Result g f src id st checked last) :
    propsOf last .int = ([], []) ∧ ignoredOf last true [] = [] ∧
    trRankings last .int = .ok [] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [propsOf, r.settings.props]; rfl
  · rw [ignoredOf, entriesOf, r.entries]; rfl
  · rw [trRankings, r.settings.rankings]; rfl

theorem Result.with_names (r : p.Result g f src id st checked last)
    (plain : NamedLt.Plain last) (unit : last.typeUnits[id]? = some 0)
    {t : TModel} (tr : trModel last = .ok t) (ty : t.S = .int)
    (i : (refsFor last "invariants").mapM (refName last) = .ok [src.invariant.decl.name.text])
    (c : (refsFor last "constraints").mapM (refName last) = .ok [src.constraint.decl.name.text]) :
    trFull last = .ok (withNames t src) := by
  obtain ⟨m, s, ok⟩ := t
  change s = .int at ty
  subst s
  obtain ⟨full, layout, noRange⟩ := r.state_layout plain unit
  have h := r.settings
  obtain ⟨props, ignored, rankings⟩ := r.metadata
  have main : (requested src).init.2.1 = 0 := rfl
  have present : (refsFor last "constraints").isEmpty = false := by
    rw [refsFor, setting, entriesOf, r.entries]; rfl
  unfold refsFor at i c present
  simp only [trFull,trFullFrom, tr, Bind.bind, Except.bind, full, Bool.false_eq_true, ↓reduceIte,
    r.behavior, layout, main, noRange, i, c, h.stepConstraints, h.stepProps, h.terminal,
    h.fair, h.props, h.inductiveInv, props, rankings]
  erw [ignored]
  rw [present]
  rfl

/-- All selections use the final state returned by the actual front end.
Only the declaration shapes and the order of the covered bodies are supplied. -/
theorem full (v : Valid g "demo" src) (hf : g.files = [f]) (form : p.Form f)
    (xs : Covered) (order : f.ast.items.flatMap headers = xs.map Sigma.fst) :
    ∃ id st t init next allow safe,
      let checked := afterCovered id st xs
      let last := p.paths.lowered id checked
      p.Result g f src id st checked last ∧ trFull last = .ok (withNames t src) ∧
      accept g "demo" = .ok (withNames t src) ∧
      t.S = .int ∧ t.M = selectedModel init next allow safe ∧
      stepActOf last .int (requested src).init (fun _ => none) false = .ok init ∧
      stepActOf last .int (requested src).next (Pipeline.Model.selfTy .int) true = .ok next ∧
      PredicateResult last src.constraint "constraints" allow ∧
      PredicateResult last src.invariant "invariants" safe := by
  obtain ⟨id, st, r, plain, unit⟩ := front_with_layout v hf form xs order
  have methods := form.methods v hf
  have actions := r.actions methods plain
  obtain ⟨init, first⟩ := actions.init
  obtain ⟨next, step⟩ := actions.next
  obtain ⟨⟨allow, permit⟩, ⟨safe, check⟩⟩ := r.predicates methods plain
  obtain ⟨t, model, ty, target⟩ := r.model plain unit first step permit check
  have translated := r.with_names plain unit model ty check.names permit.names
  exact ⟨id, st, t, init, next, allow, safe, r, translated, r.acceptEq.trans translated, ty,
    target, first, step, permit, check⟩

end Pipeline.Surface.Tr.Fragment.Positions
