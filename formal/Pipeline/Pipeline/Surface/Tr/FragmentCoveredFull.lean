import Pipeline.Surface.Tr.FragmentCoveredPred

/-! # Experimental F0019 / #248, complete model and metadata on a covered traversal -/

namespace Pipeline.Surface.Tr.Fragment.Witness
open _root_.Surface _root_.Surface.Check TypedTLA Capture

abbrev InitTerm := Ta .empty (fun _ => none) .int
abbrev StepTerm := Ta .empty (Pipeline.Model.selfTy .int) .int
abbrev PredTerm := Tm .empty (Pipeline.Model.selfTy .int) .bool

def selectedModel (init : InitTerm) (next : StepTerm) (allow safe : PredTerm) : Pipeline.Model :=
  { init := init.a, next := next.a, constraints := [allow.e], invs := [safe.e],
    deadlock := true, cfg := elabCfg }

variable {i : ImplItem} {src : Source} {xs : Covered} {id : Nat} {st : St}

theorem Traversal.model (pass : Traversal i src xs id st)
    (behavior : behaviorOf (finalState id st xs) = .ok (requested src))
    {init : InitTerm} {next : StepTerm} {allow safe : PredTerm}
    (first : stepActOf (finalState id st xs) .int (requested src).init (fun _ => none) false =
      .ok init)
    (step : stepActOf (finalState id st xs) .int (requested src).next
      (Pipeline.Model.selfTy .int) true = .ok next)
    (permit : PredicateResult (finalState id st xs) src.constraint "constraints" allow)
    (check : PredicateResult (finalState id st xs) src.invariant "invariants" safe) :
    ∃ t, trModel (finalState id st xs) = .ok t ∧ t.S = .int ∧
      t.M = selectedModel init next allow safe := by
  obtain ⟨fair, deadlock, assumptions, sc, sp, terminal⟩ := settings_run (settings_of pass.entries)
  have layout := state_of pass.stateTy pass.plain.clear pass.slot
  have c := permit.list
  have v := check.list
  unfold refsFor at assumptions sc sp c v
  simp only [trModel, pass.full, Bool.false_eq_true, ↓reduceIte, layout, behavior,
    Bind.bind, Except.bind, assumptions, first, step, v, c, sc, sp, terminal, deadlock]
  erw [pass.range]
  refine ⟨_, rfl, rfl, ?_⟩
  dsimp only
  erw [fair]
  rfl

/-- Both requests and both actions are read from one final state. No
request order, lookup, behavior or translation success is assumed. -/
theorem covered_full (v : Valid (withMethods i) "demo" src) (xs : Covered)
    (order : (fileOf i).ast.items.flatMap headers = xs.map Sigma.fst) :
    ∃ id st t init next allow safe,
      let last := finalState id st xs
      Traversal i src xs id st ∧ trFull last = .ok (withNames t src) ∧
      accept (withMethods i) "demo" = .ok (withNames t src) ∧
      t.S = .int ∧ t.M = selectedModel init next allow safe ∧
      stepActOf last .int (requested src).init (fun _ => none) false = .ok init ∧
      stepActOf last .int (requested src).next (Pipeline.Model.selfTy .int) true = .ok next ∧
      PredicateResult last src.constraint "constraints" allow ∧
      PredicateResult last src.invariant "invariants" safe := by
  obtain ⟨id, st, pass, actions⟩ := actions_front v xs order
  obtain ⟨init, first⟩ := actions.init
  obtain ⟨next, step⟩ := actions.next
  obtain ⟨allow, permit⟩ := pass.predicate (select_methods v) order .constraint
  obtain ⟨safe, check⟩ := pass.predicate (select_methods v) order .invariant
  obtain ⟨t, model, ty, target⟩ := pass.model actions.behavior first step permit check
  have layout := state_of pass.stateTy pass.plain.clear pass.slot
  have full := full_of model ty pass.full layout actions.behavior pass.range pass.entries
    check.names permit.names
  exact ⟨id, st, t, init, next, allow, safe, pass, full, pass.acceptEq.trans full, ty,
    target, first, step, permit, check⟩

end Pipeline.Surface.Tr.Fragment.Witness
