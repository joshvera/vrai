import Pipeline.Surface.Tr.FragmentActionBody

/-! # Experimental F0019 / #248, both recorded actions of a variable impl -/

namespace Pipeline.Surface.Tr.Fragment.Witness
open _root_.Surface _root_.Surface.Check TypedTLA Capture

variable {i : ImplItem} {src : Source} {xs : Covered} {id : Nat} {st last : St}

theorem Selection.actions (sel : Selection i src) (id : Nat) :
    Action.Active (some i.ty, src.init.decl) id false ∧
    Action.Active (some i.ty, src.next.decl) id true := by
  have init := sel.roles.init
  have step := sel.roles.next
  refine ⟨⟨init.fn, ?_, ?_⟩, ⟨step.fn, ?_, ?_⟩⟩
  · simp only [lawCopy, Option.any_some, init.label, init.owner]; decide
  · rw [sel.arity _ init.mem, sel.state, init.path, init.label]; rfl
  · simp only [lawCopy, Option.any_some, step.label, step.owner]; decide
  · rw [sel.arity _ step.mem, sel.state, init.path, step.label]; rfl

structure ActionPair (src : Source) (last : St) : Prop where
  behavior : behaviorOf last = .ok (requested src)
  init : ∃ t, stepActOf last .int (requested src).init (fun _ => none) false = .ok t
  next : ∃ t, stepActOf last .int (requested src).next (Pipeline.Model.selfTy .int) true = .ok t

theorem Traversal.actions (pass : Traversal i src xs id st) (sel : Selection i src)
    (order : (fileOf i).ast.items.flatMap headers = xs.map Sigma.fst) :
    ActionPair src (finalState id st xs) := by
  have init := sel.roles.init
  have step := sel.roles.next
  obtain ⟨_, first⟩ := pass.site sel init order
  obtain ⟨_, second⟩ := pass.site sel step order
  have iDef := first.definition
  have nDef := second.definition
  obtain ⟨a,b⟩ := sel.actions id
  have trI := a.translate first sel.fields pass.plain pass.slot
  have trN := b.translate second sel.fields pass.plain pass.slot
  simp only [headerKey, init.owner, init.label, step.label] at iDef nDef trI trN
  change (finalState id st xs).fnDefs.get? "S::start" = some (src.init.decl, 0) at iDef
  change (finalState id st xs).fnDefs.get? "S::step" = some (src.next.decl, 0) at nDef
  constructor
  · have i : settingIn expanded "init" = some (methodRef "start" 338 346) := rfl
    have n : settingIn expanded "next" = some (methodRef "step" 355 362) := rfl
    simp only [behaviorOf, pass.entries, Bind.bind, Except.bind, i, n, refPath, methodRef,
      pure, Except.pure, pass.refs.1, pass.refs.2.1, iDef, nDef, pass.plain.effects,
      requested, sel.state, init.path, step.path]
    rfl
  · rw [requested, init.path]; exact trI
  · rw [requested, step.path]; exact trN

/-- No requirement on which of the two actions comes first or which
predicate recordings intervene. Both equations use the actual front end. -/
theorem actions_front (v : Valid (withMethods i) "demo" src) (xs : Covered)
    (order : (fileOf i).ast.items.flatMap headers = xs.map Sigma.fst) :
    ∃ id st, Traversal i src xs id st ∧ ActionPair src (finalState id st xs) := by
  obtain ⟨id, st, pass⟩ := traverse v xs order
  exact ⟨id, st, pass, pass.actions (select_methods v) order⟩

end Pipeline.Surface.Tr.Fragment.Witness
