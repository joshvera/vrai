import Pipeline.Surface.Tr.FragmentReorderedReads

/-! # Experimental F0019 / #248, the four selected bodies across impls -/

namespace Pipeline.Surface.Tr.Fragment.Positions
open _root_.Surface _root_.Surface.Check
open Witness (Role ActionPair PredicateResult)
open Witness.Action
open Capture (refsFor)

variable {g : Graph} {f : SourceFile} {src : Source} {p : Positions} {id : Nat}
  {st checked last : St} {b : Binding} {x : String} {i : ImplItem}

private theorem header_of {kind} (here : _root_.Surface.Item.impl i ∈ f.ast.items)
    (role : Role i b x kind) :
    (some i.ty, b.decl) ∈ f.ast.items.flatMap headers ∧
    headerKey (some i.ty, b.decl) = "::".intercalate b.path := by
  refine ⟨List.mem_flatMap.mpr ⟨.impl i, here, List.mem_map_of_mem role.mem⟩, ?_⟩
  simp only [headerKey, role.owner, role.label, role.path]
  rfl

theorem Result.action (r : p.Result g f src id st checked last) (plain : NamedLt.Plain last)
    (here : _root_.Surface.Item.impl i ∈ f.ast.items) (role : Role i b x .action)
    {next : Bool} (a : Active (some i.ty, b.decl) id next) :
    ∃ t, stepActOf last .int (b.decl, 0, "::".intercalate b.path) (env next) next = .ok t := by
  obtain ⟨mem, key⟩ := header_of here role
  obtain ⟨c, t, _, ready, atBody⟩ := r.at_header mem
  obtain ⟨_, fields, slot⟩ := r.layout.layout
  have body := a.body_of_reads ready (atBody.action a ready) fields plain slot
  rw [← key]
  exact step_of_body (h := (some i.ty, b.decl)) plain body

theorem Result.actions (r : p.Result g f src id st checked last) (m : Methods f src)
    (plain : NamedLt.Plain last) : ActionPair src last := by
  obtain ⟨_, here, init⟩ := m.init.source
  obtain ⟨_, there, step⟩ := m.next.source
  refine ⟨r.behavior, r.action plain here init (next := false) ⟨init.fn, ?_, ?_⟩,
    r.action plain there step (next := true) ⟨step.fn, ?_, ?_⟩⟩
  · simp only [lawCopy, Option.any_some, init.label, init.owner]; decide
  · rw [m.init.arity, init.path]; rfl
  · simp only [lawCopy, Option.any_some, step.label, step.owner]; decide
  · rw [m.next.arity, init.path]; rfl

theorem Result.predicate_body (r : p.Result g f src id st checked last)
    (plain : NamedLt.Plain last) (m : Method f src b x .fn)
    (arity : parameterTypes id b.decl = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (b.decl, 0, "::".intercalate b.path) = .ok t := by
  obtain ⟨i, here, role⟩ := m.source
  obtain ⟨mem, key⟩ := header_of here role
  obtain ⟨c, _, _, ready, atBody⟩ := r.at_header mem
  obtain ⟨placed, input, sig, _⟩ := ready.inputs _ (.head _)
  rw [← key]
  cases c with
  | visit v =>
    cases v with
    | predicate _ shape nest => exact Witness.nested_predicate nest shape input sig arity plain
    | receiver act | parameter act => cases act.symm.trans role.fn
  | literal _ act | binding _ act | copy _ _ act => cases act.symm.trans role.fn
  | comparison a shape =>
    have pos := a.positions placed shape
    have saved := atBody.comparison (a.recorded ready pos) pos
    obtain ⟨_, fields, _⟩ := r.layout.layout
    exact ⟨_, a.translate shape input plain saved (r.layout.slot (a.fields input shape
      (by rw [fields]; rfl)))⟩

/-- The same reference supplies both the typed predicate and its name. -/
theorem Result.predicate (r : p.Result g f src id st checked last) (plain : NamedLt.Plain last)
    (m : Method f src b x .fn) (arity : parameterTypes id b.decl = [.def_ id])
    {key : String} {e : SExpr} (refs : refsFor last key = [e])
    (found : refFn last e = .ok (b.decl, 0, "::".intercalate b.path)) :
    ∃ t, PredicateResult last b key t := by
  obtain ⟨t, term⟩ := r.predicate_body plain m arity
  refine ⟨t, term, ?_, ?_⟩
  · simp only [refs, List.mapM_cons, statePred, statePredIn, found, Bind.bind, Except.bind, term]
    rfl
  · simp only [refs, List.mapM_cons, refName, found, Bind.bind, Except.bind]
    rfl

theorem Result.predicates (r : p.Result g f src id st checked last) (m : Methods f src)
    (plain : NamedLt.Plain last) :
    (∃ t, PredicateResult last src.constraint "constraints" t) ∧
    (∃ t, PredicateResult last src.invariant "invariants" t) := by
  obtain ⟨_, _, init⟩ := m.init.source
  constructor
  · apply r.predicate plain m.allow _ _ r.references.allow
    · rw [m.allow.arity, init.path]; rfl
    · rw [refsFor, setting, entriesOf, r.entries]; rfl
  · apply r.predicate plain m.safe _ _ r.references.safe
    · rw [m.safe.arity, init.path]; rfl
    · rw [refsFor, setting, entriesOf, r.entries]; rfl

end Pipeline.Surface.Tr.Fragment.Positions
