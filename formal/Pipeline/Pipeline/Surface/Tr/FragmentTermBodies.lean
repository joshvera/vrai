import Pipeline.Surface.Tr.FragmentTermReads

/-! # Experimental F0019 / #248, translating the four independently selected declarations -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check CoveredBody
open Witness.Action
open Capture (requested)

variable {g : Graph} {m : String} {f : SourceFile} {src : Source} {mo : ModelItem}
  {sp : SpecItem} {xs ys : Entries} {ps : Paths} {id : Nat} {st checked last : St}
  {b : Binding} {next : Bool} {p : _root_.Surface.Path}

theorem Checked.action (r : Checked g m f src mo sp xs ys ps id st checked last)
    (scalar : Scalar src.layout id last)
    (sites : ∀ h ∈ f.ast.items.flatMap headers, ∃ c, Witness.Site src.layout id h c checked)
    (pick : Chosen f src b) (kind : b.decl.kind = .action)
    (arity : parameterTypes id b.decl = if next then [.def_ id] else []) :
    ∃ t, stepActOf last .int (b.decl, 0, "::".intercalate b.path) (env next) next = .ok t := by
  obtain ⟨o, c, _, _, key, ready, atBody⟩ := pick.visit sites r.lower.stable r.lower.reads
  have a : Shape (o,b.decl) id next := ⟨kind, arity⟩
  obtain ⟨_, fields, slot⟩ := scalar.layout
  have body := a.body_of_reads ready (action_hits a ready atBody) fields r.plain slot
  rw [← key]
  exact step_of_body (h := (o,b.decl)) r.plain body

theorem Checked.actions (r : Checked g m f src mo sp xs ys ps id st checked last)
    (scalar : Scalar src.layout id last)
    (sites : ∀ h ∈ f.ast.items.flatMap headers, ∃ c, Witness.Site src.layout id h c checked) :
    (∃ i, stepActOf last .int (requested src).init (fun _ => none) false = .ok i) ∧
    (∃ n, stepActOf last .int (requested src).next (Pipeline.Model.selfTy .int) true = .ok n) := by
  have t := r.prepared.plan.targets
  refine ⟨r.action scalar sites t.init t.kinds.init (next := false) ?_,
    r.action scalar sites t.next t.kinds.next (next := true) ?_⟩
  · rw [t.init.arity, ite_eq_left (beq_self_eq_true _)]
    rfl
  · have ne : src.next.path ≠ src.init.path := t.kinds.distinct
    rw [t.next.arity, ite_eq_right (mt beq_iff_eq.mp ne)]
    rfl

theorem covered_predicate {s : Schema} {h : Header} {c : CoveredBody h} {hs : List Header}
    (ready : LoopReady s id (h :: hs) st)
    (atBody : Positions.BodyAt h (c.finish id st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (kind : h.2.kind = .fn) (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2, 0, headerKey h) = .ok t := by
  obtain ⟨placed, input, sig, _⟩ := ready.inputs _ (.head _)
  cases c with
  | visit v =>
    cases v with
    | predicate _ shape nest => exact Witness.nested_predicate nest shape input sig arity plain
    | receiver act | parameter act => cases act.symm.trans kind
  | literal _ act | binding _ act | copy _ _ act => cases act.symm.trans kind
  | comparison a shape =>
    have pos := a.positions placed shape
    have saved := atBody.comparison (a.recorded ready pos) pos
    obtain ⟨_, fields, _⟩ := scalar.layout
    exact ⟨_, a.translate shape input plain saved (scalar.slot (a.fields input shape
      (by rw [fields]; rfl)))⟩

theorem Checked.predicate_arity (r : Checked g m f src mo sp xs ys ps id st checked last)
    (pick : Chosen f src b) (kind : b.decl.kind = .fn) (name : p.segments.map (·.text) = b.path) :
    parameterTypes id b.decl = [.def_ id] := by
  have call := r.prepared.plan.targets.predicate_call pick kind r.prepared.start r.stable name
  rw [pick.call r.prepared.start r.stable name, Fragment.callable, kind] at call
  exact (Check.Callable.fn.inj (Option.some.inj call)).1

/-- The callable table that resolved this predicate also fixes its
arity. Two sites may select the same declaration. -/
theorem Checked.predicate (r : Checked g m f src mo sp xs ys ps id st checked last)
    (scalar : Scalar src.layout id last)
    (sites : ∀ h ∈ f.ast.items.flatMap headers, ∃ c, Witness.Site src.layout id h c checked)
    (pick : Chosen f src b) (kind : b.decl.kind = .fn) (name : p.segments.map (·.text) = b.path) :
    ∃ t, statePredFn last .int (fun _ => none) (b.decl, 0, "::".intercalate b.path) = .ok t := by
  obtain ⟨o, c, _, _, key, ready, atBody⟩ := pick.visit sites r.lower.stable r.lower.reads
  rw [← key]
  exact covered_predicate ready atBody r.plain scalar kind (r.predicate_arity pick kind name)

theorem Checked.terms (r : Checked g m f src mo sp xs ys ps id st checked last)
    (scalar : Scalar src.layout id last) (unit : last.typeUnits[id]? = some 0)
    (sites : ∀ h ∈ f.ast.items.flatMap headers, ∃ c, Witness.Site src.layout id h c checked) :
    Terms src id last := by
  have h := r.prepared.plan
  have t := h.targets
  obtain ⟨⟨i, init⟩, ⟨n, step⟩⟩ := r.actions scalar sites
  obtain ⟨c, allow⟩ := r.predicate scalar sites t.allow t.kinds.allow h.selected.allowName
  obtain ⟨v, safe⟩ := r.predicate scalar sites t.safe t.kinds.safe h.selected.safeName
  exact ⟨.int, i, n, c, v, r.state_of scalar, r.type_ok scalar unit, init, step, allow, safe⟩

/-- All six obligations on one front state, with no constraints on
request order, ownership, spelling or sharing beyond validity. -/
theorem terms (v : Valid g m src) (hf : g.files = [f]) (cs : Covered)
    (order : f.ast.items.flatMap headers = cs.map Sigma.fst) :
    ∃ mo sp xs ys ps id st,
      let checked := afterCovered id st cs
      let last := ps.lowered id checked
      Checked g m f src mo sp xs ys ps id st checked last ∧ Terms src id last := by
  obtain ⟨mo,sp,xs,ys,ps,id,st,r,scalar,unit,sites⟩ := front v hf cs order
  exact ⟨mo,sp,xs,ys,ps,id,st,r,r.terms scalar unit sites⟩

end Pipeline.Surface.Tr.Fragment.Inventory
