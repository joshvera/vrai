import Pipeline.Surface.Tr.FragmentRequestLayout

/-! # Experimental F0019 / #248, the four actual callable checks in lowering order -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check
open Capture (Root)

variable {f : SourceFile} {src : Source} {mo : ModelItem} {sp : SpecItem}
  {xs ys : Entries} {ps : Paths} {id : Nat} {st checked : St}
  {b : Binding} {p : _root_.Surface.Path}

theorem qualify_root (r : Root st) (p : _root_.Surface.Path) :
    (Check.qualify p).run st = .ok (Paths.key p, st) := by
  rcases eq : p.segments with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
    simp [qualify, scopedPath, scopedPath.go, StateT.run_bind, r.cur, r.root,
      Paths.key, eq, r.uses, r.dispatch] <;> rfl

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem write {c} (r : Root st) (hit : st.callables.get? (Paths.key p) = some c)
    (loc : Span) (what : String) :
    (Check.callable (.mk (.path p) loc) what).run st =
      .ok ((Paths.key p, c), Paths.write p st) := by
  have note : (noteRes p.span (.fn (Paths.key p))).run st =
      .ok ((), Paths.write p st) := by
    simp [noteRes, StateT.run_bind, r.cur, r.record, r.mono, r.synthetic,
      Paths.write, Capture.resolve]
    rfl
  simp only [Check.callable, Expr.k, StateT.run_bind, qualify_root r, ok_bind, note,
    StateT.run_get, pure_bind]
  change (match st.callables.get? (Paths.key p) with
    | some c => pure (Paths.key p, c)
    | none => err _ _ : Check.M _).run _ = _
  rw [hit]
  rfl

theorem Chosen.call (a : Chosen f src b) (start : BodyStart src.layout f.ast.items id st)
    (keep : Stable st checked) (name : p.segments.map (·.text) = b.path) :
    checked.callables.get? (Paths.key p) = some (Fragment.callable id b.decl) := by
  obtain ⟨o,mem,path⟩ := a.header
  rw [keep.calls, Paths.key, name, ← path]
  have hit := (start.inputs _ mem).2.2.1
  cases o <;> exact hit

theorem Targets.predicate_call (t : Targets f src sp mo) (a : Chosen f src b)
    (kind : b.decl.kind = .fn) (start : BodyStart src.layout f.ast.items id st)
    (keep : Stable st checked) (name : p.segments.map (·.text) = b.path) :
    checked.callables.get? (Paths.key p) = some (.fn [.def_ id] .bool) := by
  have ne : b.path ≠ src.init.path := by
    intro same
    have hit := a.hit start
    rw [same, t.init.hit start] at hit
    have eq := (Prod.mk.inj (Option.some.inj hit)).1
    have act : src.init.decl.kind = .action := t.kinds.init
    rw [eq, kind] at act
    contradiction
  rw [a.call start keep name, Fragment.callable, kind, a.arity]
  simp [ne]

structure Writes (ps : Paths) (id : Nat) (st : St) : Prop where
  first : ∀ loc, (Check.callable (.mk (.path ps.init) loc) "init").run st =
    .ok ((Paths.key ps.init, .action [] (.def_ id)), Paths.write ps.init st)
  step : ∀ loc, (Check.callable (.mk (.path ps.next) loc) "next").run (Paths.write ps.init st) =
    .ok ((Paths.key ps.next, .action [.def_ id] (.def_ id)), ps.actions st)
  safe : ∀ loc, (Check.callable (.mk (.path ps.safe) loc) "invariants").run (ps.withState id st) =
    .ok ((Paths.key ps.safe, .fn [.def_ id] .bool), Paths.write ps.safe (ps.withState id st))
  allow : ∀ loc, (Check.callable (.mk (.path ps.allow) loc) "constraints").run
      (Paths.write ps.safe (ps.withState id st)) =
    .ok ((Paths.key ps.allow, .fn [.def_ id] .bool), ps.lowered id st)

structure Calls (ps : Paths) (id : Nat) (st : St) : Prop where
  first : st.callables.get? (Paths.key ps.init) = some (.action [] (.def_ id))
  step : st.callables.get? (Paths.key ps.next) = some (.action [.def_ id] (.def_ id))
  safe : st.callables.get? (Paths.key ps.safe) = some (.fn [.def_ id] .bool)
  allow : st.callables.get? (Paths.key ps.allow) = some (.fn [.def_ id] .bool)

theorem Plan.calls (h : Plan f src mo sp xs ys ps)
    (start : BodyStart src.layout f.ast.items id st) (keep : Stable st checked) :
    Calls ps id checked := by
  have t := h.targets
  have a : src.init.decl.kind = .action := t.kinds.init
  have b : src.next.decl.kind = .action := t.kinds.next
  have ne : src.next.path ≠ src.init.path := t.kinds.distinct
  have first := t.init.call start keep h.selected.initName
  have next := t.next.call start keep h.selected.nextName
  rw [Fragment.callable, a, t.init.arity, ite_eq_left (beq_self_eq_true _)] at first
  rw [Fragment.callable, b, t.next.arity, ite_eq_right (mt beq_iff_eq.mp ne)] at next
  have safe := t.predicate_call t.safe t.kinds.safe start keep h.selected.safeName
  have allow := t.predicate_call t.allow t.kinds.allow start keep h.selected.allowName
  exact ⟨first, next, safe, allow⟩

theorem Calls.writes (h : Calls ps id checked) (root : Root checked) : Writes ps id checked := by
  have mid : Root (Paths.write ps.init checked) := root.resolve ps.init.span.lo ps.init.span.hi (Paths.key ps.init)
  have state : Root (ps.withState id checked) := by
    unfold Paths.withState Paths.actions Paths.write Capture.resolve
    exact ⟨root.cur, root.root, root.uses, root.record, root.mono, root.synthetic, root.dispatch⟩
  have last : Root (Paths.write ps.safe (ps.withState id checked)) := state.resolve ps.safe.span.lo ps.safe.span.hi (Paths.key ps.safe)
  constructor
  · intro loc
    apply write root
    exact h.first
  · intro loc
    apply write mid
    unfold Paths.write Capture.resolve
    exact h.step
  · intro loc
    apply write state
    unfold Paths.withState Paths.actions Paths.write Capture.resolve
    exact h.safe
  · intro loc
    apply write last
    unfold Paths.withState Paths.actions Paths.write Capture.resolve
    exact h.allow

theorem Writes.behavior (h : Writes ps id st) {settings : List (String × SExpr)}
    {a b : Span} (first : settings.lookup "init" = some (.mk (.path ps.init) a))
    (step : settings.lookup "next" = some (.mk (.path ps.next) b)) (name : Ident) :
    (Check.behavior settings "spec" name).run st =
      .ok ((Paths.key ps.init, Paths.key ps.next, .def_ id), ps.actions st) := by
  simp only [Check.behavior, first, step, StateT.run_bind, h.first, ok_bind]
  simp [h.step, ok_bind]
  rfl

theorem predicate_form (e : SExpr) : Check.listOf e = listOf e := by
  cases e with
  | mk k _ => cases k <;> rfl

end Pipeline.Surface.Tr.Fragment.Inventory
