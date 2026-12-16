import Pipeline.Surface.Tr.FragmentCaptureFull

/-! # Experimental F0019 / #248, named state comparisons

The parameter, use and field have independent source positions. The checker
records the path at its own span and types the enclosing expression.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

structure NamedLt extends FieldLt where
  use : Ident
  path : Span

namespace NamedLt

def kind (r : NamedLt) : _root_.Surface.ExprKind := .path ⟨[r.use], r.path⟩

structure Shape (r : NamedLt) (h : Header) : Prop where
  fn : h.2.kind = .fn
  self : h.2.selfParam = none
  param : ∃ x ty loc, h.2.params = [.mk x ty loc]
  body : ∃ sp, h.2.body = .mk [] (r.term r.kind) sp

variable {s : Schema} {id : Nat} {h : Header} {hs : List Header} {st : St}

structure Positions (r : NamedLt) (outer : Span) : Prop where
  base : Syntax.Located outer (.mk (.path ⟨[r.use], r.path⟩) r.base)
  proj : Syntax.Inside outer r.proj
  rhs : Syntax.Inside outer r.rhs
  root : Syntax.Inside outer r.root
  ends : r.base.hi < r.proj.hi
  order : r.proj.hi ≤ r.rhs.lo
  start : r.root.lo ≤ r.proj.lo
  bound : r.rhs.hi ≤ r.root.hi

theorem positions (r : NamedLt) (placed : Syntax.Placed h.2) (shape : r.Shape h) :
    r.Positions h.2.span := by
  obtain ⟨_, body⟩ := shape.body
  have root := placed.tail body
  unfold FieldLt.term at root
  obtain ⟨l, right, lo, sep, hi⟩ := root.binary
  obtain ⟨base, ends⟩ := l.projection
  exact ⟨base, l.span, right.span, root.span, ends, sep, lo, hi⟩

/-- The path must name the formal, even when a constructor is in scope.
Integer comparison also fixes the independently resolved field sort. -/
theorem inputs (r : NamedLt) (input : BodyInput s h) (shape : r.Shape h) :
    (∃ x ty loc, h.2.params = [.mk x ty loc] ∧ r.use.text = x.text) ∧
    s.fields.lookup r.field.text = some .int := by
  obtain ⟨x, ty, loc, params⟩ := shape.param
  obtain ⟨_, body⟩ := shape.body
  obtain ⟨_, run, _⟩ := input
  simp only [body, FieldLt.term, block, List.forIn_nil, pure, Option.bind_eq_bind,
    Option.bind_some] at run
  rw [expr] at run
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at run
  obtain ⟨_, run, _⟩ := run
  rw [ite_eq_right (by change ¬ false = true; decide)] at run
  simp only [Option.bind_some, Option.bind_eq_some_iff] at run
  obtain ⟨l, left, _, _, _, op, _⟩ := run
  rw [expr] at left
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at left
  obtain ⟨b, base, _, guardState, sort, lookup, rfl⟩ := left
  constructor
  · refine ⟨x, ty, loc, params, ?_⟩
    unfold kind at base
    rw [expr] at base
    simp only [formalNames, shape.self, params, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, List.map_cons, List.map_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at base
    obtain ⟨a, resolved, rfl⟩ := base
    by_cases same : r.use.text = x.text
    · exact same
    simp only [resolveValue, List.lookup_cons, beq_eq_false_iff_ne.mpr same, List.lookup_nil] at resolved
    unfold constructor at resolved
    simp only [List.map_cons, List.map_nil] at resolved
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp resolved
    split at rest <;> simp [pure] at rest <;> subst a <;> contradiction
  · unfold binary at op
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp op
    cases sort <;> first | exact lookup | contradiction

def finish (r : NamedLt) (id : Nat) (h : Header) (st : St) : St :=
  let key := headerKey h
  let t := saveLocal (enterBody id h st) key r.path r.use.text
  {leaveBody st (r.written id t key) with cur := 0}

def context (h : Header) (st : St) : Cx :=
  { st, unit := 0, key := headerKey h, fn := h.2.name.text, stack := [h.2.name.text] }

/-- The installed definition and five reads, including lookup priority of
the synthetic tables. No coincidence between path and base is needed. -/
structure Recorded (r : NamedLt) (id : Nat) (h : Header) (t : St) : Prop where
  definition : t.fnDefs.get? (headerKey h) = some (h.2, 0)
  name : (context h t).resAtRec 0 r.path = some (.local_ r.use.text)
  base : (context h t).tyAtRec 0 r.base = some (.def_ id)
  proj : (context h t).tyAtRec 0 r.proj = some .int
  rhs : (context h t).tyAtRec 0 r.rhs = some .int
  root : (context h t).tyAtRec 0 r.root = some .bool

theorem recorded (r : NamedLt) (ready : LoopReady s id (h :: hs) st)
    (pos : r.Positions h.2.span) : r.Recorded id h (r.finish id h st) := by
  have installed := (ready.inputs h (.head _)).2.2.2.2
  have clear := ready.clear h (.head _)
  have b := (clear _ pos.base.span).monoTy (headerKey h)
  have p := (clear _ pos.proj).monoTy (headerKey h)
  have v := (clear _ pos.rhs).monoTy (headerKey h)
  have a := (clear _ pos.root).monoTy (headerKey h)
  have e := (clear _ pos.base.pathSpan).monoRes (headerKey h)
  have fresh : (headerKey h, 0, r.path.lo, r.path.hi) ∉ st.monoRes := by
    rw [Std.HashMap.get?_eq_getElem?] at e
    simp [Std.HashMap.mem_iff_isSome_getElem?, e]
  have bp := Nat.ne_of_gt pos.ends
  have pv := Nat.ne_of_gt (Nat.lt_of_le_of_lt pos.order pos.rhs.2.1)
  have bv := Nat.ne_of_gt (Nat.lt_trans pos.ends (Nat.lt_of_le_of_lt pos.order pos.rhs.2.1))
  have ap := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt pos.order pos.rhs.2.1) pos.bound)
  have ab := Nat.ne_of_gt (Nat.lt_trans pos.ends
    (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt pos.order pos.rhs.2.1) pos.bound))
  have av := Nat.ne_of_lt (Nat.lt_of_le_of_lt pos.start (Nat.lt_of_lt_of_le pos.proj.2.1 pos.order))
  cases syn : lawCopy h.1 h.2 <;> constructor <;>
    simp only [context, Cx.tyAtRec, Cx.resAtRec, finish, leaveBody, FieldLt.written,
      saveType, saveLocal, enterBody, syn, installed, ready.scope.plain.cur, Bool.false_eq_true,
      ↓reduceIte, Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, bp, pv, bv, ap, ab, av,
      false_and, and_false, b, p, v, a, e, Option.orElse_none, Option.orElse_some]
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insertIfNew, fresh,
    not_false_eq_true, beq_self_eq_true, and_self, ↓reduceIte, Option.orElse_some]

theorem advance (r : NamedLt) (ready : LoopReady s id (h :: hs) st) (shape : r.Shape h)
    {name : String} {fs : List Check.Field}
    (slot : st.types[id]? = some ⟨name, .struct fs⟩)
    (field : fs.find? (·.name == r.field.text) = some ⟨r.field.text, .int⟩)
    (ds : List Check.Diag) :
    let t := r.finish id h st
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run t ∧
    r.Recorded id h t ∧ LoopReady s id hs t := by
  obtain ⟨placed, input, sig, hit, _⟩ := ready.inputs h (.head _)
  have pos := r.positions placed shape
  obtain ⟨x, ty, loc, params, same⟩ := (r.inputs input shape).1
  let key := headerKey h
  let t := saveLocal (enterBody id h st) key r.path r.use.text
  have leaf : StateLeaf (enterBody id h st) id key r.kind t := by
    apply StateLeaf.param
    simp [enterBody, bodyContext, formalNames, shape.self, params, same]
  have ends := Nat.lt_of_le_of_lt pos.order pos.rhs.2.1
  have slots : r.Slots (enterBody id h st) key :=
    ⟨ready.fresh (.head _) pos.base.span, ready.fresh (.head _) pos.proj,
     ready.fresh (.head _) pos.rhs, ready.fresh (.head _) pos.root,
     pos.ends, ends, Nat.lt_of_lt_of_le ends pos.bound,
     Nat.lt_of_le_of_lt pos.start (Nat.lt_of_lt_of_le pos.proj.2.1 pos.order)⟩
  refine ⟨?_, r.recorded ready pos, ready.comparison_tail r.toFieldLt pos.base pos.proj pos.rhs pos.root⟩
  obtain ⟨outer, body⟩ := shape.body
  have run : (checkBody id h.2).run (enterBody id h st) = .ok ((), r.written id t key) := by
    simp only [checkBody, shape.fn, Check.block, body, StateT.run_bind]
    rw [show checkDepth = 99986 + 14 from rfl,
      r.block_ok 99986 outer (name := name) (fs := fs) leaf slot field slots]
    rfl
  rw [bodyLoop_cons ready.scope sig hit, run]
  rfl

end NamedLt
end Pipeline.Surface.Tr.Fragment
