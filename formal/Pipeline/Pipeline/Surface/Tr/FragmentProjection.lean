import Pipeline.Surface.Tr.FragmentLocal

/-! # Experimental F0019 / #248, projecting a state field into a local

Use the installed type at both ends of a single-field copy. The state
reference is checked before introducing the new binder. Its spelling
may be reused for the binder or shadow a constructor.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

namespace FieldCopy

inductive Base where
  | receiver
  | named (x : Ident) (path : Span)

def Base.kind : Base → _root_.Surface.ExprKind
  | .receiver => .selfValue
  | .named x path => .path ⟨[x], path⟩

def Base.note (ref : Base) (st : St) (key : String) : St :=
  match ref with
  | .receiver => st
  | .named x path => saveLocal st key path x.text

def finish (r : FieldCopy) (ref : Base) (id : Nat) (ty : Check.Ty) (h : Header) (st : St) : St :=
  let t := ref.note (enterBody id h st) (headerKey h)
  {leaveBody st (r.written id ty t (headerKey h)) with cur := 0}

private theorem guarded {b : Bool} {u} (h : (guard b : Option Unit) = some u) : b = true := by
  unfold guard at h
  split at h <;> first | assumption | contradiction

private theorem base_leaf (ref : Base) {h : Header} {s sp v}
    (placed : Syntax.Placed h.2) (sig : Signature s h)
    (run : expr s h.1.isSome 15 ((formalNames h.2).map (·, SortTy.state)) false (some .state)
      (.mk ref.kind sp) = some v) (state : v.ty = .state) (id : Nat) (st : St) :
    let t := enterBody id h st
    StateLeaf t id (headerKey h) ref.kind (ref.note t (headerKey h)) := by
  cases ref with
  | receiver =>
    have has : h.2.selfParam.isSome = true := by
      by_cases absent : h.2.selfParam.isSome = true
      · exact absent
      have params := sig.2.2
      unfold Params at params
      unfold Base.kind at run
      rw [expr] at run
      simp only [formalNames, absent, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
      split at params
      · rename_i _ empty
        simp [empty] at run
      · rename_i someSelf _
        simp [someSelf] at absent
      · rename_i x t pos _ names
        have ne := placed.param_name (x := x) (t := t) (sp := pos) (by simp [names])
        have no : ("self" == x.text) = false := beq_eq_false_iff_ne.mpr (Ne.symm ne)
        simp [names, List.lookup_cons, no] at run
      · contradiction
    exact .self has (by simp [enterBody, bodyContext, has])
  | named x path =>
    unfold Base.kind at run
    rw [expr] at run
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at run
    obtain ⟨a, resolved, rfl⟩ := run
    change a = SortTy.state at state
    subst a
    have hit : ((formalNames h.2).map (·, SortTy.state)).lookup x.text = some .state := by
      unfold resolveValue at resolved
      dsimp only at resolved
      split at resolved
      · rename_i v hv
        exact hv.trans resolved
      · unfold constructor at resolved
        simp only [List.map_cons, List.map_nil] at resolved
        obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp resolved
        split at rest <;> simp [pure] at rest
    have same : ((formalNames h.2).map (·, Check.Ty.def_ id, Check.Opaque.none)).lookup x.text = some (.def_ id, .none) := by
      generalize formalNames h.2 = names at hit ⊢
      induction names with
      | nil => contradiction
      | cons y ys ih =>
        simp only [List.map_cons, List.lookup_cons] at hit ⊢
        split at hit <;> simp_all
    apply StateLeaf.param
    simp [enterBody, bodyContext, same]

theorem inputs (r : FieldCopy) (ref : Base) {s : Schema} {h : Header} {sp}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (input : BodyInput s h)
    (shape : h.2.body = r.body ref.kind sp) :
    (if r.owner.text = "Self" then h.1.isSome = true else r.owner.text = s.state) ∧
    (∃ sort, s.fields = [(r.field.text, sort)]) ∧
    ∀ id st, let t := enterBody id h st
      StateLeaf t id (headerKey h) ref.kind (ref.note t (headerKey h)) := by
  obtain ⟨t, run, _⟩ := input
  simp only [shape, body, binding, block, List.forIn_cons, List.forIn_nil, Option.mapM_none,
    pure, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨_, ⟨_, ⟨_, _, _, init, _, _, rfl⟩, eq⟩, _, tail, _⟩ := run
  cases eq
  rw [expr] at init
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at init
  obtain ⟨v, base, _, state, _, hit, _⟩ := init
  have isState : v.ty = .state := by
    have test := guarded state
    generalize v.ty = sort at test ⊢
    cases sort <;> first | rfl | contradiction
  unfold term at tail
  rw [expr] at tail
  simp only [record, Option.bind_eq_bind, Option.bind_eq_some_iff] at tail
  obtain ⟨_, owner, _, own, _, count, _⟩ := tail
  simp only [one, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at owner
  obtain ⟨_, _, rfl⟩ := owner
  refine ⟨?_, ?_, base_leaf ref placed sig base isState⟩
  · have test := guarded own
    split <;> rename_i cond <;> simpa [cond] using test
  · have size := (Bool.and_eq_true_iff.mp (guarded count)).1
    simp only [List.length_cons, List.length_nil, beq_iff_eq] at size
    obtain ⟨⟨x, ty⟩, eq⟩ := List.length_eq_one_iff.mp size.symm
    rw [eq, List.lookup_cons] at hit
    split at hit
    · rename_i key
      simp only [beq_iff_eq] at key
      exact ⟨ty, by rw [eq, key]⟩
    · contradiction

/-- The base, projection, local use and returned record each have a
type entry. A named base also has its own resolution before the let. -/
def Recorded (r : FieldCopy) (ref : Base) (id : Nat) (ty : Check.Ty) (h : Header) (t : St) : Prop :=
  let atTy := fun (p : Span) =>
    if lawCopy h.1 h.2 then t.monoTy.get? (headerKey h, 0, p.lo, p.hi)
    else t.tyAt.get? (0, p.lo, p.hi)
  let atRes := fun (p : Span) =>
    if lawCopy h.1 h.2 then t.monoRes.get? (headerKey h, 0, p.lo, p.hi)
    else t.resAt.get? (0, p.lo, p.hi)
  atTy r.base = some (.def_ id) ∧ atTy r.proj = some ty ∧
    atTy r.inner = some ty ∧ atTy r.outer = some (.def_ id) ∧
    atRes r.path = some (.local_ r.x.text) ∧
    match ref with
    | .receiver => True
    | .named x p => atRes p = some (.local_ x.text)

theorem recorded (r : FieldCopy) (ref : Base) {s id h hs st sp}
    (ready : LoopReady s id (h :: hs) st) (shape : h.2.body = r.body ref.kind sp)
    (ty : Check.Ty) : r.Recorded ref id ty h (r.finish ref id ty h st) := by
  have placed := (ready.inputs h (.head _)).1
  unfold body binding term at shape
  obtain ⟨src, early⟩ := placed.let_projection shape
  obtain ⟨base, ends⟩ := src.projection
  have located := placed.tail shape
  have sep := located.one_field.2
  have path := located.field_value
  have b := base.span.2.1
  have p := src.span.2.1
  have n₁ := Nat.ne_of_gt ends
  have n₂ : r.outer.lo ≠ r.base.lo := by omega
  have n₃ : r.outer.lo ≠ r.proj.lo := by omega
  have n₄ : r.inner.lo ≠ r.base.lo := by omega
  have n₅ : r.inner.lo ≠ r.proj.lo := by omega
  have n₆ := Nat.ne_of_lt sep
  have empty {q} (i : Syntax.Inside h.2.span q) :
      (headerKey h, 0, q.lo, q.hi) ∉ st.monoRes := by
    have e := (ready.clear h (.head _) q i).monoRes (headerKey h)
    rw [Std.HashMap.get?_eq_getElem?] at e
    simp [Std.HashMap.mem_iff_isSome_getElem?, e]
  have useEmpty := empty path.pathSpan
  cases ref with
  | receiver =>
    cases syn : lawCopy h.1 h.2 <;>
      simp only [Recorded, finish, Base.note, leaveBody, written, returned, projected, saveType,
        saveLocal, enterBody, syn, ready.scope.plain.cur, Bool.false_eq_true, ↓reduceIte,
        Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insertIfNew,
        beq_iff_eq, Prod.mk.injEq, n₁, n₂, n₃, n₄, n₅, n₆, useEmpty,
        false_and, and_false, not_false_eq_true, and_self]
  | named x q =>
    change Syntax.Located h.2.span (.mk (.path ⟨[x], q⟩) r.base) at base
    have baseEmpty := empty base.pathSpan
    have bq : Syntax.Inside r.base q := base.path_inside
    have pp : Syntax.Inside r.inner r.path := path.path_inside
    unfold Syntax.Inside at bq pp
    have ne : r.path.lo ≠ q.lo := by omega
    cases syn : lawCopy h.1 h.2 <;>
      simp only [Recorded, finish, Base.note, leaveBody, written, returned, projected, saveType,
        saveLocal, enterBody, syn, ready.scope.plain.cur, Bool.false_eq_true, ↓reduceIte,
        Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insertIfNew,
        Std.HashMap.mem_insertIfNew, beq_iff_eq, Prod.mk.injEq, n₁, n₂, n₃, n₄, n₅, n₆,
        useEmpty, baseEmpty, ne, Ne.symm ne, false_and, and_false, not_false_eq_true, and_self,
        or_false]

theorem types (r : FieldCopy) (ref : Base) (id ty h st) :
    (r.finish ref id ty h st).types = st.types := by
  cases ref <;> cases syn : lawCopy h.1 h.2 <;>
    simp [finish, Base.note, leaveBody, written, returned, projected, saveType,
      saveLocal, enterBody, syn]

theorem advance (r : FieldCopy) (ref : Base) {s id h hs st sp ty}
    (ready : LoopReady s id (h :: hs) st)
    (act : h.2.kind = .action) (shape : h.2.body = r.body ref.kind sp)
    (slot : st.types[id]? = some ⟨s.state, .struct [⟨r.field.text, ty⟩]⟩)
    (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (r.finish ref id ty h st) ∧
    r.Recorded ref id ty h (r.finish ref id ty h st) ∧
    LoopReady s id hs (r.finish ref id ty h st) := by
  obtain ⟨placed, input, sig, hit, _⟩ := ready.inputs h (.head _)
  obtain ⟨test, _, leaves⟩ := r.inputs ref placed sig input shape
  have leaf := leaves id st
  have owner : r.Resolves id (enterBody id h st) := by
    unfold Resolves
    split at test <;> rename_i self
    · simp [self, enterBody, bodyContext, receiver, test]
    · rw [ite_eq_right self, test]; exact ready.scope.hit
  have saved := r.recorded ref ready shape ty
  unfold body binding term at shape
  obtain ⟨src, early⟩ := placed.let_projection shape
  obtain ⟨base, ends⟩ := src.projection
  have located := placed.tail shape
  obtain ⟨inner, sep⟩ := located.one_field
  have root := located.span
  refine ⟨?_, saved, ready.copy_tail r leaf base src.span located.field_value.pathSpan inner root ty⟩
  have p := ready.scope.plain
  have plain : PlainScope (enterBody id h st) :=
    ⟨p.cur, p.root, p.subs, p.structs, p.types⟩
  rw [bodyLoop_cons ready.scope sig hit]
  simp only [checkBody, act, Check.stepBlock]
  change h.2.body = r.body ref.kind sp at shape
  rw [shape, show checkDepth = 99990 + 10 from rfl,
    r.step_block_ok 99990 sp (name := s.state) leaf plain owner slot
      (ready.fresh (.head _) base.span) (ready.fresh (.head _) src.span)
      (ready.fresh (.head _) inner) (ready.fresh (.head _) root)
      ends early sep base.span.2.1 src.span.2.1]
  rfl

end FieldCopy

/-- Recover the installed field from the same independently checked
declaration used by both the projection and the record. The suffix
need not be in any of the already proved body classes. -/
theorem recording_projection {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f mo id st, g.files = [f] ∧ Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      declarationRun g f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
      (∀ i : IntRecord, src.layout.fields = [(i.field.text, .int)] →
        st.types[id]? = some ⟨src.layout.state, .struct [⟨i.field.text, .int⟩]⟩) ∧
      ∀ (front : Visits) (h : Header) (rest : List Header) (r : FieldCopy)
        (ref : FieldCopy.Base) (sp : Span),
        f.ast.items.flatMap headers = front.map Sigma.fst ++ h :: rest →
        h.2.kind = .action → h.2.body = r.body ref.kind sp →
        ∃ ty, st.types[id]? = some ⟨src.layout.state, .struct [⟨r.field.text, ty⟩]⟩ ∧
          let mid := r.finish ref id ty h (afterVisits id st front)
          Check.defineCallables.run st = (bodyLoop rest []).run mid ∧
          r.Recorded ref id ty h mid ∧ LoopReady src.layout id rest mid := by
  obtain ⟨f, mo, hf, hm, resolved, defined, calls, st, id, sp, passes, tables,
    declared, specs, _, _, start⟩ := define_consts v
  have hit := declared.owner.hit
  rw [declared.names] at hit
  refine ⟨f, mo, id, st, hf, hm, resolved, passes, start, ?_, ?_⟩
  · intro i fields
    rw [specs.types, declared.types]
    exact i.layout v hf tables hit fields
  intro front h rest r ref span order act shape
  have ready := recording_start v hf start
  rw [order] at ready
  obtain ⟨loop, tail⟩ := LoopReady.prefix front (h :: rest) ready []
  obtain ⟨placed, input, sig, _⟩ := tail.inputs h (.head _)
  obtain ⟨_, fields⟩ := (r.inputs ref placed sig input shape).2.1
  obtain ⟨ty, slot, _⟩ := IntRecord.singleton_layout v hf tables hit fields
  rw [start.traversal, order, loop]
  exact ⟨ty, by rw [specs.types, declared.types, slot],
    r.advance ref tail act shape (by rw [afterVisits_types, specs.types, declared.types, slot]) []⟩

/-- A copy followed by an explicit integer initializer and covered
bodies. The initializer forces the installed field to be Int. -/
theorem define_projection_callables {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) (front back : Visits) (h a : Header)
    (r : FieldCopy) (ref : FieldCopy.Base) (sp : Span) (i : IntRecord) (outer : Span)
    (order : f.ast.items.flatMap headers = front.map Sigma.fst ++ h :: a :: back.map Sigma.fst)
    (act : h.2.kind = .action) (shape : h.2.body = r.body ref.kind sp)
    (init : a.2.kind = .action) (literal : a.2.body = .mk [] i.term outer) :
    ∃ mo id st, Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      declarationRun g f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
      let mid := r.finish ref id .int h (afterVisits id st front)
      r.Recorded ref id .int h mid ∧ LoopReady src.layout id (a :: back.map Sigma.fst) mid ∧
      Check.defineCallables.run st = .ok ([], afterVisits id (i.finish id a mid) back) := by
  obtain ⟨file, mo, id, st, one, hm, resolved, passes, start, ints, step⟩ := recording_projection v
  obtain rfl := List.singleton_inj.mp (one.symm.trans hf)
  obtain ⟨ty, slot, loop, recorded, ready⟩ := step front h _ r ref sp order act shape
  have fields := (i.inputs (ready.inputs a (.head _)).2.1 literal).2
  have installed := ints i fields
  have eq : ty = .int := by
    have same := slot.symm.trans installed
    simp only [Option.some.injEq, TypeDef.mk.injEq, DefKind.struct.injEq, List.cons.injEq,
      Check.Field.mk.injEq] at same
    exact same.2.1.2
  subst ty
  obtain ⟨run, tail⟩ := i.advance ready init literal
    (by rw [FieldCopy.types, afterVisits_types, installed]) []
  refine ⟨mo, id, st, hm, resolved, passes, start, recorded, ready, loop.trans (run.trans ?_)⟩
  exact LoopReady.run_prefix back (rest := []) (by rw [List.append_nil]; exact tail) []

namespace Witness

def copyStep : FieldCopy :=
  ⟨⟨83,87⟩, ident "n" 88, ⟨83,89⟩, ⟨79,80⟩, ⟨79,80⟩, ⟨79,80⟩, ⟨75,90⟩,
    ident "S" 91, ⟨91,92⟩, ⟨95,96⟩, ident "x" 98, ⟨98,99⟩, ⟨98,99⟩, ⟨91,101⟩⟩

def copyInit : IntRecord :=
  ⟨ident "S" 130, ⟨130,131⟩, ident "n" 134, 0, ⟨137,138⟩, ⟨130,140⟩⟩

def copyMethods : ImplItem :=
  { orderedMethods with items := [
    ⟨false, .action, ident "step" 57, receiver 62, [], ty "S" 71,
      copyStep.body .selfValue ⟨73,103⟩, ⟨50,103⟩, []⟩,
    ⟨false, .action, ident "start" 115, none, [], ty "S" 126,
      .mk [] copyInit.term ⟨128,142⟩, ⟨108,142⟩, []⟩,
    ⟨false, .fn, ident "allowed" 150, receiver 158, [], ty "Bool" 167,
      .mk [] (.mk (.unary .not (.mk (.bool false) ⟨175,180⟩)) ⟨174,180⟩) ⟨172,182⟩, ⟨147,182⟩, []⟩,
    ⟨false, .fn, ident "safe" 190, receiver 195, [], ty "Bool" 204,
      .mk [] (.mk (.unary .not (.mk (.unary .not (.mk (.bool true) ⟨213,217⟩)) ⟨212,217⟩))
        ⟨211,217⟩) ⟨209,219⟩, ⟨187,219⟩, []⟩] }

def copyGraph := withMethods copyMethods

def stepHeader : Header := (some copyMethods.ty, copyMethods.items[0]'(by decide))
def initHeader : Header := (some copyMethods.ty, copyMethods.items[1]'(by decide))

def copyPredicates : Visits :=
  [⟨(some copyMethods.ty, copyMethods.items[2]'(by decide)), .predicate rfl
    (outer := ⟨172,182⟩) (nest := .neg ⟨174,180⟩ (.lit false ⟨175,180⟩)) rfl⟩,
   ⟨(some copyMethods.ty, copyMethods.items[3]'(by decide)), .predicate rfl
    (outer := ⟨209,219⟩) (nest := .neg ⟨211,217⟩ (.neg ⟨212,217⟩ (.lit true ⟨213,217⟩))) rfl⟩]

theorem projection_callables :
    ∃ src f mo id st, Valid copyGraph "demo" src ∧ copyGraph.files = [f] ∧
      Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast "demo" = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      declarationRun copyGraph f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
      let mid := copyStep.finish .receiver id .int stepHeader st
      copyStep.Recorded .receiver id .int stepHeader mid ∧
      LoopReady src.layout id (initHeader :: copyPredicates.map Sigma.fst) mid ∧
      Check.defineCallables.run st =
        .ok ([], afterVisits id (copyInit.finish id initHeader mid) copyPredicates) := by
  have valid : ∃ src, Valid copyGraph "demo" src := by
    simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src, v⟩ := valid
  let f := copyGraph.files[0]'(by decide)
  have hf : copyGraph.files = [f] := rfl
  obtain ⟨mo, id, st, run⟩ := define_projection_callables v hf [] copyPredicates
    stepHeader initHeader copyStep .receiver ⟨73,103⟩ copyInit ⟨128,142⟩ rfl rfl rfl rfl rfl
  exact ⟨src, f, mo, id, st, v, hf, run⟩

end Witness
end Pipeline.Surface.Tr.Fragment
