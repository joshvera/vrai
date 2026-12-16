import Pipeline.Surface.Tr.FragmentBodies

/-! # Experimental F0019 / #248, recording and block leaves

The expression checker uses the source span for ordinary recordings and
the callable key as well for synthetic bodies. Both paths carry the exact
resulting state through block scope entry and exit.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

/-- Local conditions at a fresh expression occurrence. Earlier bodies
can already have recorded other spans. -/
structure FreshType (st : St) (key : String) (sp : Span) : Prop where
  record : st.record = true
  mono : st.inMono = false
  within : st.within = some key
  span : st.tyAt.get? (st.cur, sp.lo, sp.hi) = none
  instanceKey : st.monoTy.get? (key, st.cur, sp.lo, sp.hi) = none

def saveType (st : St) (key : String) (sp : Span) (t : Check.Ty) : St :=
  if st.synthetic then
    {st with monoTy := st.monoTy.insert (key, st.cur, sp.lo, sp.hi) t}
  else
    {st with
      typed := st.typed.push (st.units[st.cur]!.path, sp, t)
      tyAt := st.tyAt.insert (st.cur, sp.lo, sp.hi) t}

def saveLocal (st : St) (key : String) (sp : Span) (x : String) : St :=
  if st.synthetic then
    {st with monoRes := st.monoRes.insertIfNew (key, st.cur, sp.lo, sp.hi) (.local_ x),
             resClash := st.afterRes (some key) st.cur sp.lo sp.hi (.local_ x)}
  else
    {st with resAt := st.resAt.insert (st.cur, sp.lo, sp.hi) (.local_ x),
             resClash := st.afterRes none st.cur sp.lo sp.hi (.local_ x)}

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem record_inner {d : Nat} {e : _root_.Surface.Expr} {want : Option Check.Ty}
    {st t : St} {v : V} {key : String}
    (fresh : FreshType t key e.sp)
    (run : (exprBodyAt d e want).run st = .ok (v, t)) :
    (exprInnerAt (d + 1) e want).run st = .ok (v, saveType t key e.sp v.ty) := by
  rw [exprInnerAt]
  dsimp only
  rw [StateT.run_bind, run, ok_bind]
  cases syn : t.synthetic <;>
    simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set, pure_bind,
      fresh.record, fresh.mono, fresh.within, syn, Bool.false_or, Bool.true_and,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Check.unit,
      fresh.span, fresh.instanceKey, saveType] <;> rfl

def mismatch (sp : Span) (name : String) : Check.Diag :=
  let q := s!"`{name}`"
  {span := sp, msg := s!"expected {q}, found {q}"}

theorem compatible_self (t : Check.Ty) : compatible t t = true := by
  rw [compatible.eq_def, ite_eq_left (beq_self_eq_true t)]

theorem bool_refl : (Check.Ty.bool == .bool) = true ∧ compatible .bool .bool = true :=
  ⟨beq_self_eq_true _, compatible_self _⟩

theorem record_refl (id : Nat) :
    (Check.Ty.def_ id == .def_ id) = true ∧ compatible (.def_ id) (.def_ id) = true :=
  ⟨beq_self_eq_true _, compatible_self _⟩

private theorem expected_shape (shape : Opaque) (st : St) (e : _root_.Surface.Expr) (t : Check.Ty)
    (plain : ∀ x, e.k ≠ .set [x]) :
    (expectedV e {ty := t, plain := shape} (some t)).run st = .ok ({ty := t, plain := shape}, st) := by
  have no : needsCoerce t t = false := by rw [needsCoerce.eq_def, ite_eq_left (beq_self_eq_true t)]
  unfold expectedV
  dsimp only
  split
  · rename_i x bad
    exact (plain _ bad).elim
  simp only [expectTy, compatible_self, no, coerce, V.negative,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
    StateT.run_get, pure_bind, Option.map_none, Option.getD_none,
    Bool.and_false, ite_self]
  split <;> first | rfl | split <;> first | rfl | split <;> rfl

private theorem expected_result (st : St) (e : _root_.Surface.Expr) (t : Check.Ty)
    (plain : ∀ x, e.k ≠ .set [x]) :
    (expectedV e {ty := t} (some t)).run st = .ok ({ty := t}, st) :=
  expected_shape .none st e t plain

theorem fresh_bool_step {d : Nat} {e : _root_.Surface.Expr} {want st t key}
    (slot : FreshType t key e.sp) (plain : ∀ x, e.k ≠ .set [x])
    (context : want = none ∨ want = some Check.Ty.bool)
    (run : (exprBodyAt (d + 1) e want).run st = .ok ({ty := .bool}, t)) :
    (exprAt (d + 3) e want).run st = .ok ({ty := .bool}, saveType t key e.sp .bool) ∧
    (exprInnerAt (d + 2) e want).run st = .ok ({ty := .bool}, saveType t key e.sp .bool) := by
  have inner := record_inner slot run
  refine ⟨?_,inner⟩
  rw [exprAt, StateT.run_bind, inner, ok_bind]
  rcases context with rfl | rfl
  · rfl
  · exact expected_result _ _ _ plain

private def pushScope (st : St) : St :=
  {st with body := {st.body with scopes := [] :: st.body.scopes}}

private def popScope (st : St) : St :=
  {st with body := {st.body with scopes := st.body.scopes.tail}}

private theorem scope_run {α : Type} (st : St) (act : Check.M α) :
    (Check.scope act).run st =
      (act.run (pushScope st)).map fun r => (r.1, popScope r.2) := by
  have catch_run {a : Check.M α} {k : Check.Diag → Check.M α} {t : St} :
      (tryCatch a k).run t = tryCatch (a.run t) (fun d => (k d).run t) := rfl
  simp only [Check.scope, enter, leave, StateT.run_bind, StateT.run_modify, pure_bind, catch_run]
  cases eq : act.run (pushScope st) with
  | ok r => cases r; unfold pushScope at eq; rw [eq]; rfl
  | error d => unfold pushScope at eq; rw [eq]; rfl

private theorem fresh_push {st key sp} (fr : FreshType st key sp) :
    FreshType (pushScope st) key sp :=
  ⟨fr.record, fr.mono, fr.within, fr.span, fr.instanceKey⟩

private theorem pop_type (st : St) (key : String) (sp : Span) (t : Check.Ty) :
    popScope (saveType (pushScope st) key sp t) = saveType st key sp t := by
  cases syn : st.synthetic <;> simp [saveType, popScope, pushScope, syn]

theorem inner_bool (d : Nat) (st : St) (key : String) (sp : Span) (b : Bool)
    (fr : FreshType st key sp) :
    (exprInnerAt (d + 2) (.mk (.bool b) sp) (some .bool)).run st =
      .ok ({ty := .bool}, saveType st key sp .bool) := by
  apply record_inner fr
  rw [exprBodyAt] <;> try simp
  rfl

/-- A Boolean leaf is recorded and the outer scope is restored. -/
theorem block_bool_ok (d : Nat) (st : St) (key : String) (sp outer : Span) (b : Bool)
    (fr : FreshType st key sp) :
    (blockAt (d + 4) (.mk [] (.mk (.bool b) sp) outer) (some .bool)).run st =
      .ok ({ty := .bool}, saveType st key sp .bool) := by
  rw [blockAt, scope_run, List.forIn_nil, StateT.run_bind, StateT.run_pure, pure_bind]
  rw [exprAt, StateT.run_bind, StateT.run_bind, inner_bool d _ key sp b (fresh_push fr), ok_bind,
    expected_result _ _ _ (by intro x; simp [Expr.k]), ok_bind, StateT.run_pure]
  exact congrArg (fun t => Except.ok (V.mk .bool .none none none, t)) (pop_type st key sp .bool)

theorem block_bool (d : Nat) (st : St) (key : String) (sp outer : Span) (b : Bool)
    (fr : FreshType st key sp) :
    (blockAt (d + 4) (.mk [] (.mk (.bool b) sp) outer) (some .bool)).run st =
      if Check.Ty.bool == .bool then .ok ({ty := .bool}, saveType st key sp .bool)
      else .error (mismatch sp "Bool") := by
  rw [ite_eq_left bool_refl.1, block_bool_ok d st key sp outer b fr]

/-- A state leaf before expression recording. A named local also records
a resolution at the path span, which can differ from the expression span. -/
inductive StateLeaf (st : St) (id : Nat) (key : String) :
    _root_.Surface.ExprKind → St → Prop where
  | self (has : st.body.hasSelf = true) (ty : st.body.selfTy = .def_ id) :
      StateLeaf st id key .selfValue st
  | param (x : Ident) (p : Span)
      (localTy : (st.body.scopes.findSome? fun sc => sc.lookup x.text) = some (.def_ id, .none)) :
      StateLeaf st id key (.path ⟨[x], p⟩) (saveLocal st key p x.text)

theorem state_inner (d : Nat) {st t : St} {key : String} {id : Nat}
    {k : _root_.Surface.ExprKind} {sp : Span}
    (leaf : StateLeaf st id key k t) (fr : FreshType st key sp) :
    (exprInnerAt (d + 3) (.mk k sp) (some (.def_ id))).run st =
      .ok ({ty := .def_ id}, saveType t key sp (.def_ id)) := by
  cases leaf with
  | self has ty =>
    apply record_inner fr
    rw [exprBodyAt] <;> try simp
    simp only [_root_.Surface.Expr.k]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, has, ty]
    rfl
  | param x p localTy =>
    have fresh : FreshType (saveLocal st key p x.text) key sp := by
      unfold saveLocal
      split <;> exact ⟨fr.record, fr.mono, fr.within, fr.span, fr.instanceKey⟩
    apply record_inner fresh
    rw [exprBodyAt] <;> try simp
    simp only [_root_.Surface.Expr.k]
    rw [pathExprAt]
    simp only [Check.lookup, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, localTy]
    cases syn : st.synthetic <;>
      simp only [noteRes, StateT.run_bind, StateT.run_get, pure_bind, fr.record, fr.mono, syn,
        fr.within, saveLocal] <;> rfl

private theorem push_leaf {st t id key k} (leaf : StateLeaf st id key k t) :
    StateLeaf (pushScope st) id key k (pushScope t) := by
  cases leaf with
  | self has ty => exact .self has ty
  | param x p localTy =>
    have eq : pushScope (saveLocal st key p x.text) = saveLocal (pushScope st) key p x.text := by
      cases syn : st.synthetic <;> simp [pushScope, saveLocal, syn]
    rw [eq]
    exact .param x p localTy

private theorem state_step (d : Nat) {st t id key k sp}
    (leaf : StateLeaf st id key k t) (fr : FreshType st key sp) :
    (stepAt (d + 5) (.mk k sp) (.def_ id)).run st = .ok ((), saveType t key sp (.def_ id)) := by
  have exprRun : (exprAt (d + 4) (.mk k sp) (some (.def_ id))).run st =
      .ok ({ty := .def_ id}, saveType t key sp (.def_ id)) := by
    rw [exprAt, StateT.run_bind, state_inner d leaf fr, ok_bind]
    apply expected_result
    cases leaf <;> simp [Expr.k]
  cases leaf <;> rw [stepAt] <;> simp only [_root_.Surface.Expr.k] <;>
    rw [actionCallAt] <;> simp only [_root_.Surface.Expr.k, StateT.run_bind, StateT.run_pure,
      pure_bind, exprRun] <;> rfl

/-- A step returning the receiver or a named state, including the action-call
probe. The successful state has the outer scopes and the leaf recordings. -/
theorem step_block_state_ok (d : Nat) {st t id key k sp} (outer : Span)
    (leaf : StateLeaf st id key k t) (fr : FreshType st key sp) :
    (stepBlockAt (d + 6) (.mk [] (.mk k sp) outer) (.def_ id)).run st =
      .ok ((), saveType t key sp (.def_ id)) := by
  rw [stepBlockAt, scope_run, List.forIn_nil, StateT.run_bind, StateT.run_pure, pure_bind]
  rw [state_step d (push_leaf leaf) (fresh_push fr)]
  exact congrArg (fun u => Except.ok ((), u)) (pop_type t key sp (.def_ id))

theorem step_block_state (d : Nat) {st t id key k sp} (outer : Span)
    (leaf : StateLeaf st id key k t) (fr : FreshType st key sp) :
    (stepBlockAt (d + 6) (.mk [] (.mk k sp) outer) (.def_ id)).run st =
      if Check.Ty.def_ id == .def_ id then .ok ((), saveType t key sp (.def_ id))
      else .error (mismatch sp t.types[id]!.name) := by
  rw [ite_eq_left (record_refl id).1, step_block_state_ok d outer leaf fr]

/-- Preserve the literal metadata of an Int, including a negated literal.
Neither inference nor an expected Int records a coercion. -/
theorem fresh_int_step {d : Nat} {e : _root_.Surface.Expr} {want st t key lit negLit}
    (slot : FreshType t key e.sp) (plain : ∀ x, e.k ≠ .set [x])
    (context : want = none ∨ want = some Check.Ty.int)
    (run : (exprBodyAt (d + 1) e want).run st = .ok ({ty := .int, lit, negLit}, t)) :
    (exprAt (d + 3) e want).run st =
      .ok ({ty := .int, lit, negLit}, saveType t key e.sp .int) ∧
    (exprInnerAt (d + 2) e want).run st =
      .ok ({ty := .int, lit, negLit}, saveType t key e.sp .int) := by
  have inner := record_inner slot run
  refine ⟨?_,inner⟩
  rw [exprAt, StateT.run_bind, inner, ok_bind]
  rcases context with rfl | rfl
  · rfl
  have no : needsCoerce .int .int = false := by
    rw [needsCoerce.eq_def, ite_eq_left (beq_self_eq_true _)]
  have ne : (Check.Ty.int == .nat) = false := by decide
  unfold expectedV
  dsimp only
  split
  · rename_i x bad
    exact (plain _ bad).elim
  simp only [expectTy, compatible_self, no, coerce, narrowsToNat, ne,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
    pure_bind, Bool.and_false, Bool.false_and]
  split <;> first | rfl | split <;> first | rfl | split <;> rfl

/-- The integer field keeps its literal metadata. An expected Int cannot
trigger fixed-width checking, narrowing to Nat or a coercion recording. -/
theorem int_value_ok (d : Nat) {st : St} {key : String} {sp : Span} (n : Int)
    (fr : FreshType st key sp) :
    (exprAt (d + 3) (.mk (.int n) sp) (some .int)).run st =
      .ok ({ty := .int, lit := some n}, saveType st key sp .int) := by
  refine (fresh_int_step fr (by simp [Expr.k]) (.inr rfl) ?_).1
  rw [exprBodyAt] <;> try simp
  rfl

/-- A singleton explicit field in a record literal. These are just source
labels and spans, independent of resolution and the checker state. -/
structure IntRecord where
  owner : Ident
  path : Span
  field : Ident
  value : Int
  inner : Span
  outer : Span

namespace IntRecord

def term (r : IntRecord) : _root_.Surface.Expr :=
  .mk (.struct ⟨[r.owner], r.path⟩ []
    [(r.field, some (.mk (.int r.value) r.inner))] none) r.outer

def written (r : IntRecord) (id : Nat) (st : St) (key : String) : St :=
  saveType (saveType st key r.inner .int) key r.outer (.def_ id)

def Resolves (r : IntRecord) (id : Nat) (st : St) : Prop :=
  if r.owner.text = "Self" then st.body.owner = some (.def_ id)
  else st.names.get? r.owner.text = some (.def_ id)

theorem struct_ok (r : IntRecord) (d : Nat) {st id key name}
    (plain : PlainScope st) (owner : r.Resolves id st)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct [⟨r.field.text, .int⟩])))
    (fr : FreshType st key r.inner) :
    (structExprAt (d + 4) ⟨[r.owner], r.path⟩ []
      [(r.field, some (.mk (.int r.value) r.inner))] none (some (.def_ id)) r.outer).run st =
      .ok ({ty := .def_ id}, saveType st key r.inner .int) := by
  obtain ⟨lt, atId⟩ := Array.getElem?_eq_some_iff.mp layout
  rw [structExprAt]
  dsimp only
  unfold Resolves at owner
  split at owner
  all_goals
    rename_i isSelf
    simp only [beq_iff_eq, isSelf, ↓reduceIte, scopedPath, scopedPath.go, defOf,
      StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, owner,
      plain.cur, plain.root, plain.structs, String.empty_append, getElem!_pos st.types id lt,
      atId, List.forIn_cons, List.forIn_nil, List.find?_cons, List.find?_nil,
      beq_self_eq_true, List.contains_nil, List.contains_cons, Std.HashMap.contains_empty,
      Bool.false_eq_true, List.isEmpty_nil, Bool.not_true, int_value_ok d r.value fr, ok_bind]
    rfl

private theorem outer_slot {r : IntRecord} {st key}
    (fr : FreshType st key r.outer) (sep : r.outer.lo < r.inner.lo) :
    FreshType (saveType st key r.inner .int) key r.outer := by
  have ne : r.inner.lo ≠ r.outer.lo := Nat.ne_of_gt sep
  unfold saveType
  split <;> refine ⟨fr.record, fr.mono, fr.within, ?_, ?_⟩ <;>
    simp only [Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, ne, false_and, and_false,
      ↓reduceIte, fr.span, fr.instanceKey]

theorem expr_ok (r : IntRecord) (d : Nat) {st id key name}
    (plain : PlainScope st) (owner : r.Resolves id st)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct [⟨r.field.text, .int⟩])))
    (child : FreshType st key r.inner) (root : FreshType st key r.outer)
    (sep : r.outer.lo < r.inner.lo) :
    (exprAt (d + 7) r.term (some (.def_ id))).run st =
      .ok ({ty := .def_ id}, r.written id st key) := by
  have body : (exprBodyAt (d + 5) r.term (some (.def_ id))).run st =
      .ok ({ty := .def_ id}, saveType st key r.inner .int) := by
    unfold term
    rw [exprBodyAt] <;> try solve | simp
    simp only [Expr.k]
    exact r.struct_ok d plain owner layout child
  rw [exprAt, StateT.run_bind, record_inner (outer_slot root sep) body, ok_bind]
  exact expected_result _ _ _ (by simp [term, Expr.k])

/-- The step's action-call probe falls through to expression checking.
The inner scope is removed after recording both the field and the record. -/
theorem step_block_ok (r : IntRecord) (d : Nat) (outer : Span) {st id key name}
    (plain : PlainScope st) (owner : r.Resolves id st)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct [⟨r.field.text, .int⟩])))
    (child : FreshType st key r.inner) (root : FreshType st key r.outer)
    (sep : r.outer.lo < r.inner.lo) :
    (stepBlockAt (d + 9) (.mk [] r.term outer) (.def_ id)).run st =
      .ok ((), r.written id st key) := by
  have inside : PlainScope (pushScope st) :=
    ⟨plain.cur, plain.root, plain.subs, plain.structs, plain.types⟩
  have run := r.expr_ok d (id := id) (name := name) inside owner layout
    (fresh_push child) (fresh_push root) sep
  have step : (stepAt (d + 8) r.term (.def_ id)).run (pushScope st) =
      .ok ((), r.written id (pushScope st) key) := by
    rw [stepAt]
    simp only [term, Expr.k] at run ⊢
    rw [actionCallAt]
    simp only [Expr.k, StateT.run_bind, StateT.run_pure, pure_bind, run]
    rfl
  rw [stepBlockAt, scope_run, List.forIn_nil, StateT.run_bind, StateT.run_pure, pure_bind, step]
  have pop : popScope (r.written id (pushScope st) key) = r.written id st key := by
    cases syn : st.synthetic <;> simp [written, saveType, popScope, pushScope, syn]
  exact congrArg (fun t => Except.ok ((), t)) pop


/-- The path and its expression need not have identical spans. Local
resolution precedes type recording, including on the synthetic path. -/
theorem scalar_local_value (d : Nat) {ty : Check.Ty} {st : St} {key : String} {sp : Span}
    (x : Ident) (p : Span)
    {shape : Opaque} (found : (st.body.scopes.findSome? fun sc => sc.lookup x.text) = some (ty, shape))
    (fr : FreshType st key sp) :
    (exprAt (d + 4) (.mk (.path ⟨[x], p⟩) sp) (some ty)).run st =
      .ok ({ty := ty, plain := shape}, saveType (saveLocal st key p x.text) key sp ty) := by
  have fresh : FreshType (saveLocal st key p x.text) key sp := by
    unfold saveLocal
    split <;> exact ⟨fr.record, fr.mono, fr.within, fr.span, fr.instanceKey⟩
  have inner : (exprInnerAt (d + 3) (.mk (.path ⟨[x], p⟩) sp) (some ty)).run st =
      .ok ({ty := ty, plain := shape}, saveType (saveLocal st key p x.text) key sp ty) := by
    apply record_inner fresh
    rw [exprBodyAt.eq_def]
    simp only [Expr.k]
    rw [pathExprAt]
    simp only [Check.lookup, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, found]
    cases syn : st.synthetic <;>
      simp only [noteRes, StateT.run_bind, StateT.run_get, pure_bind, fr.record, fr.mono, syn,
        fr.within, saveLocal] <;> rfl
  rw [exprAt, StateT.run_bind, inner, ok_bind]
  exact expected_shape shape _ _ _ (by simp [Expr.k])

theorem local_value_ok (d : Nat) {st : St} {key : String} {sp : Span} (x : Ident) (p : Span)
    {shape : Opaque} (found : (st.body.scopes.findSome? fun sc => sc.lookup x.text) = some (.int, shape))
    (fr : FreshType st key sp) :
    (exprAt (d + 4) (.mk (.path ⟨[x], p⟩) sp) (some .int)).run st =
      .ok ({ty := .int, plain := shape}, saveType (saveLocal st key p x.text) key sp .int) :=
  scalar_local_value d x p found fr

def localTerm (r : IntRecord) (x : Ident) (p : Span) : _root_.Surface.Expr :=
  .mk (.struct ⟨[r.owner], r.path⟩ []
    [(r.field, some (.mk (.path ⟨[x], p⟩) r.inner))] none) r.outer

theorem local_expr_ok (r : IntRecord) (d : Nat) (x : Ident) (p : Span) {st id key name}
    (plain : PlainScope st) (owner : r.Resolves id st)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct [⟨r.field.text, .int⟩])))
    {shape : Opaque} (found : (st.body.scopes.findSome? fun sc => sc.lookup x.text) = some (.int, shape))
    (child : FreshType st key r.inner) (root : FreshType st key r.outer)
    (sep : r.outer.lo < r.inner.lo) :
    (exprAt (d + 8) (r.localTerm x p) (some (.def_ id))).run st =
      .ok ({ty := .def_ id}, r.written id (saveLocal st key p x.text) key) := by
  have fresh : FreshType (saveLocal st key p x.text) key r.outer := by
    unfold saveLocal
    split <;> exact ⟨root.record, root.mono, root.within, root.span, root.instanceKey⟩
  have body : (exprBodyAt (d + 6) (r.localTerm x p) (some (.def_ id))).run st =
      .ok ({ty := .def_ id}, saveType (saveLocal st key p x.text) key r.inner .int) := by
    unfold localTerm
    rw [exprBodyAt] <;> try solve | simp
    simp only [Expr.k]
    obtain ⟨lt, atId⟩ := Array.getElem?_eq_some_iff.mp layout
    rw [structExprAt]
    dsimp only
    unfold Resolves at owner
    split at owner
    all_goals
      rename_i isSelf
      simp only [beq_iff_eq, isSelf, ↓reduceIte, scopedPath, scopedPath.go, defOf,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, owner,
        plain.cur, plain.root, plain.structs, String.empty_append, getElem!_pos st.types id lt,
        atId, List.forIn_cons, List.forIn_nil, List.find?_cons, List.find?_nil,
        beq_self_eq_true, List.contains_nil, List.contains_cons, Std.HashMap.contains_empty,
        Bool.false_eq_true, List.isEmpty_nil, Bool.not_true, local_value_ok d x p found child, ok_bind]
      rfl
  rw [exprAt, StateT.run_bind, record_inner (outer_slot fresh sep) body, ok_bind]
  exact expected_result _ _ _ (by simp [localTerm, Expr.k])

end IntRecord

/-- An unannotated integer let followed by a singleton record using
that name. The declaration and use have independent byte positions. -/
structure LocalRecord where
  recd : IntRecord
  x : Ident
  path : Span
  binder : Span
  bindPath : Span
  pat : Span
  lit : Span
  stmt : Span

namespace LocalRecord

def binding (r : LocalRecord) : _root_.Surface.Stmt :=
  .let_ (.mk (.path ⟨[⟨r.x.text, r.binder⟩], r.bindPath⟩) r.pat) none
    (.mk (.int r.recd.value) r.lit) r.stmt

def body (r : LocalRecord) (outer : Span) : _root_.Surface.Block :=
  .mk [r.binding] (r.recd.localTerm r.x r.path) outer

def written (r : LocalRecord) (id : Nat) (st : St) (key : String) : St :=
  let value := saveType st key r.lit .int
  r.recd.written id (saveLocal value key r.path r.x.text) key

private def bound (r : LocalRecord) (st : St) (key : String) : St :=
  {saveType st key r.lit .int with
    body := {st.body with scopes := [(r.x.text, .int, .none)] :: st.body.scopes}}

private theorem bind_run (r : LocalRecord) (d : Nat) {st key} (fr : FreshType st key r.lit) :
    (stepStmtAt (d + 4) r.binding).run (pushScope st) = .ok ((), r.bound st key) := by
  have inner : (exprInnerAt (d + 2) (.mk (.int r.recd.value) r.lit) none).run (pushScope st) =
      .ok ({ty := .int, lit := some r.recd.value}, saveType (pushScope st) key r.lit .int) := by
    apply record_inner (fresh_push fr)
    rw [exprBodyAt] <;> try simp
    rfl
  have value : (exprAt (d + 3) (.mk (.int r.recd.value) r.lit) none).run (pushScope st) =
      .ok ({ty := .int, lit := some r.recd.value}, saveType (pushScope st) key r.lit .int) := by
    rw [exprAt, StateT.run_bind, inner, ok_bind]
    rfl
  unfold binding
  rw [stepStmtAt]
  simp only [Expr.k, Option.mapM_none, StateT.run_bind, pure_bind]
  rw [actionCallAt]
  simp only [Expr.k, StateT.run_pure, pure_bind, StateT.run_bind, value, ok_bind]
  rw [letPatternAt]
  cases syn : st.synthetic <;>
    simp [pathText, Check.bind, bound, saveType, pushScope, syn, StateT.run_modify] <;> rfl

private theorem fresh_bound (r : LocalRecord) {st key sp}
    (fr : FreshType st key sp) (sep : r.lit.lo < sp.lo) : FreshType (r.bound st key) key sp := by
  have ne := Nat.ne_of_lt sep
  unfold bound saveType
  split <;> refine ⟨fr.record, fr.mono, fr.within, ?_, ?_⟩ <;>
    simp only [Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, ne, false_and, and_false,
      ↓reduceIte, fr.span, fr.instanceKey]

/-- Bind in the fresh block scope, resolve the field there, and remove
the scope. All earlier scopes (including a shadowed name) survive. -/
theorem step_block_ok (r : LocalRecord) (d : Nat) (outer : Span) {st id key name}
    (plain : PlainScope st) (owner : r.recd.Resolves id st)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct [⟨r.recd.field.text, .int⟩])))
    (lit : FreshType st key r.lit) (child : FreshType st key r.recd.inner)
    (root : FreshType st key r.recd.outer)
    (early : r.lit.lo < r.recd.outer.lo) (sep : r.recd.outer.lo < r.recd.inner.lo) :
    (stepBlockAt (d + 10) (r.body outer) (.def_ id)).run st =
      .ok ((), r.written id st key) := by
  have ready : PlainScope (r.bound st key) ∧ r.recd.Resolves id (r.bound st key) ∧
      (r.bound st key).types[id]? = some (TypeDef.mk name (.struct [⟨r.recd.field.text, .int⟩])) := by
    unfold bound saveType
    split <;> exact ⟨⟨plain.cur, plain.root, plain.subs, plain.structs, plain.types⟩, owner, layout⟩
  have lookup : ((r.bound st key).body.scopes.findSome? fun sc => sc.lookup r.x.text) =
      some (.int, .none) := by simp [bound]
  have run := r.recd.local_expr_ok d r.x r.path ready.1 ready.2.1 ready.2.2 lookup
    (r.fresh_bound child (Nat.lt_trans early sep)) (r.fresh_bound root early) sep
  have step : (stepAt (d + 9) (r.recd.localTerm r.x r.path) (.def_ id)).run (r.bound st key) =
      .ok ((), r.recd.written id (saveLocal (r.bound st key) key r.path r.x.text) key) := by
    rw [stepAt]
    simp only [IntRecord.localTerm, Expr.k] at run ⊢
    rw [actionCallAt]
    simp only [Expr.k, StateT.run_bind, StateT.run_pure, pure_bind, run]
    rfl
  have pop : popScope (r.recd.written id (saveLocal (r.bound st key) key r.path r.x.text) key) =
      r.written id st key := by
    cases syn : st.synthetic <;>
      simp [popScope, written, bound, IntRecord.written, saveLocal, saveType, syn]
  unfold body
  rw [stepBlockAt, scope_run]
  simp only [List.forIn_cons, List.forIn_nil, StateT.run_bind, StateT.run_pure,
    r.bind_run (d + 5) lit, ok_bind, pure_bind, step]
  exact congrArg (fun t => Except.ok ((), t)) pop

end LocalRecord


/-- A receiver or named state used without an expected type, as in
the base of a projection. A named state's resolution is part of t. -/
theorem state_value_ok (d : Nat) {st t id key k sp}
    (leaf : StateLeaf st id key k t) (fr : FreshType st key sp) :
    (exprAt (d + 4) (.mk k sp) none).run st =
      .ok ({ty := .def_ id}, saveType t key sp (.def_ id)) := by
  have inner : (exprInnerAt (d + 3) (.mk k sp) none).run st =
      .ok ({ty := .def_ id}, saveType t key sp (.def_ id)) := by
    cases leaf with
    | self has ty =>
      apply record_inner fr
      rw [exprBodyAt] <;> try simp
      simp only [Expr.k, StateT.run_bind, StateT.run_get, pure_bind, has, ty]
      rfl
    | param x p hit =>
      have fresh : FreshType (saveLocal st key p x.text) key sp := by
        unfold saveLocal
        split <;> exact ⟨fr.record, fr.mono, fr.within, fr.span, fr.instanceKey⟩
      apply record_inner fresh
      rw [exprBodyAt] <;> try simp
      simp only [Expr.k]
      rw [pathExprAt]
      simp only [Check.lookup, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hit]
      cases syn : st.synthetic <;>
        simp only [noteRes, StateT.run_bind, StateT.run_get, pure_bind, fr.record, fr.mono,
          syn, fr.within, saveLocal] <;> rfl
  rw [exprAt, StateT.run_bind, inner, ok_bind]
  rfl

private theorem fresh_end {st key sp base ty} (fr : FreshType st key sp)
    (sep : base.hi < sp.hi) : FreshType (saveType st key base ty) key sp := by
  have ne := Nat.ne_of_lt sep
  unfold saveType
  split <;> refine ⟨fr.record, fr.mono, fr.within, ?_, ?_⟩ <;>
    simp only [Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, ne, and_false,
      ↓reduceIte, fr.span, fr.instanceKey]

/-- Read any declared field. No derived-field lookup or resolution
record is made for the field name itself. -/
theorem projection_ok (d : Nat) {st t id key k base sp name fs ty} (field : Ident)
    (leaf : StateLeaf st id key k t)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct fs)))
    (found : fs.find? (·.name == field.text) = some ⟨field.text, ty⟩)
    (child : FreshType st key base) (root : FreshType st key sp) (sep : base.hi < sp.hi) :
    (exprAt (d + 7) (.mk (.field (.mk k base) field) sp) none).run st =
      .ok ({ty, plain := t.plainFields.getD (id, field.text) .none},
        saveType (saveType t key base (.def_ id)) key sp ty) := by
  have fresh : FreshType t key sp ∧ t.types = st.types := by
    cases leaf with
    | self => exact ⟨root, rfl⟩
    | param =>
      unfold saveLocal
      split <;> exact ⟨⟨root.record, root.mono, root.within, root.span, root.instanceKey⟩, rfl⟩
  let u := saveType t key base (.def_ id)
  have table : u.types = st.types := by
    unfold u saveType
    split <;> exact fresh.2
  have slot : u.types[id]? = some (TypeDef.mk name (.struct fs)) := by rw [table, layout]
  obtain ⟨lt, atId⟩ := Array.getElem?_eq_some_iff.mp slot
  unfold u at lt atId
  have inner : (exprInnerAt (d + 6) (.mk (.field (.mk k base) field) sp) none).run st =
      .ok ({ty, plain := t.plainFields.getD (id, field.text) .none}, saveType u key sp ty) := by
    apply record_inner (fresh_end fresh.1 sep)
    rw [exprBodyAt] <;> try simp
    simp only [Expr.k, StateT.run_bind, state_value_ok d leaf child, ok_bind, structFields,
      defOf, StateT.run_get, StateT.run_pure, pure_bind,
      getElem!_pos (saveType t key base (.def_ id)).types id lt, atId, found]
    unfold saveType
    split <;> rfl
  rw [exprAt, StateT.run_bind, inner, ok_bind]
  rfl


/-- One projection bound by an unannotated let and returned in the
same field. The read and write labels have distinct source positions. -/
structure FieldCopy where
  base : Span
  field : Ident
  proj : Span
  binder : Span
  bindPath : Span
  pat : Span
  stmt : Span
  owner : Ident
  ownerPath : Span
  label : Span
  x : Ident
  path : Span
  inner : Span
  outer : Span

namespace FieldCopy

def binding (r : FieldCopy) (k : _root_.Surface.ExprKind) : _root_.Surface.Stmt :=
  .let_ (.mk (.path ⟨[⟨r.x.text, r.binder⟩], r.bindPath⟩) r.pat) none
    (.mk (.field (.mk k r.base) r.field) r.proj) r.stmt

def term (r : FieldCopy) : _root_.Surface.Expr :=
  .mk (.struct ⟨[r.owner], r.ownerPath⟩ []
    [(⟨r.field.text, r.label⟩, some (.mk (.path ⟨[r.x], r.path⟩) r.inner))] none) r.outer

def body (r : FieldCopy) (k : _root_.Surface.ExprKind) (sp : Span) : _root_.Surface.Block :=
  .mk [r.binding k] r.term sp

def Resolves (r : FieldCopy) (id : Nat) (st : St) : Prop :=
  if r.owner.text = "Self" then st.body.owner = some (.def_ id)
  else st.names.get? r.owner.text = some (.def_ id)

def projected (r : FieldCopy) (id : Nat) (ty : Check.Ty) (t : St) (key : String) : St :=
  saveType (saveType t key r.base (.def_ id)) key r.proj ty

def returned (r : FieldCopy) (id : Nat) (ty : Check.Ty) (t : St) (key : String) : St :=
  saveType (saveType (saveLocal t key r.path r.x.text) key r.inner ty) key r.outer (.def_ id)

def written (r : FieldCopy) (id : Nat) (ty : Check.Ty) (t : St) (key : String) : St :=
  r.returned id ty (r.projected id ty t key) key

private def bound (r : FieldCopy) (id : Nat) (ty : Check.Ty) (t : St) (key : String) : St :=
  {r.projected id ty t key with
    body := {t.body with scopes := [(r.x.text, ty, t.plainFields.getD (id, r.field.text) .none)] :: t.body.scopes}}

private theorem bind_run (r : FieldCopy) (d : Nat) {st t id key k name ty}
    (leaf : StateLeaf st id key k t)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct [⟨r.field.text, ty⟩])))
    (base : FreshType st key r.base) (proj : FreshType st key r.proj)
    (sep : r.base.hi < r.proj.hi) :
    (stepStmtAt (d + 8) (r.binding k)).run (pushScope st) =
      .ok ((), r.bound id ty t key) := by
  have value := projection_ok d r.field (name := name) (ty := ty) (push_leaf leaf) layout
    (by simp) (fresh_push base) (fresh_push proj) sep
  unfold binding
  rw [stepStmtAt]
  simp only [Expr.k, Option.mapM_none, StateT.run_bind, pure_bind]
  rw [actionCallAt]
  simp only [Expr.k, StateT.run_pure, pure_bind, StateT.run_bind, value, ok_bind]
  rw [letPatternAt]
  cases syn : t.synthetic <;>
    simp [pathText, Check.bind, bound, projected, saveType, pushScope, syn, StateT.run_modify] <;> rfl

private theorem fresh_other {st key sp p ty} (fr : FreshType st key sp) (ne : p.lo ≠ sp.lo) :
    FreshType (saveType st key p ty) key sp := by
  unfold saveType
  split <;> refine ⟨fr.record, fr.mono, fr.within, ?_, ?_⟩ <;>
    simp only [Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, ne, false_and, and_false,
      ↓reduceIte, fr.span, fr.instanceKey]

private theorem result_run (r : FieldCopy) (d : Nat) {st id key name ty}
    (plain : PlainScope st) (owner : r.Resolves id st)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct [⟨r.field.text, ty⟩])))
    {shape : Opaque} (found : (st.body.scopes.findSome? fun sc => sc.lookup r.x.text) = some (ty, shape))
    (child : FreshType st key r.inner) (root : FreshType st key r.outer)
    (sep : r.outer.lo < r.inner.lo) :
    (exprAt (d + 8) r.term (some (.def_ id))).run st =
      .ok ({ty := .def_ id}, r.returned id ty st key) := by
  have fresh : FreshType (saveLocal st key r.path r.x.text) key r.outer := by
    unfold saveLocal
    split <;> exact ⟨root.record, root.mono, root.within, root.span, root.instanceKey⟩
  have result : (exprBodyAt (d + 6) r.term (some (.def_ id))).run st =
      .ok ({ty := .def_ id}, saveType (saveLocal st key r.path r.x.text) key r.inner ty) := by
    unfold term
    rw [exprBodyAt] <;> try solve | simp
    simp only [Expr.k]
    obtain ⟨lt, atId⟩ := Array.getElem?_eq_some_iff.mp layout
    rw [structExprAt]
    dsimp only
    unfold Resolves at owner
    split at owner
    all_goals
      rename_i isSelf
      simp only [beq_iff_eq, isSelf, ↓reduceIte, scopedPath, scopedPath.go, defOf,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, owner,
        plain.cur, plain.root, plain.structs, String.empty_append, getElem!_pos st.types id lt,
        atId, List.forIn_cons, List.forIn_nil, List.find?_cons, List.find?_nil,
        beq_self_eq_true, List.contains_nil, List.contains_cons, Std.HashMap.contains_empty,
        Bool.false_eq_true, List.isEmpty_nil, Bool.not_true,
        IntRecord.scalar_local_value d r.x r.path found child, ok_bind]
      rfl
  have last := fresh_other (p := r.inner) (ty := ty) fresh (Nat.ne_of_gt sep)
  rw [exprAt, StateT.run_bind, record_inner last result, ok_bind]
  exact expected_result _ _ _ (by simp [term, Expr.k])

/-- Both state references check before binding, even if the binder
shadows the parameter. No restriction on the installed field type. -/
theorem step_block_ok (r : FieldCopy) (d : Nat) (sp : Span) {st t id key k name ty}
    (leaf : StateLeaf st id key k t) (plain : PlainScope st) (owner : r.Resolves id st)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct [⟨r.field.text, ty⟩])))
    (base : FreshType st key r.base) (proj : FreshType st key r.proj)
    (child : FreshType st key r.inner) (root : FreshType st key r.outer)
    (ends : r.base.hi < r.proj.hi) (early : r.proj.hi ≤ r.outer.lo)
    (sep : r.outer.lo < r.inner.lo) (b : r.base.lo < r.base.hi) (p : r.proj.lo < r.proj.hi) :
    (stepBlockAt (d + 10) (r.body k sp) (.def_ id)).run st =
      .ok ((), r.written id ty t key) := by
  have ready : PlainScope (r.bound id ty t key) ∧ r.Resolves id (r.bound id ty t key) ∧
      (r.bound id ty t key).types[id]? = some (TypeDef.mk name (.struct [⟨r.field.text, ty⟩])) := by
    obtain ⟨scope, own, slot⟩ : PlainScope t ∧ r.Resolves id t ∧ t.types = st.types := by
      cases leaf with
      | self => exact ⟨plain, owner, rfl⟩
      | param =>
        unfold saveLocal
        split <;> exact ⟨⟨plain.cur, plain.root, plain.subs, plain.structs, plain.types⟩, owner, rfl⟩
    rw [← slot] at layout
    cases syn : t.synthetic <;>
      simp only [bound, projected, saveType, syn, Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨⟨scope.cur, scope.root, scope.subs, scope.structs, scope.types⟩, own, layout⟩
  have fresh {q : Span} (fr : FreshType st key q) (le : r.outer.lo ≤ q.lo) :
      FreshType (r.bound id ty t key) key q := by
    have fr' : FreshType t key q := by
      cases leaf with
      | self => exact fr
      | param =>
        unfold saveLocal
        split <;> exact ⟨fr.record, fr.mono, fr.within, fr.span, fr.instanceKey⟩
    have after : FreshType (r.projected id ty t key) key q :=
      fresh_other (fresh_other fr' (by omega)) (by omega)
    exact ⟨after.record, after.mono, after.within, after.span, after.instanceKey⟩
  have run := r.result_run d (shape := t.plainFields.getD (id, r.field.text) .none)
    ready.1 ready.2.1 ready.2.2 (by simp [bound])
    (fresh child (Nat.le_of_lt sep)) (fresh root (Nat.le_refl _)) sep
  have step : (stepAt (d + 9) r.term (.def_ id)).run (r.bound id ty t key) =
      .ok ((), r.returned id ty (r.bound id ty t key) key) := by
    rw [stepAt]
    simp only [term, Expr.k] at run ⊢
    rw [actionCallAt]
    simp only [Expr.k, StateT.run_bind, StateT.run_pure, pure_bind, run]
    rfl
  have pop : popScope (r.returned id ty (r.bound id ty t key) key) = r.written id ty t key := by
    cases syn : t.synthetic <;>
      simp [popScope, written, bound, returned, projected, saveLocal, saveType, syn]
  unfold body
  rw [stepBlockAt, scope_run]
  simp only [List.forIn_cons, List.forIn_nil, StateT.run_bind, StateT.run_pure,
    r.bind_run (d + 1) leaf layout base proj ends, ok_bind, pure_bind, step]
  exact congrArg (fun u => Except.ok ((), u)) pop

end FieldCopy

/-- The arm scope in an action match is also lexical on the error path. -/
theorem arm_scope {α : Type} (st : St) (act : Check.M α) :
    (Check.scope act).run st =
      (act.run {st with body := {st.body with scopes := [] :: st.body.scopes}}).map fun r =>
        (r.1, {r.2 with body := {r.2.body with scopes := r.2.body.scopes.tail}}) :=
  scope_run st act

/-- Reduce an action with an arbitrary tail to the step under the
projection binding. Preserve the outcome, including a diagnostic. -/
theorem FieldCopy.let_step (r : FieldCopy) (d : Nat) (sp : Span) (e : _root_.Surface.Expr)
    {st t id key k name ty} (leaf : StateLeaf st id key k t)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct [⟨r.field.text, ty⟩])))
    (base : FreshType st key r.base) (proj : FreshType st key r.proj)
    (ends : r.base.hi < r.proj.hi) :
    (stepBlockAt (d + 9) (.mk [r.binding k] e sp) (.def_ id)).run st =
      let after := r.projected id ty t key
      let localState := {after with body := {t.body with scopes := [(r.x.text, ty, t.plainFields.getD (id, r.field.text) .none)] :: t.body.scopes}}
      ((stepAt (d + 8) e (.def_ id)).run localState).map fun u =>
        ((), {u.2 with body := {u.2.body with scopes := u.2.body.scopes.tail}}) := by
  rw [stepBlockAt, scope_run]
  simp only [List.forIn_cons, List.forIn_nil, StateT.run_bind, StateT.run_pure,
    r.bind_run d leaf layout base proj ends, ok_bind, pure_bind]
  rfl

/-- In an ordinary action a bare constructor has no expected type.
Local and constant lookup precede its unique unqualified owner. -/
theorem bare_tag (d : Nat) {st : St} {key sp id i name cs} (x : Ident) (p : Span)
    (plain : PlainScope st) (ordinary : st.synthetic = false)
    (action : st.body.ctx = .action)
    (free : (st.body.scopes.findSome? fun sc => sc.lookup x.text) = none)
    (empty : st.consts.contains x.text = false)
    (other : x.text ≠ "None" ∧ x.text ≠ "Some")
    (hit : st.ctors.get? x.text = some [(id, i)])
    (layout : st.types[id]? = some (TypeDef.mk name (.variant cs)))
    (tag : cs[i]? = some (Check.Ctor.mk x.text [])) (fr : FreshType st key sp) :
    (exprAt (d + 5) (.mk (.path ⟨[x], p⟩) sp) none).run st =
      .ok ({ty := .def_ id}, saveType
        {st with resAt := st.resAt.insert (0, p.lo, p.hi) (.ctor (.def_ id) i),
                 resClash := st.afterRes none 0 p.lo p.hi (.ctor (.def_ id) i)}
        key sp (.def_ id)) := by
  obtain ⟨lt, slot⟩ := Array.getElem?_eq_some_iff.mp layout
  obtain ⟨bound, atI⟩ := List.getElem?_eq_some_iff.mp tag
  rw [exprAt, StateT.run_bind]
  suffices run : (exprInnerAt (d + 4) (.mk (.path ⟨[x], p⟩) sp) none).run st =
      .ok ({ty := .def_ id}, saveType
        {st with resAt := st.resAt.insert (0, p.lo, p.hi) (.ctor (.def_ id) i),
                 resClash := st.afterRes none 0 p.lo p.hi (.ctor (.def_ id) i)}
        key sp (.def_ id)) by rw [run, ok_bind]; rfl
  have fresh : FreshType
      {st with resAt := st.resAt.insert (0, p.lo, p.hi) (.ctor (.def_ id) i),
               resClash := st.afterRes none 0 p.lo p.hi (.ctor (.def_ id) i)} key sp :=
    ⟨fr.record, fr.mono, fr.within, fr.span, fr.instanceKey⟩
  apply record_inner fresh
  rw [exprBodyAt.eq_def]
  simp only [Expr.k]
  simp only [pathExprAt, resolveCtorAt]
  simp only [Check.lookup, scopedPath, scopedPath.go, StateT.run_bind, StateT.run_get,
    StateT.run_pure, pure_bind, free, plain.cur, plain.root, String.empty_append, empty,
    action, ctxIsModelConst, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr other.1,
    beq_eq_false_iff_ne.mpr other.2,
    hit, variantCtors, defOf, getElem!_pos st.types id lt, slot, Option.getD_some,
    getElem!_pos cs i bound, atI, List.isEmpty_nil, Bool.not_true, noteRes,
    fr.record, fr.mono, ordinary, Bool.false_or]
  rfl

/-- The right-hand literal in an integer comparison is checked by
pairRhs, which uses the sibling type and keeps the literal metadata. -/
theorem int_pair_rhs (d : Nat) {st key sp} (n : Int) (fr : FreshType st key sp)
    (shape : Opaque := .none) :
    (pairRhsAt (d + 3) {ty := .int, plain := shape} (.mk (.int n) sp)).run st =
      .ok (({ty := .int, plain := shape}, {ty := .int, lit := some n}), saveType st key sp .int) := by
  have inner : (exprInnerAt (d + 2) (.mk (.int n) sp) (some .int)).run st =
      .ok ({ty := .int, lit := some n}, saveType st key sp .int) := by
    apply record_inner fr
    rw [exprBodyAt] <;> try simp
    rfl
  have sib : siblingTy .int = .int := by rw [siblingTy.eq_def]
  have no : needsCoerce .int .int = false := by
    rw [needsCoerce.eq_def, ite_eq_left (beq_self_eq_true _)]
  rw [pairRhsAt]
  simp only [sib, StateT.run_bind, inner, ok_bind, pairCheckedV, expectTy,
    compatible_self, no, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A state field on the left and an integer literal on the right.
The root can start with the base and end with the literal. -/
structure FieldLt where
  base : Span
  field : Ident
  proj : Span
  value : Int
  rhs : Span
  root : Span

namespace FieldLt

def term (r : FieldLt) (k : _root_.Surface.ExprKind) : _root_.Surface.Expr :=
  .mk (.binary .lt (.mk (.field (.mk k r.base) r.field) r.proj)
    (.mk (.int r.value) r.rhs)) r.root

def written (r : FieldLt) (id : Nat) (st : St) (key : String) : St :=
  let lhs := saveType (saveType st key r.base (.def_ id)) key r.proj .int
  saveType (saveType lhs key r.rhs .int) key r.root .bool

structure Slots (r : FieldLt) (st : St) (key : String) : Prop where
  base : FreshType st key r.base
  proj : FreshType st key r.proj
  rhs : FreshType st key r.rhs
  root : FreshType st key r.root
  baseEnd : r.base.hi < r.proj.hi
  rightEnd : r.proj.hi < r.rhs.hi
  rootEnd : r.proj.hi < r.root.hi
  starts : r.root.lo < r.rhs.lo

private theorem fresh_leaf {st t id key k sp} (leaf : StateLeaf st id key k t)
    (fr : FreshType st key sp) : FreshType t key sp := by
  cases leaf with
  | self => exact fr
  | param =>
    unfold saveLocal
    split <;> exact ⟨fr.record, fr.mono, fr.within, fr.span, fr.instanceKey⟩

private theorem pair (r : FieldLt) (d : Nat) {st t id key k name fs}
    (leaf : StateLeaf st id key k t)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct fs)))
    (found : fs.find? (·.name == r.field.text) = some ⟨r.field.text, .int⟩)
    (slots : r.Slots st key) :
    let lhs := saveType (saveType t key r.base (.def_ id)) key r.proj .int
    (pairAt (d + 8) (.mk (.field (.mk k r.base) r.field) r.proj)
      (.mk (.int r.value) r.rhs)).run st =
      .ok (({ty := .int, plain := t.plainFields.getD (id, r.field.text) .none},
        {ty := .int, lit := some r.value}), saveType lhs key r.rhs .int) := by
  have fresh := fresh_leaf leaf slots.rhs
  have left := projection_ok d r.field leaf layout found slots.base slots.proj slots.baseEnd
  have right := int_pair_rhs (d + 4) (st := saveType (saveType t key r.base (.def_ id))
    key r.proj .int) r.value (fresh_end
      (fresh_end fresh (Nat.lt_trans slots.baseEnd slots.rightEnd)) slots.rightEnd)
    (t.plainFields.getD (id, r.field.text) .none)
  rw [pairAt]
  simp only [untypedLiteral, Check.needsContext, show checkDepth = 99999 + 1 from rfl,
    needsContextAt, Expr.k, StateT.run_bind, pure_bind, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, left, ok_bind, right]

/-- The comparison is also usable in inference mode and as a right operand. -/
theorem comparison_body (r : FieldLt) (d : Nat) {st t id key k name fs}
    (leaf : StateLeaf st id key k t)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct fs)))
    (found : fs.find? (·.name == r.field.text) = some ⟨r.field.text, .int⟩)
    (slots : r.Slots st key)
    {want : Option Check.Ty} :
    (exprBodyAt (d + 11) (r.term k) want).run st =
      .ok ({ty := .bool}, saveType (saveType (saveType t key r.base (.def_ id))
        key r.proj .int) key r.rhs .int) := by
  unfold term
  rw [exprBodyAt.eq_def]
  simp only [Expr.k]
  simp only [binaryAt.eq_def, defaultBinaryAt.eq_def]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
    r.pair d leaf layout found slots, ok_bind]
  rw [binaryValuesAt]
  rfl

theorem expr_ok (r : FieldLt) (d : Nat) {st t id key k name fs}
    (leaf : StateLeaf st id key k t)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct fs)))
    (found : fs.find? (·.name == r.field.text) = some ⟨r.field.text, .int⟩)
    (slots : r.Slots st key) :
    (exprAt (d + 13) (r.term k) (some .bool)).run st =
      .ok ({ty := .bool}, r.written id t key) := by
  have fresh := fresh_leaf leaf slots.root
  let lhs := saveType (saveType t key r.base (.def_ id)) key r.proj .int
  have last : FreshType (saveType lhs key r.rhs .int) key r.root :=
    FieldCopy.fresh_other (fresh_end
      (fresh_end fresh (Nat.lt_trans slots.baseEnd slots.rootEnd)) slots.rootEnd)
      (Nat.ne_of_gt slots.starts)
  have body := r.comparison_body d (want := some .bool) leaf layout found slots
  rw [exprAt, StateT.run_bind, record_inner last body, ok_bind]
  exact expected_result _ _ _ (by simp [term, Expr.k])

theorem block_ok (r : FieldLt) (d : Nat) (outer : Span) {st t id key k name fs}
    (leaf : StateLeaf st id key k t)
    (layout : st.types[id]? = some (TypeDef.mk name (.struct fs)))
    (found : fs.find? (·.name == r.field.text) = some ⟨r.field.text, .int⟩)
    (slots : r.Slots st key) :
    (blockAt (d + 14) (.mk [] (r.term k) outer) (some .bool)).run st =
      .ok ({ty := .bool}, r.written id t key) := by
  have run := r.expr_ok d (name := name) (fs := fs) (push_leaf leaf) layout found
    ⟨fresh_push slots.base, fresh_push slots.proj, fresh_push slots.rhs,
      fresh_push slots.root, slots.baseEnd, slots.rightEnd, slots.rootEnd, slots.starts⟩
  rw [blockAt, scope_run, List.forIn_nil, StateT.run_bind, StateT.run_pure, pure_bind,
    StateT.run_bind, run, ok_bind, StateT.run_pure]
  have pop : popScope (r.written id (pushScope t) key) = r.written id t key := by
    cases syn : t.synthetic <;> simp [written, saveType, pushScope, popScope, syn]
  exact congrArg (fun u => Except.ok (V.mk .bool .none none none, u)) pop

end FieldLt

end Pipeline.Surface.Tr.Fragment
