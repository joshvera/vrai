import Pipeline.Surface.Tr.FragmentBoolNest

/-! # Experimental F0019 / #248, recordings across callable bodies

Use file order, including the order within each impl, to keep every
unvisited declaration's range clear. Keys include both byte positions.
No assumption about a name avoiding the synthetic recording path is needed.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

private theorem header_functions (xs : List _root_.Surface.Item) :
    (xs.flatMap headers).map Prod.snd = xs.flatMap Syntax.functions := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, ih, List.flatMap_cons]
    cases x <;> simp [headers, Syntax.functions, Function.comp_def]

theorem header_ranges {g : Graph} (ok : wellFormed g) {f : SourceFile} (hf : g.files = [f]) :
    (∀ h ∈ f.ast.items.flatMap headers, Syntax.Placed h.2) ∧
    (f.ast.items.flatMap headers).Pairwise fun h k => h.2.span.hi ≤ k.2.span.lo := by
  have order := Syntax.function_ranges ok hf
  rw [← header_functions, List.pairwise_map] at order
  exact ⟨fun h mem => order.1 _ (List.mem_map_of_mem mem), order.2⟩

theorem BoolNest.inside {e spans} (nest : BoolNest e spans)
    {outer} (ok : Syntax.Located outer e) : ∀ sp ∈ spans, Syntax.Inside outer sp := by
  induction nest with
  | lit => exact List.forall_mem_singleton.mpr ok.span
  | neg _ _ ih => exact List.forall_mem_cons.mpr ⟨ok.span, ih ok.unary⟩
  | group _ _ _ ih => exact List.forall_mem_cons.mpr ⟨ok.span, ih ok.group⟩

/-- Both recording paths are empty at this position in the root unit,
even for a path whose resolution and type use the same byte range. -/
structure Vacant (st : St) (p : Span) : Prop where
  ty : st.tyAt.get? (0, p.lo, p.hi) = none
  res : st.resAt.get? (0, p.lo, p.hi) = none
  monoTy : ∀ k, st.monoTy.get? (k, 0, p.lo, p.hi) = none
  monoRes : ∀ k, st.monoRes.get? (k, 0, p.lo, p.hi) = none

/-- A loop invariant for the unvisited suffix. The earlier trace can be
nonempty. No checker result is part of this predicate. -/
structure LoopReady (s : Schema) (id : Nat) (hs : List Header) (st : St) : Prop where
  scope : RecordScope s id st
  pending : st.pending = []
  record : st.record = true
  mono : st.inMono = false
  ordered : hs.Pairwise fun h k => h.2.span.hi ≤ k.2.span.lo
  inputs : ∀ h ∈ hs, Syntax.Placed h.2 ∧ BodyInput s h ∧ Signature s h ∧
    st.callables.get? (headerKey h) = some (callable id h.2) ∧
    st.fnDefs.get? (headerKey h) = some (h.2, 0)
  clear : ∀ h ∈ hs, ∀ p, Syntax.Inside h.2.span p → Vacant st p

theorem recording_start {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) {id st}
    (start : BodyStart src.layout f.ast.items id st) :
    LoopReady src.layout id (f.ast.items.flatMap headers) st := by
  obtain ⟨placed, pairs⟩ := header_ranges v.2.1 hf
  have fresh := start.fresh
  refine ⟨start.owner, start.pending, fresh.record, fresh.inMono, pairs,
    fun h mem => ⟨placed h mem, start.inputs h mem⟩, ?_⟩
  intro h mem p _
  constructor <;> simp [fresh.types, fresh.names, fresh.monoTypes, fresh.monoNames]

namespace LoopReady
variable {s : Schema} {id : Nat} {hs : List Header} {h : Header} {st : St}

theorem fresh (ready : LoopReady s id hs st) (mem : h ∈ hs) {p : Span}
    (inside : Syntax.Inside h.2.span p) :
    FreshType (enterBody id h st) (headerKey h) p := by
  have empty := ready.clear h mem p inside
  refine ⟨ready.record, ready.mono, rfl, ?_, ?_⟩
  · simp only [enterBody, ready.scope.plain.cur, empty.ty]
  · simp only [enterBody, ready.scope.plain.cur, empty.monoTy]

/-- The weaker active-table condition for Boolean bodies follows from
full freshness. No conditions on the synthetic status of the header. -/
theorem slots (ready : LoopReady s id hs st) (mem : h ∈ hs) {e spans outer}
    (shape : h.2.body = .mk [] e outer) (nest : BoolNest e spans) :
    ∀ p ∈ spans, BoolSlot (enterBody id h st) (headerKey h) p := by
  have positions := nest.inside ((ready.inputs h mem).1.tail shape)
  intro p hp
  have fr := ready.fresh mem (positions p hp)
  exact ⟨fr.record, fr.mono, fr.within, .inl (by simp only [fr.span, fr.instanceKey, ite_self])⟩

private theorem tail (ready : LoopReady s id (h :: hs) st) :
    LoopReady s id hs st :=
  ⟨ready.scope, ready.pending, ready.record, ready.mono, (List.pairwise_cons.mp ready.ordered).2,
    fun k mem => ready.inputs k (.tail _ mem), fun k mem => ready.clear k (.tail _ mem)⟩

private theorem enter (ready : LoopReady s id hs st) (a : Header) :
    LoopReady s id hs (enterBody id a st) := by
  have o := ready.scope
  exact ⟨⟨⟨o.plain.cur, o.plain.root, o.plain.subs, o.plain.structs, o.plain.types⟩,
    o.other, o.hit, o.layout⟩, ready.pending, ready.record, ready.mono, ready.ordered,
    ready.inputs, fun k mem p hp => by
      obtain ⟨a, b, c, d⟩ := ready.clear k mem p hp
      exact ⟨a, b, c, d⟩⟩

private theorem leave (ready : LoopReady s id hs st) (outer : St) :
    LoopReady s id hs {leaveBody outer st with cur := 0} := by
  have o := ready.scope
  exact ⟨⟨⟨rfl, o.plain.root, o.plain.subs, o.plain.structs, o.plain.types⟩,
    o.other, o.hit, o.layout⟩, ready.pending, ready.record, ready.mono, ready.ordered,
    ready.inputs, fun k mem p hp => by
      obtain ⟨a, b, c, d⟩ := ready.clear k mem p hp
      exact ⟨a, b, c, d⟩⟩

/-- The required separation is on the start byte. An earlier span can
end exactly at the next declaration's start. -/
def Before (p : Span) (rest : List Header) : Prop :=
  ∀ k ∈ rest, p.hi ≤ k.2.span.lo

private theorem before (ready : LoopReady s id (h :: hs) st) {p : Span}
    (inside : Syntax.Inside h.2.span p) : Before p hs :=
  fun k mem => Nat.le_trans inside.2.2 ((List.pairwise_cons.mp ready.ordered).1 k mem)

private theorem vacant_type {p q : Span} (empty : Vacant st q) (ne : p.lo ≠ q.lo)
    (key : String) (ty : Check.Ty) : Vacant (saveType st key p ty) q := by
  unfold saveType
  split
  · refine ⟨empty.ty, empty.res, ?_, empty.monoRes⟩
    intro k
    simp only [Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, ne, false_and, and_false,
      ↓reduceIte, empty.monoTy]
  · refine ⟨?_, empty.res, empty.monoTy, empty.monoRes⟩
    simp only [Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, ne, false_and, and_false,
      ↓reduceIte, empty.ty]

private theorem vacant_name {p q : Span} (empty : Vacant st q) (ne : p.lo ≠ q.lo)
    (key x : String) : Vacant (saveLocal st key p x) q := by
  unfold saveLocal
  split
  · refine ⟨empty.ty, empty.res, empty.monoTy, ?_⟩
    intro k
    have old := empty.monoRes k
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insertIfNew,
      beq_iff_eq, Prod.mk.injEq, ne, false_and, and_false, ↓reduceIte] at old ⊢
    exact old
  · refine ⟨empty.ty, ?_, empty.monoTy, empty.monoRes⟩
    simp only [Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, ne, false_and, and_false,
      ↓reduceIte, empty.res]

theorem save_type (ready : LoopReady s id hs st) {p : Span} (nonempty : p.lo < p.hi)
    (earlier : Before p hs) (key : String) (ty : Check.Ty) :
    LoopReady s id hs (saveType st key p ty) := by
  have clear : ∀ k ∈ hs, ∀ q, Syntax.Inside k.2.span q → Vacant (saveType st key p ty) q := by
    intro k mem q within
    have sep := Nat.le_trans (earlier k mem) within.1
    exact vacant_type (ready.clear k mem q within) (by omega) key ty
  have o := ready.scope
  unfold saveType at clear ⊢
  split <;> rename_i syn <;>
    (first | rw [ite_eq_left syn] at clear | rw [ite_eq_right syn] at clear) <;>
    exact ⟨⟨⟨o.plain.cur, o.plain.root, o.plain.subs, o.plain.structs, o.plain.types⟩,
      o.other, o.hit, o.layout⟩, ready.pending, ready.record, ready.mono, ready.ordered,
      ready.inputs, clear⟩

theorem save_local (ready : LoopReady s id hs st) {p : Span} (nonempty : p.lo < p.hi)
    (earlier : Before p hs) (key x : String) :
    LoopReady s id hs (saveLocal st key p x) := by
  have clear : ∀ k ∈ hs, ∀ q, Syntax.Inside k.2.span q → Vacant (saveLocal st key p x) q := by
    intro k mem q within
    have sep := Nat.le_trans (earlier k mem) within.1
    exact vacant_name (ready.clear k mem q within) (by omega) key x
  have o := ready.scope
  unfold saveLocal at clear ⊢
  split <;> rename_i syn <;>
    (first | rw [ite_eq_left syn] at clear | rw [ite_eq_right syn] at clear) <;>
    exact ⟨⟨⟨o.plain.cur, o.plain.root, o.plain.subs, o.plain.structs, o.plain.types⟩,
      o.other, o.hit, o.layout⟩, ready.pending, ready.record, ready.mono, ready.ordered,
      ready.inputs, clear⟩

private theorem save_bools (ready : LoopReady s id hs st) {spans : List Span}
    (earlier : ∀ p ∈ spans, p.lo < p.hi ∧ Before p hs) (key : String) :
    LoopReady s id hs (saveBools st key spans) := by
  induction spans with
  | nil => exact ready
  | cons p ps ih =>
    obtain ⟨⟨nonempty, sep⟩, tail⟩ := List.forall_mem_cons.mp earlier
    change LoopReady s id hs (saveBool (saveBools st key ps) key p)
    unfold saveBool
    split
    · exact ih tail
    · exact (ih tail).save_type nonempty sep key .bool

theorem written_tail (ready : LoopReady s id (h :: hs) st) {t : St}
    (writes : LoopReady s id hs (enterBody id h st) → LoopReady s id hs t) :
    LoopReady s id hs {leaveBody st t with cur := 0} :=
  (writes (ready.tail.enter h)).leave st

theorem bool_tail (ready : LoopReady s id (h :: hs) st) {spans : List Span}
    (inside : ∀ p ∈ spans, Syntax.Inside h.2.span p) :
    LoopReady s id hs {leaveBody st
      (saveBools (enterBody id h st) (headerKey h) spans) with cur := 0} :=
  ((ready.tail.enter h).save_bools (fun p hp =>
    ⟨(inside p hp).2.1, ready.before (inside p hp)⟩) (headerKey h)).leave st

/-- A field and its enclosing record are both before the next body.
Separation within this body is needed for the run, not for the suffix. -/
theorem record_tail (ready : LoopReady s id (h :: hs) st) {inner outer : Span}
    (child : Syntax.Inside h.2.span inner) (root : Syntax.Inside h.2.span outer) :
    let key := headerKey h
    let value := saveType (enterBody id h st) key inner .int
    LoopReady s id hs {leaveBody st (saveType value key outer (.def_ id)) with cur := 0} := by
  have value := (ready.tail.enter h).save_type child.2.1 (ready.before child) (headerKey h) .int
  exact (value.save_type root.2.1 (ready.before root) (headerKey h) (.def_ id)).leave st

/-- The let literal, path resolution, field value and record result
write only within the current declaration. The path can share the
value's range because resolution and typing use different tables. -/
theorem local_record_tail (ready : LoopReady s id (h :: hs) st) (r : LocalRecord)
    (lit : Syntax.Inside h.2.span r.lit) (path : Syntax.Inside h.2.span r.path)
    (child : Syntax.Inside h.2.span r.recd.inner) (root : Syntax.Inside h.2.span r.recd.outer) :
    LoopReady s id hs
      {leaveBody st (r.written id (enterBody id h st) (headerKey h)) with cur := 0} := by
  have value := (ready.tail.enter h).save_type lit.2.1 (ready.before lit) (headerKey h) .int
  have named := value.save_local path.2.1 (ready.before path) (headerKey h) r.x.text
  have typed := named.save_type child.2.1 (ready.before child) (headerKey h) .int
  exact (typed.save_type root.2.1 (ready.before root) (headerKey h) (.def_ id)).leave st

/-- A projection and the record built from it leave the entire
unvisited suffix clear, including all instance resolution keys. -/
theorem copy_tail (ready : LoopReady s id (h :: hs) st) (r : FieldCopy)
    {k t} (leaf : StateLeaf (enterBody id h st) id (headerKey h) k t)
    (base : Syntax.Located h.2.span (.mk k r.base)) (proj : Syntax.Inside h.2.span r.proj)
    (path : Syntax.Inside h.2.span r.path) (child : Syntax.Inside h.2.span r.inner)
    (root : Syntax.Inside h.2.span r.outer) (ty : Check.Ty) :
    LoopReady s id hs {leaveBody st (r.written id ty t (headerKey h)) with cur := 0} := by
  have entered := ready.tail.enter h
  have named : LoopReady s id hs t := by
    cases leaf with
    | self => exact entered
    | param x p =>
      have inside := base.pathSpan
      exact entered.save_local inside.2.1 (ready.before inside) (headerKey h) x.text
  have b := named.save_type base.span.2.1 (ready.before base.span) (headerKey h) (.def_ id)
  have value := b.save_type proj.2.1 (ready.before proj) (headerKey h) ty
  have actual := value.save_local path.2.1 (ready.before path) (headerKey h) r.x.text
  have typed := actual.save_type child.2.1 (ready.before child) (headerKey h) ty
  exact (typed.save_type root.2.1 (ready.before root) (headerKey h) (.def_ id)).leave st

/-- A receiver uses no path resolution. Only its four expression types
are written, leaving every later declaration available. -/
theorem receiver_tail (ready : LoopReady s id (h :: hs) st) (r : FieldLt)
    (base : Syntax.Inside h.2.span r.base) (proj : Syntax.Inside h.2.span r.proj)
    (rhs : Syntax.Inside h.2.span r.rhs) (root : Syntax.Inside h.2.span r.root) :
    let t := r.written id (enterBody id h st) (headerKey h)
    LoopReady s id hs {leaveBody st t with cur := 0} := by
  have b := (ready.tail.enter h).save_type base.2.1 (ready.before base) (headerKey h) (.def_ id)
  have field := b.save_type proj.2.1 (ready.before proj) (headerKey h) .int
  have lit := field.save_type rhs.2.1 (ready.before rhs) (headerKey h) .int
  exact (lit.save_type root.2.1 (ready.before root) (headerKey h) .bool).leave st

/-- A comparison writes its base, projection, literal and Boolean result.
A named base also writes a resolution, possibly at a different span. -/
theorem comparison_tail (ready : LoopReady s id (h :: hs) st) (r : FieldLt)
    {x p} (base : Syntax.Located h.2.span (.mk (.path ⟨[x], p⟩) r.base))
    (proj : Syntax.Inside h.2.span r.proj) (rhs : Syntax.Inside h.2.span r.rhs)
    (root : Syntax.Inside h.2.span r.root) :
    let key := headerKey h
    let t := saveLocal (enterBody id h st) key p x.text
    LoopReady s id hs {leaveBody st (r.written id t key) with cur := 0} := by
  have path := base.pathSpan
  have named := (ready.tail.enter h).save_local path.2.1 (ready.before path) (headerKey h) x.text
  have b := named.save_type base.span.2.1 (ready.before base.span) (headerKey h) (.def_ id)
  have field := b.save_type proj.2.1 (ready.before proj) (headerKey h) .int
  have lit := field.save_type rhs.2.1 (ready.before rhs) (headerKey h) .int
  exact (lit.save_type root.2.1 (ready.before root) (headerKey h) .bool).leave st

end LoopReady

/-- Syntax cases with constructive body proofs so far. No output of a
checker pass or recording table is an input to this classification. -/
inductive RecordingCase (h : Header) : Type where
  | predicate (fn : h.2.kind = .fn) {e outer spans}
      (shape : h.2.body = .mk [] e outer) (nest : BoolNest e spans)
  | receiver (act : h.2.kind = .action) (has : h.2.selfParam.isSome = true)
      {sp outer} (shape : h.2.body = .mk [] (.mk .selfValue sp) outer)
  | parameter (act : h.2.kind = .action) {x : Ident} {p sp outer}
      (shape : h.2.body = .mk [] (.mk (.path ⟨[x], p⟩) sp) outer)

/-- Exact post-state of one visit, including local path resolution at
the path span and the result type at the expression span. -/
def RecordingCase.finish {h : Header} (c : RecordingCase h) (id : Nat) (st : St) : St :=
  let t := enterBody id h st
  let key := headerKey h
  let inner := match c with
    | .predicate _ (spans := spans) _ _ => saveBools t key spans
    | .receiver _ _ (sp := sp) _ => saveType t key sp (.def_ id)
    | .parameter _ (x := x) (p := p) (sp := sp) _ =>
      saveType (saveLocal t key p x.text) key sp (.def_ id)
  {leaveBody st inner with cur := 0}

namespace LoopReady
variable {s : Schema} {id : Nat} {hs : List Header} {h : Header} {st : St}

private theorem state_cons (ready : LoopReady s id (h :: hs) st)
    (act : h.2.kind = .action) {k sp outer} (shape : h.2.body = .mk [] (.mk k sp) outer)
    {t} (leaf : StateLeaf (enterBody id h st) id (headerKey h) k t)
    (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st =
      (bodyLoop hs ds).run {leaveBody st (saveType t (headerKey h) sp (.def_ id)) with cur := 0} := by
  obtain ⟨placed, _, sig, hit, _⟩ := ready.inputs h (.head _)
  have fr := ready.fresh (.head _) (placed.tail shape).span
  rw [bodyLoop_cons ready.scope sig hit]
  simp only [checkBody, act, shape, Check.stepBlock]
  rw [show checkDepth = 99994 + 6 from rfl, step_block_state_ok _ outer leaf fr]

/-- Consume one header with the unchanged diagnostic accumulator and
carry every slot required by the unvisited suffix. -/
theorem advance (ready : LoopReady s id (h :: hs) st) (c : RecordingCase h)
    (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (c.finish id st) ∧
    LoopReady s id hs (c.finish id st) := by
  obtain ⟨placed, input, sig, hit, _⟩ := ready.inputs h (.head _)
  have entered := ready.tail.enter h
  cases c with
  | predicate fn shape nest =>
    refine ⟨nest.loop_cons ready.scope sig hit input fn shape
      (ready.slots (.head _) shape nest) hs ds, ?_⟩
    have inside := nest.inside (placed.tail shape)
    exact ready.bool_tail inside
  | receiver act has shape =>
    have inside := (placed.tail shape).span
    exact ⟨ready.state_cons act shape (.self has (by simp [enterBody, bodyContext, has])) ds,
      (entered.save_type inside.2.1 (ready.before inside) (headerKey h) (.def_ id)).leave st⟩
  | @parameter act x p sp outer shape =>
    have located := placed.tail shape
    have path := located.pathSpan
    have inside := located.span
    have named := entered.save_local path.2.1 (ready.before path) (headerKey h) x.text
    exact ⟨ready.state_cons act shape (param_leaf input act shape id st) ds,
      (named.save_type inside.2.1 (ready.before inside) (headerKey h) (.def_ id)).leave st⟩

end LoopReady

abbrev Visits := List (Σ h, RecordingCase h)

def afterVisits (id : Nat) (st : St) (front : Visits) : St :=
  front.foldl (fun t visit => visit.2.finish id t) st

theorem LoopReady.prefix {s id st} (front : Visits) (rest : List Header)
    (ready : LoopReady s id (front.map Sigma.fst ++ rest) st) (ds : List Check.Diag) :
    (bodyLoop (front.map Sigma.fst ++ rest) ds).run st =
      (bodyLoop rest ds).run (afterVisits id st front) ∧
    LoopReady s id rest (afterVisits id st front) := by
  induction front generalizing st with
  | nil => exact ⟨rfl, ready⟩
  | cons a as ih =>
    simp only [List.map_cons, List.cons_append] at ready ⊢
    obtain ⟨step, next⟩ := ready.advance a.2 ds
    obtain ⟨loop, last⟩ := ih next
    exact ⟨step.trans loop, last⟩

/-- Running the visited headers alone returns exactly the incoming
diagnostics and the predicted state, including an empty final drain. -/
theorem LoopReady.run_prefix {s id st} (front : Visits) {rest : List Header}
    (ready : LoopReady s id (front.map Sigma.fst ++ rest) st) (ds : List Check.Diag) :
    (bodyLoop (front.map Sigma.fst) ds).run st = .ok (ds, afterVisits id st front) := by
  have short : LoopReady s id (front.map Sigma.fst ++ []) st := by
    rw [List.append_nil]
    exact ⟨ready.scope, ready.pending, ready.record, ready.mono,
      (List.pairwise_append.mp ready.ordered).1,
      fun h mem => ready.inputs h (List.mem_append_left _ mem),
      fun h mem => ready.clear h (List.mem_append_left _ mem)⟩
  obtain ⟨run, last⟩ := LoopReady.prefix front [] short ds
  rw [List.append_nil] at run
  exact run.trans (bodyLoop_nil _ ds last.pending)

/-- Starting solely from independent validity, expose any prefix of the
proved syntax cases. The remaining bodies are unrestricted. -/
theorem recording_prefix {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f id st, g.files = [f] ∧ BodyStart src.layout f.ast.items id st ∧
      ∀ (front : Visits) (rest : List Header), f.ast.items.flatMap headers =
        front.map Sigma.fst ++ rest →
        (bodyLoop (front.map Sigma.fst) []).run st = .ok ([], afterVisits id st front) ∧
        Check.defineCallables.run st = (bodyLoop rest []).run (afterVisits id st front) ∧
        LoopReady src.layout id rest (afterVisits id st front) := by
  obtain ⟨f, _, hf, _, _, _, _, st, id, _, _, _, _, _, _, _, start⟩ := define_consts v
  have ready := recording_start v hf start
  refine ⟨f, id, st, hf, start, ?_⟩
  intro front rest order
  rw [start.traversal, order]
  rw [order] at ready
  exact ⟨LoopReady.run_prefix front ready [], LoopReady.prefix front rest ready []⟩

namespace Witness

/-- A named state return followed by two predicates, with the record
initializer last. The impl occupies the capture witness's byte range. -/
def orderedMethods : ImplItem :=
  { methods "__s" with items := [
    ⟨false, .action, ident "step" 57, none, [.mk (ident "s" 62) (ty "S" 65) ⟨62,66⟩],
      ty "S" 71, .mk [] (ref "s" 75) ⟨73,78⟩, ⟨50,78⟩, []⟩,
    ⟨false, .fn, ident "allowed" 86, receiver 94, [], ty "Bool" 103,
      .mk [] (.mk (.unary .not (.mk (.bool false) ⟨111,116⟩)) ⟨110,116⟩) ⟨108,118⟩, ⟨83,118⟩, []⟩,
    ⟨false, .fn, ident "safe" 126, receiver 131, [], ty "Bool" 140,
      .mk [] (.mk (.unary .not (.mk (.unary .not (.mk (.bool true) ⟨149,153⟩)) ⟨148,153⟩))
        ⟨147,153⟩) ⟨145,155⟩, ⟨123,155⟩, []⟩,
    ⟨false, .action, ident "start" 167, none, [], ty "S" 178,
      .mk [] (ret 182 192 (.mk (.int 0) ⟨189,190⟩)) ⟨180,194⟩, ⟨160,194⟩, []⟩] }

def orderedGraph := withMethods orderedMethods

def firstThree : Visits :=
  let i := orderedMethods
  [⟨(some i.ty, i.items[0]'(by decide)), .parameter rfl
      (x := ident "s" 75) (p := ⟨75,76⟩) (sp := ⟨75,76⟩) (outer := ⟨73,78⟩) rfl⟩,
   ⟨(some i.ty, i.items[1]'(by decide)), .predicate rfl (outer := ⟨108,118⟩)
      (nest := .neg ⟨110,116⟩ (.lit false ⟨111,116⟩)) rfl⟩,
   ⟨(some i.ty, i.items[2]'(by decide)), .predicate rfl (outer := ⟨145,155⟩)
      (nest := .neg ⟨147,153⟩ (.neg ⟨148,153⟩ (.lit true ⟨149,153⟩))) rfl⟩]

def lastHeader : Header := (some orderedMethods.ty, orderedMethods.items[3]'(by decide))

theorem ordered_recordings :
    ∃ src f id st, Valid orderedGraph "demo" src ∧ orderedGraph.files = [f] ∧
      BodyStart src.layout f.ast.items id st ∧
      f.ast.items.flatMap headers = firstThree.map Sigma.fst ++ [lastHeader] ∧
      let t := afterVisits id st firstThree
      (bodyLoop (firstThree.map Sigma.fst) []).run st = .ok ([], t) ∧
      Check.defineCallables.run st = (bodyLoop [lastHeader] []).run t ∧
      LoopReady src.layout id [lastHeader] t ∧
      FreshType (enterBody id lastHeader t) (headerKey lastHeader) ⟨182,192⟩ ∧
      Vacant t ⟨189,190⟩ := by
  have valid : ∃ src, Valid orderedGraph "demo" src := by
    simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src, v⟩ := valid
  obtain ⟨f, id, st, hf, start, run⟩ := recording_prefix v
  have eq : f = orderedGraph.files[0]'(by decide) := List.singleton_inj.mp hf.symm
  have order : f.ast.items.flatMap headers = firstThree.map Sigma.fst ++ [lastHeader] := by
    rw [eq]; rfl
  obtain ⟨clean, loop, ready⟩ := run firstThree [lastHeader] order
  exact ⟨src, f, id, st, v, hf, start, order, clean, loop, ready,
    ready.fresh (.head _) (by unfold Syntax.Inside; decide),
    ready.clear lastHeader (.head _) _ (by unfold Syntax.Inside; decide)⟩

end Witness
end Pipeline.Surface.Tr.Fragment
