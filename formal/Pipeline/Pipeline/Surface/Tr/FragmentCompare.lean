import Pipeline.Surface.Tr.FragmentCapture

/-! # Experimental F0019 / #248, completing the capture fixture's callable pass

Use the independently typed initializer to recover the integer slot
at the same declaration state. The constraint and invariant follow the
two actions, with all five predicate recordings still available.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

namespace Capture
open Witness

def comparison : FieldLt :=
  ⟨⟨300,304⟩, ident "n" 305, ⟨300,306⟩, 2, ⟨309,310⟩, ⟨300,310⟩⟩

def allowed : Header :=
  (some (ident "S" 42), (methods "__s").items[2]'(by decide))

def safe : Header :=
  (some (ident "S" 42), (methods "__s").items[3]'(by decide))

private def permit : RecordingCase allowed :=
  .predicate rfl (outer := ⟨263,271⟩) (nest := .lit true ⟨265,269⟩) rfl

/-- The predicates add only ordinary expression types. No path
resolution or coercion table changes, and the outer scope is restored. -/
def permitted (st : St) : St :=
  {st with cur := 0, within := none, synthetic := false
           typed := st.typed.push (st.units[0]!.path, ⟨265,269⟩, .bool)
           tyAt := st.tyAt.insert (0,265,269) .bool}

def compared (id : Nat) (st : St) : St :=
  let file := st.units[0]!.path
  {st with cur := 0, within := none, synthetic := false
           typed := (((st.typed.push (file, ⟨300,304⟩, .def_ id)).push
             (file, ⟨300,306⟩, .int)).push (file, ⟨309,310⟩, .int)).push
             (file, ⟨300,310⟩, .bool)
           tyAt := (((st.tyAt.insert (0,300,304) (.def_ id)).insert
             (0,300,306) .int).insert (0,309,310) .int).insert (0,300,310) .bool}

variable {s : Schema} {id : Nat} {st : St}

private theorem permit_finish (cur : st.cur = 0) (id : Nat) :
    permit.finish id st = permitted st := by
  have law : lawCopy allowed.1 allowed.2 = false := by decide +kernel
  simp only [permit, RecordingCase.finish, saveBools, List.foldr_cons, List.foldr_nil,
    saveBool, saveType, leaveBody, enterBody, law, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, cur, permitted]

/-- The comparison, projection and receiver share their start byte.
The comparison ends at the literal's end byte. -/
theorem safe_block (ready : LoopReady s id [safe] st)
    (slot : st.types[id]? = some ⟨s.state, state⟩) (d : Nat) :
    (blockAt (d + 14) safe.2.body (some .bool)).run (enterBody id safe st) =
      .ok ({ty := .bool}, comparison.written id (enterBody id safe st) (headerKey safe)) := by
  have slots : comparison.Slots (enterBody id safe st) (headerKey safe) := by
    constructor
    all_goals first | exact ready.fresh (.head _) (by unfold Syntax.Inside; decide) | decide
  exact comparison.block_ok d ⟨298,312⟩ (name := s.state) (fs := [⟨"n", .int⟩])
    (k := .selfValue) (.self rfl rfl) slot rfl slots

theorem safe_loop (ready : LoopReady s id [safe] st)
    (slot : st.types[id]? = some ⟨s.state, state⟩) (ds : List Check.Diag) :
    (bodyLoop [safe] ds).run st = .ok (ds, compared id st) := by
  obtain ⟨_, _, sig, hit, _⟩ := ready.inputs _ (.head _)
  rw [bodyLoop_cons ready.scope sig hit]
  have run : (checkBody id safe.2).run (enterBody id safe st) =
      .ok ((), comparison.written id (enterBody id safe st) (headerKey safe)) := by
    change (do let _ ← Check.block safe.2.body (some .bool) : Check.M Unit).run _ = _
    rw [StateT.run_bind, Check.block, show checkDepth = 99986 + 14 from rfl,
      safe_block ready slot]
    rfl
  have out : {leaveBody st (comparison.written id (enterBody id safe st)
      (headerKey safe)) with cur := 0} = compared id st := by
    have law : lawCopy safe.1 safe.2 = false := by decide
    simp only [FieldLt.written, leaveBody, enterBody, saveType, law, Bool.false_eq_true,
      ↓reduceIte, ready.scope.plain.cur, compared]
    rfl
  rw [run]
  change (bodyLoop [] ds).run _ = _
  rw [out, bodyLoop_nil _ _ (by exact ready.pending)]

variable {x : String} {eid : Nat}

/-- Both predicates leave the diagnostic accumulator untouched, including
the final pending-instantiation drain. -/
theorem predicate_loop (ready : LoopReady s id (predicates x) st)
    (slot : st.types[id]? = some ⟨s.state, state⟩) (ds : List Check.Diag) :
    (bodyLoop (predicates x) ds).run st = .ok (ds, compared id (permitted st)) := by
  change LoopReady s id [allowed, safe] st at ready
  obtain ⟨run, tail⟩ := ready.advance permit ds
  rw [permit_finish ready.scope.plain.cur] at run tail
  exact run.trans (safe_loop tail slot ds)

/-- New keys are outside the action spans, including the two lookups
sharing the source range of a typed expression. -/
theorem keep_actions (saved : Recorded x id eid st) :
    Recorded x id eid (compared id (permitted st)) := by
  simp only [Recorded, compared, permitted, Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq]
  simpa [Recorded] using saved

def PredicateTypes (id : Nat) (t : St) : Prop :=
  t.tyAt.get? (0,265,269) = some .bool ∧
  t.tyAt.get? (0,300,304) = some (.def_ id) ∧
  t.tyAt.get? (0,300,306) = some .int ∧
  t.tyAt.get? (0,309,310) = some .int ∧
  t.tyAt.get? (0,300,310) = some .bool

theorem predicate_types (id : Nat) (st : St) :
    PredicateTypes id (compared id (permitted st)) := by
  simp only [PredicateTypes, compared, permitted, Std.HashMap.get?_insert,
    beq_iff_eq, Prod.mk.injEq]
  simp

/-- Recover the integer field from the initializer. Uniqueness of the
declaration run fixes the table, and the state-name lookup fixes its ID. -/
private theorem field_slot {src f mo} (v : Valid (graph x) "demo" src)
    (hf : (graph x).files = [f]) (hm : Effects.models f.ast = [mo])
    (run : declarationRun (graph x) f mo = .ok ([], st))
    (entry : BodyStart src.layout f.ast.items id st)
    (order : f.ast.items.flatMap headers = start x :: header x :: predicates x) :
    st.types[id]? = some ⟨src.layout.state, state⟩ := by
  obtain ⟨file, model, j, t, fileEq, modelEq, _, r, same, ints, _⟩ := recording_projection v
  obtain rfl := List.singleton_inj.mp (fileEq.symm.trans hf)
  obtain rfl := List.singleton_inj.mp (modelEq.symm.trans hm)
  have equal : t = st := (Prod.mk.inj (Except.ok.inj (r.symm.trans run))).2
  subst t
  have owner := same.owner.hit.symm.trans entry.owner.hit
  cases owner
  have input := (entry.inputs (start x) (by rw [order]; exact .head _)).1
  exact ints init (init.inputs input (outer := ⟨70,84⟩) rfl).2

private theorem start_regular (x : String) : lawCopy (start x).1 (start x).2 = false := by
  change lawCopy (start "__s").1 (start "__s").2 = false
  decide

theorem after_types (x : String) (id eid : Nat) (st : St) :
    (after x id eid st).types = st.types := by
  simp only [after, finish, leaveBody, written, defaulted, used, tagged, bound,
    IntRecord.finish, IntRecord.written, saveType, enterBody, start_regular, Bool.false_eq_true, ↓reduceIte]

/-- The exact postorder of the fourteen expression types across all
four bodies, including both match arms. -/
def trace (file x : String) (id eid : Nat) : Array (String × Span × Check.Ty) :=
  #[(file, ⟨79,80⟩, .int), (file, ⟨72,82⟩, .def_ id),
    (file, ⟨132,136⟩, .def_ id), (file, ⟨132,138⟩, .int),
    (file, ⟨154,155⟩, .def_ eid), (file, (ident x 182).span, .int),
    (file, ⟨175,187⟩, .def_ id), (file, ⟨213,214⟩, .int),
    (file, ⟨206,216⟩, .def_ id), (file, ⟨265,269⟩, .bool),
    (file, ⟨300,304⟩, .def_ id), (file, ⟨300,306⟩, .int),
    (file, ⟨309,310⟩, .int), (file, ⟨300,310⟩, .bool)]

def result (x : String) (id eid : Nat) (st : St) : St :=
  compared id (permitted (after x id eid st))

theorem result_trace (x : String) (id eid : Nat) (fresh : RecordingStart st)
    (cur : st.cur = 0) :
    (result x id eid st).typed = trace st.units[0]!.path x id eid := by
  simp only [result, compared, permitted, after, finish, leaveBody, written, defaulted,
    used, tagged, bound, IntRecord.finish, IntRecord.written, saveType, enterBody, start_regular,
    Bool.false_eq_true, ↓reduceIte, cur, fresh.typed]
  rfl

/-- The pass starts in the state returned by the eight declaration
passes and checks the actual headers in order, with no body diagnostics. -/
def Callables (x : String) (src : Source) : Prop :=
  ∃ f mo id eid st, (graph x).files = [f] ∧ Effects.models f.ast = [mo] ∧
    Check.resolveModel f.ast "demo" = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
    declarationRun (graph x) f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
    f.ast.items.flatMap headers = start x :: header x :: predicates x ∧
    st.types[id]? = some ⟨src.layout.state, state⟩ ∧
    st.ctors.get? "A" = some [(eid,0)] ∧ st.types[eid]? = some ⟨"E", tags⟩ ∧
    let mid := after x id eid st
    let last := result x id eid st
    (∀ ds, (bodyLoop [start x, header x] ds).run st = .ok (ds, mid)) ∧
    (∀ ds, (bodyLoop (predicates x) ds).run mid = .ok (ds, last)) ∧
    Check.defineCallables.run st = .ok ([], last) ∧
    last.pending = [] ∧ last.resAt = mid.resAt ∧ last.wantAt = mid.wantAt ∧
    Recorded x id eid last ∧ PredicateTypes id last ∧
    last.typed = trace st.units[0]!.path x id eid

theorem define_callables {src} (v : Valid (graph x) "demo" src) : Callables x src := by
  obtain ⟨f, mo, id, eid, st, hf, hm, resolved, run, entry, order, ctor, enum,
    actions, saved, ready, loop⟩ := through_match v
  have slot := field_slot v hf hm run entry order
  have tail := predicate_loop ready (by rw [after_types, slot])
  exact ⟨f, mo, id, eid, st, hf, hm, resolved, run, entry, order, slot, ctor, enum,
    actions, tail, loop.trans (tail []), ready.pending, rfl, rfl, keep_actions saved,
    predicate_types id _, result_trace x id eid entry.fresh entry.owner.plain.cur⟩

end Capture

theorem Witness.capture_callables :
    ∃ src, Valid (Witness.graph "__s") "demo" src ∧ Capture.Callables "__s" src := by
  obtain ⟨src, valid⟩ := Witness.capture_valid
  exact ⟨src, valid, Capture.define_callables valid⟩

end Pipeline.Surface.Tr.Fragment

