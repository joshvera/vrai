import Pipeline.Surface.Tr.FragmentRecording

/-! # Experimental F0019 / #248, a record-valued action

Recover the declared field from independent body typing, then use the
installed definition and both free positions to run the actual checker.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

namespace IntRecord

private theorem guarded {b : Bool} {u} (h : (guard b : Option Unit) = some u) : b = true := by
  unfold guard at h
  split at h <;> first | assumption | contradiction

theorem inputs (r : IntRecord) {s : Schema} {h : Header} {outer}
    (input : BodyInput s h) (shape : h.2.body = .mk [] r.term outer) :
    (if r.owner.text = "Self" then h.1.isSome = true else r.owner.text = s.state) ∧
    s.fields = [(r.field.text, .int)] := by
  obtain ⟨t, run, _⟩ := input
  simp only [shape, term, block, List.forIn_nil, pure, Option.bind_eq_bind, Option.bind_some] at run
  rw [expr] at run
  simp only [record, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at run
  obtain ⟨_, ⟨n, name, _, own, _, count, _, values, _⟩, _⟩ := run
  simp only [one, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at name
  obtain ⟨_, _, rfl⟩ := name
  constructor
  · have test := guarded own
    split <;> rename_i cond <;> simpa [cond] using test
  have size := (Bool.and_eq_true_iff.mp (guarded count)).1
  simp only [List.length_cons, List.length_nil, beq_iff_eq] at size
  obtain ⟨⟨x, ty⟩, eq⟩ := List.length_eq_one_iff.mp size.symm
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at values
  obtain ⟨_, ⟨a, hit, v, sub, _, same, _⟩, _⟩ := values
  rw [expr] at sub
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at sub
  obtain ⟨_, _, rfl⟩ := sub
  rw [eq, List.lookup_cons] at hit
  split at hit
  · rename_i key
    cases hit
    cases ty <;> try contradiction
    simp_all only [beq_iff_eq]
  · contradiction

private theorem int_field {st te ty} (field : FieldType st te ty) {s : Schema}
    (source : s.resolve false te = some .int) : ty = .int := by
  have name : typeName te = some "Int" := by
    unfold Schema.resolve at source
    obtain ⟨x, hit, ok⟩ := Option.bind_eq_some_iff.mp source
    split at ok
    · exact hit
    · contradiction
    · contradiction
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨_, _, tail⟩ := ok
      split at tail <;> simp [pure, Option.bind_eq_some_iff] at tail
  cases field with
  | int => rfl
  | bool => simp [typeName, one, Option.bind_eq_some_iff] at name
  | named x p t id hit self bv other =>
    simp only [typeName, one, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at name
    obtain ⟨_, _, eq⟩ := name
    exact False.elim (other (by simp [eq, builtinTypes]))

/-- Keep the declaration pass and the source schema in lockstep.
Integer fields can be repeated in type, but their labels stay in order. -/
theorem int_fields {st : St} {ds : List _root_.Surface.FieldDecl} {fs : List Check.Field}
    {s : Schema} {ks : List String} (typed : Fields st ds fs)
    (source : ds.mapM (fun f => do
      let ty ← s.resolve false f.ty
      guard (short f.name.text && ty != .state)
      return (f.name.text, ty)) = some (ks.map fun x => (x,SortTy.int))) :
    fs = ks.map (fun x => ⟨x,.int⟩) ∧ ds.map (·.name.text) = ks := by
  induction typed generalizing ks with
  | nil =>
    cases ks <;> simp_all
  | @cons d ds t ts field _ ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq] at source
    obtain ⟨_,⟨ty,resolved,_,_,rfl⟩,_,tail,cons⟩ := source
    cases ks with
    | nil => contradiction
    | cons x xs =>
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at cons
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := cons
      obtain ⟨eq,labels⟩ := ih tail
      simp [eq,labels,int_field field resolved]

private theorem singleton {α β : Type} {f : α → Option β} {xs : List α} {y : β}
    (ok : xs.mapM f = some [y]) : ∃ x, xs = [x] ∧ f x = some y := by
  cases xs with
  | nil => simp at ok
  | cons x xs =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, List.cons.injEq] at ok
    obtain ⟨_, hit, _, tail, rfl, rfl⟩ := ok
    cases xs with
    | nil => exact ⟨x, rfl, hit⟩
    | cons => simp [List.mapM_cons, Option.bind_eq_some_iff] at tail

/-- Recover the single installed field without prescribing its sort. -/
theorem singleton_layout {label : String} {sort : SortTy} {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) {base defined id}
    (tables : DefinedTypes f.ast.items base defined)
    (hit : defined.names.get? src.layout.state = some (.def_ id))
    (fields : src.layout.fields = [(label, sort)]) :
    ∃ ty, defined.types[id]? = some ⟨src.layout.state, .struct [⟨label, ty⟩]⟩ ∧
      ∃ s : Schema, ∃ te, s.resolve false te = some sort ∧ FieldType defined te ty := by
  have readOk := v.1
  unfold read at readOk
  rw [hf] at readOk
  dsimp only at readOk
  split at readOk <;> try contradiction
  rename_i decl onlyRecord
  split at readOk <;> try contradiction
  split at readOk <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at readOk
  obtain ⟨_, _, s, hs, _, _, _, _, _, _, rfl⟩ := readOk
  have mem : _root_.Surface.Item.struct decl ∈ f.ast.items := by
    have hh : decl ∈ f.ast.items.filterMap (fun | .struct u => some u | _ => none) := by
      exact (congrArg (fun xs => decl ∈ xs) onlyRecord).mpr (List.mem_singleton_self decl)
    obtain ⟨i, hi, e⟩ := List.mem_filterMap.mp hh
    cases i <;> try contradiction
    cases e
    exact hi
  unfold schema at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
  obtain ⟨_, _, _, _, enums, _, _, _, fs, run, rfl⟩ := hs
  change fs = _ at fields
  rw [fields] at run
  obtain ⟨d, shape, result⟩ := singleton run
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at result
  obtain ⟨_, resolved, _, _, eq, rfl⟩ := result
  obtain ⟨j, k, found, slot, declOk⟩ := tables.installed _ mem decl.name.text rfl
  change defined.names.get? decl.name.text = _ at hit
  rw [hit] at found
  cases found
  change ∃ fs, k = .struct fs ∧ Fields defined decl.fields fs at declOk
  obtain ⟨_, rfl, typed⟩ := declOk
  rw [shape] at typed
  cases typed with
  | cons ty rest =>
    cases rest
    rw [eq] at slot
    exact ⟨_, slot, _, _, resolved, ty⟩

/-- The singleton layout is forced by independent typing of the value
and the original schema traversal, even when the type ID is nonzero. -/
theorem layout (r : IntRecord) {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) {base defined id}
    (tables : DefinedTypes f.ast.items base defined)
    (hit : defined.names.get? src.layout.state = some (.def_ id))
    (fields : src.layout.fields = [(r.field.text, .int)]) :
    defined.types[id]? = some ⟨src.layout.state, .struct [⟨r.field.text, .int⟩]⟩ := by
  obtain ⟨ty, slot, _, _, resolved, typed⟩ := singleton_layout v hf tables hit fields
  rw [int_field typed resolved] at slot
  exact slot

/-- A singleton Int layout also follows from reading the field in a
predicate, independently of any particular record literal. -/
theorem int_layout {label : String} {g : Graph} {m : String} {src : Source}
    (v : Valid g m src) {f : SourceFile} (hf : g.files = [f]) {base defined id}
    (tables : DefinedTypes f.ast.items base defined)
    (hit : defined.names.get? src.layout.state = some (.def_ id))
    (fields : src.layout.fields = [(label, .int)]) :
    defined.types[id]? = some ⟨src.layout.state, .struct [⟨label, .int⟩]⟩ := by
  obtain ⟨ty, slot, _, _, resolved, typed⟩ := singleton_layout v hf tables hit fields
  rw [int_field typed resolved] at slot
  exact slot

def finish (r : IntRecord) (id : Nat) (h : Header) (st : St) : St :=
  {leaveBody st (r.written id (enterBody id h st) (headerKey h)) with cur := 0}

theorem advance (r : IntRecord) {s id h hs st outer}
    (ready : LoopReady s id (h :: hs) st)
    (act : h.2.kind = .action) (shape : h.2.body = .mk [] r.term outer)
    (slot : st.types[id]? = some ⟨s.state, .struct [⟨r.field.text, .int⟩]⟩)
    (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (r.finish id h st) ∧
    LoopReady s id hs (r.finish id h st) := by
  obtain ⟨placed, input, sig, hit, _⟩ := ready.inputs h (.head _)
  have located := placed.tail shape
  unfold term at located
  obtain ⟨inner, sep⟩ := located.one_field
  have root := located.span
  refine ⟨?_, ready.record_tail inner root⟩
  have p := ready.scope.plain
  have plain : PlainScope (enterBody id h st) :=
    ⟨p.cur, p.root, p.subs, p.structs, p.types⟩
  have owner : r.Resolves id (enterBody id h st) := by
    have test := (r.inputs input shape).1
    unfold Resolves
    split at test <;> rename_i self
    · simp [self, enterBody, bodyContext, receiver, test]
    · rw [ite_eq_right self, test]; exact ready.scope.hit
  rw [bodyLoop_cons ready.scope sig hit]
  simp only [checkBody, act, shape, Check.stepBlock]
  rw [show checkDepth = 99991 + 9 from rfl, r.step_block_ok 99991 outer
    (name := s.state) plain owner slot (ready.fresh (.head _) inner) (ready.fresh (.head _) root) sep]
  rfl

end IntRecord

theorem afterVisits_types (id : Nat) (st : St) (front : Visits) :
    (afterVisits id st front).types = st.types := by
  induction front generalizing st with
  | nil => rfl
  | cons a as ih =>
    change (afterVisits id (a.2.finish id st) as).types = _
    rw [ih]
    rcases a with ⟨h, c⟩
    cases c with
    | @predicate _ _ _ spans _ _ =>
      have frame := congrArg St.types (saveBools_frame (enterBody id h st) (headerKey h) spans)
      exact frame
    | receiver | parameter =>
      cases syn : lawCopy h.1 h.2 <;>
        simp [RecordingCase.finish, leaveBody, saveType, saveLocal, syn, enterBody]

/-- The first eight passes of the ordinary checker, starting at the
resolved model in the root unit with recording enabled. -/
def declarationRun (g : Graph) (f : SourceFile) (mo : ModelItem) :=
  let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
  let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
  let initial : St := { units, model, record := true }
  (do
    Check.declareTypes
    Check.declareConsts false
    Check.checkGivens
    Check.defineTypes
    Check.declareCallables
    Check.declareDerived
    Check.declareSpecs
    Check.defineConsts : Check.M (List Check.Diag)).run initial

/-- From independent validity, advance over a record-valued action
anywhere after a covered prefix. No restriction on later bodies. -/
theorem recording_record {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f mo id st, g.files = [f] ∧ Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      declarationRun g f mo = .ok ([], st) ∧
      BodyStart src.layout f.ast.items id st ∧
      ∀ (front : Visits) (h : Header) (rest : List Header) (r : IntRecord) (outer : Span),
        f.ast.items.flatMap headers = front.map Sigma.fst ++ h :: rest →
        h.2.kind = .action → h.2.body = .mk [] r.term outer →
        let last := r.finish id h (afterVisits id st front)
        Check.defineCallables.run st = (bodyLoop rest []).run last ∧
        LoopReady src.layout id rest last := by
  obtain ⟨f, mo, hf, hm, resolved, defined, calls, st, id, sp, passes, tables,
    declared, specs, _, _, start⟩ := define_consts v
  refine ⟨f, mo, id, st, hf, hm, resolved, passes, start, ?_⟩
  intro front h rest r outer order act shape
  have ready := recording_start v hf start
  rw [order] at ready
  obtain ⟨loop, tail⟩ := LoopReady.prefix front (h :: rest) ready []
  have input := (tail.inputs h (.head _)).2.1
  have hit := declared.owner.hit
  rw [declared.names] at hit
  have slot := r.layout v hf tables hit (r.inputs input shape).2
  rw [start.traversal, order, loop]
  exact r.advance tail act shape (by rw [afterVisits_types, specs.types, declared.types, slot]) []

/-- In particular, a last record-valued action closes the entire pass
with no diagnostics, including the pending-instantiation drain. -/
theorem define_record_callables {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) (front : Visits) (h : Header)
    (r : IntRecord) (outer : Span)
    (order : f.ast.items.flatMap headers = front.map Sigma.fst ++ [h])
    (act : h.2.kind = .action) (shape : h.2.body = .mk [] r.term outer) :
    ∃ mo id st, Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      declarationRun g f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
      Check.defineCallables.run st = .ok ([], r.finish id h (afterVisits id st front)) := by
  obtain ⟨file, mo, id, st, one, hm, resolved, passes, start, step⟩ := recording_record v
  obtain rfl := List.singleton_inj.mp (one.symm.trans hf)
  obtain ⟨loop, ready⟩ := step front h [] r outer order act shape
  exact ⟨mo, id, st, hm, resolved, passes, start, loop.trans (bodyLoop_nil _ [] ready.pending)⟩

namespace Witness

def initRecord : IntRecord :=
  ⟨ident "S" 182, ⟨182,183⟩, ident "n" 186, 0, ⟨189,190⟩, ⟨182,192⟩⟩

theorem ordered_callables :
    ∃ src f mo id st, Valid orderedGraph "demo" src ∧ orderedGraph.files = [f] ∧
      Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast "demo" = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      declarationRun orderedGraph f mo = .ok ([], st) ∧
      BodyStart src.layout f.ast.items id st ∧
      Check.defineCallables.run st =
        .ok ([], initRecord.finish id lastHeader (afterVisits id st firstThree)) := by
  obtain ⟨src, f, _, _, v, hf, _, order, _⟩ := ordered_recordings
  obtain ⟨mo, id, st, hm, resolved, passes, start, run⟩ := define_record_callables v hf firstThree lastHeader
    initRecord ⟨180,194⟩ order rfl rfl
  exact ⟨src, f, mo, id, st, v, hf, hm, resolved, passes, start, run⟩

end Witness
end Pipeline.Surface.Tr.Fragment
