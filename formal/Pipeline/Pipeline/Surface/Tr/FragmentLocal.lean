import Pipeline.Surface.Tr.FragmentRecord

/-! # Experimental F0019 / #248, a local as an explicit field value

The binder can shadow an earlier name. The independent reader looks up
the new entry first. The checker does the same in a fresh block scope.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

namespace LocalRecord

theorem inputs (r : LocalRecord) {s : Schema} {h : Header} {outer}
    (input : BodyInput s h) (shape : h.2.body = r.body outer) :
    (if r.recd.owner.text = "Self" then h.1.isSome = true else r.recd.owner.text = s.state) ∧
    s.fields = [(r.recd.field.text, .int)] := by
  obtain ⟨t, run, _⟩ := input
  simp only [shape, body, binding, block, List.forIn_cons, List.forIn_nil, Option.mapM_none,
    pure, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨_, ⟨_, ⟨_, name, _, init, _, _, rfl⟩, eq⟩, _, tail, _⟩ := run
  cases eq
  simp only [one, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at name
  obtain ⟨_, _, rfl⟩ := name
  rw [expr] at init
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at init
  obtain ⟨_, _, rfl⟩ := init
  unfold IntRecord.localTerm at tail
  rw [expr] at tail
  simp only [record, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at tail
  obtain ⟨n, owner, _, own, _, count, _, values, _⟩ := tail
  simp only [one, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at owner
  obtain ⟨_, _, rfl⟩ := owner
  have guarded {b : Bool} {u} (ok : (guard b : Option Unit) = some u) : b = true := by
    unfold guard at ok
    split at ok <;> first | assumption | contradiction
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
  simp [resolveValue] at sub
  subst v
  rw [eq, List.lookup_cons] at hit
  split at hit
  · rename_i key
    cases hit
    cases ty <;> try contradiction
    simp_all only [beq_iff_eq]
  · contradiction

def finish (r : LocalRecord) (id : Nat) (h : Header) (st : St) : St :=
  {leaveBody st (r.written id (enterBody id h st) (headerKey h)) with cur := 0}

/-- The four positive lookups after the action. In particular an
instance resolution inserted with insertIfNew really is the local. -/
def Recorded (r : LocalRecord) (id : Nat) (h : Header) (t : St) : Prop :=
  let ty := fun (p : Span) =>
    if lawCopy h.1 h.2 then t.monoTy.get? (headerKey h, 0, p.lo, p.hi)
    else t.tyAt.get? (0, p.lo, p.hi)
  let res := if lawCopy h.1 h.2 then t.monoRes.get? (headerKey h, 0, r.path.lo, r.path.hi)
    else t.resAt.get? (0, r.path.lo, r.path.hi)
  ty r.lit = some .int ∧ res = some (.local_ r.x.text) ∧
    ty r.recd.inner = some .int ∧ ty r.recd.outer = some (.def_ id)

theorem recorded (r : LocalRecord) {s id h hs st outer}
    (ready : LoopReady s id (h :: hs) st) (shape : h.2.body = r.body outer) :
    r.Recorded id h (r.finish id h st) := by
  have placed := (ready.inputs h (.head _)).1
  unfold body binding IntRecord.localTerm at shape
  obtain ⟨lit, early⟩ := placed.let_record shape
  have located := placed.tail shape
  have sep := located.one_field.2
  have before : r.lit.lo < r.recd.outer.lo := Nat.lt_of_lt_of_le lit.2.1 early
  have ne₁ := Nat.ne_of_gt before
  have ne₂ := Nat.ne_of_gt (Nat.lt_trans before sep)
  have ne₃ := Nat.ne_of_lt sep
  have fresh := (ready.clear h (.head _) r.path located.field_value.pathSpan).monoRes (headerKey h)
  have empty : (headerKey h, 0, r.path.lo, r.path.hi) ∉ st.monoRes := by
    rw [Std.HashMap.get?_eq_getElem?] at fresh
    simp [Std.HashMap.mem_iff_isSome_getElem?, fresh]
  cases syn : lawCopy h.1 h.2 <;>
    simp only [Recorded, finish, leaveBody, written, IntRecord.written, saveType, saveLocal,
      enterBody, syn, ready.scope.plain.cur, Bool.false_eq_true, ↓reduceIte,
      Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insertIfNew,
      beq_iff_eq, Prod.mk.injEq, ne₁, ne₂, ne₃, empty, false_and, and_false,
      not_false_eq_true, and_self]

theorem advance (r : LocalRecord) {s id h hs st outer}
    (ready : LoopReady s id (h :: hs) st)
    (act : h.2.kind = .action) (shape : h.2.body = r.body outer)
    (slot : st.types[id]? = some ⟨s.state, .struct [⟨r.recd.field.text, .int⟩]⟩)
    (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (r.finish id h st) ∧
    LoopReady s id hs (r.finish id h st) := by
  obtain ⟨placed, input, sig, hit, _⟩ := ready.inputs h (.head _)
  have owner : r.recd.Resolves id (enterBody id h st) := by
    have test := (r.inputs input shape).1
    unfold IntRecord.Resolves
    split at test <;> rename_i self
    · simp [self, enterBody, bodyContext, receiver, test]
    · rw [ite_eq_right self, test]; exact ready.scope.hit
  unfold body binding IntRecord.localTerm at shape
  obtain ⟨lit, early⟩ := placed.let_record shape
  have located := placed.tail shape
  obtain ⟨inner, sep⟩ := located.one_field
  have root := located.span
  refine ⟨?_, ready.local_record_tail r lit located.field_value.pathSpan inner root⟩
  have p := ready.scope.plain
  have plain : PlainScope (enterBody id h st) :=
    ⟨p.cur, p.root, p.subs, p.structs, p.types⟩
  rw [bodyLoop_cons ready.scope sig hit]
  simp only [checkBody, act, Check.stepBlock]
  change h.2.body = r.body outer at shape
  rw [shape, show checkDepth = 99990 + 10 from rfl, r.step_block_ok 99990 outer
    (name := s.state) plain owner slot (ready.fresh (.head _) lit) (ready.fresh (.head _) inner)
    (ready.fresh (.head _) root) (Nat.lt_of_lt_of_le lit.2.1 early) sep]
  rfl

end LocalRecord

/-- Advance through an arbitrary covered prefix and a let-bound local
record action. No shape or success condition on the remaining bodies. -/
theorem recording_local {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f mo id st, g.files = [f] ∧ Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      declarationRun g f mo = .ok ([], st) ∧
      BodyStart src.layout f.ast.items id st ∧
      ∀ (front : Visits) (h : Header) (rest : List Header) (r : LocalRecord) (outer : Span),
        f.ast.items.flatMap headers = front.map Sigma.fst ++ h :: rest →
        h.2.kind = .action → h.2.body = r.body outer →
        let last := r.finish id h (afterVisits id st front)
        Check.defineCallables.run st = (bodyLoop rest []).run last ∧
        r.Recorded id h last ∧ LoopReady src.layout id rest last := by
  obtain ⟨f, mo, hf, hm, resolved, defined, calls, st, id, sp, passes, tables,
    declared, specs, _, _, start⟩ := define_consts v
  refine ⟨f, mo, id, st, hf, hm, resolved, passes, start, ?_⟩
  intro front h rest r outer order act shape
  have ready := recording_start v hf start
  rw [order] at ready
  obtain ⟨loop, tail⟩ := LoopReady.prefix front (h :: rest) ready []
  have hit := declared.owner.hit
  rw [declared.names] at hit
  have input := (tail.inputs h (.head _)).2.1
  have slot := r.recd.layout v hf tables hit (r.inputs input shape).2
  rw [start.traversal, order, loop]
  obtain ⟨step, next⟩ := r.advance tail act shape
    (by rw [afterVisits_types, specs.types, declared.types, slot]) []
  exact ⟨step, r.recorded tail shape, next⟩

/-- If the suffix is also covered, discharge the final drain and predict
the entire recording state from the source order. -/
theorem define_local_callables {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) (front back : Visits) (h : Header)
    (r : LocalRecord) (outer : Span)
    (order : f.ast.items.flatMap headers = front.map Sigma.fst ++ h :: back.map Sigma.fst)
    (act : h.2.kind = .action) (shape : h.2.body = r.body outer) :
    ∃ mo id st, Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      declarationRun g f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
      let mid := r.finish id h (afterVisits id st front)
      r.Recorded id h mid ∧ LoopReady src.layout id (back.map Sigma.fst) mid ∧
      Check.defineCallables.run st = .ok ([], afterVisits id mid back) := by
  obtain ⟨file, mo, id, st, one, hm, resolved, passes, start, step⟩ := recording_local v
  obtain rfl := List.singleton_inj.mp (one.symm.trans hf)
  obtain ⟨loop, recorded, ready⟩ := step front h _ r outer order act shape
  refine ⟨mo, id, st, hm, resolved, passes, start, recorded, ready, loop.trans ?_⟩
  exact LoopReady.run_prefix back (rest := []) (by rw [List.append_nil]; exact ready) []

namespace Witness

/-- A local shadows constructor A. Its path and expression coincide,
and the invariant body still has to run after the initializer. -/
def localInit : LocalRecord :=
  ⟨⟨ident "S" 156, ⟨156,157⟩, ident "n" 160, 0, ⟨163,164⟩, ⟨156,166⟩⟩,
    ident "A" 163, ⟨163,164⟩, ⟨149,150⟩, ⟨149,150⟩, ⟨149,150⟩, ⟨153,154⟩, ⟨145,155⟩⟩

def localMethods : ImplItem :=
  { orderedMethods with items := orderedMethods.items.take 2 ++ [
    ⟨false, .action, ident "start" 130, none, [], ty "S" 141,
      localInit.body ⟨143,168⟩, ⟨123,168⟩, []⟩,
    ⟨false, .fn, ident "safe" 176, receiver 181, [], ty "Bool" 190,
      .mk [] (.mk (.unary .not (.mk (.unary .not (.mk (.bool true) ⟨199,203⟩)) ⟨198,203⟩))
        ⟨197,203⟩) ⟨195,205⟩, ⟨173,205⟩, []⟩] }

def localGraph := withMethods localMethods

def localHeader : Header := (some localMethods.ty, localMethods.items[2]'(by decide))

def afterLocal : Visits :=
  [⟨(some localMethods.ty, localMethods.items[3]'(by decide)), .predicate rfl
    (outer := ⟨195,205⟩) (nest := .neg ⟨197,203⟩ (.neg ⟨198,203⟩ (.lit true ⟨199,203⟩))) rfl⟩]

theorem local_callables :
    ∃ src f mo id st, Valid localGraph "demo" src ∧ localGraph.files = [f] ∧
      Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast "demo" = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      declarationRun localGraph f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
      let mid := localInit.finish id localHeader (afterVisits id st (firstThree.take 2))
      localInit.Recorded id localHeader mid ∧
      LoopReady src.layout id (afterLocal.map Sigma.fst) mid ∧
      Check.defineCallables.run st = .ok ([], afterVisits id mid afterLocal) := by
  have valid : ∃ src, Valid localGraph "demo" src := by
    simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src, v⟩ := valid
  let f := localGraph.files[0]'(by decide)
  have hf : localGraph.files = [f] := rfl
  obtain ⟨mo, id, st, run⟩ := define_local_callables v hf (firstThree.take 2)
    afterLocal localHeader localInit ⟨143,168⟩ rfl rfl rfl
  exact ⟨src, f, mo, id, st, v, hf, run⟩

end Witness
end Pipeline.Surface.Tr.Fragment
