import Pipeline.Surface.Tr.FragmentCovered

/-! # Experimental F0019 / #248, named predicates anywhere in the callable pass -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check CoveredBody

variable {s : Schema} {id cut : Nat} {st t : St} {h : Header}

def afterCovered (id : Nat) (st : St) (xs : Covered) : St :=
  xs.foldl (fun acc a => a.2.finish id acc) st

/-- The untouched suffix can contain arbitrary headers. Incoming diagnostics
are threaded unchanged. The cutoff can coincide with the first start byte. -/
theorem covered_prefix (xs : Covered) (hs : List Header)
    (ready : LoopReady s id (xs.map Sigma.fst ++ hs) st)
    (scalar : Scalar s id st) (ordinary : st.synthetic = false)
    (late : ∀ k ∈ xs.map Sigma.fst, cut ≤ k.2.span.lo) (ds : List Check.Diag) :
    let t := afterCovered id st xs
    (bodyLoop (xs.map Sigma.fst ++ hs) ds).run st = (bodyLoop hs ds).run t ∧
    LoopReady s id hs t ∧ Earlier cut st t ∧ t.synthetic = false := by
  induction xs generalizing st with
  | nil => exact ⟨rfl, ready, Earlier.refl _ _, ordinary⟩
  | cons a xs ih =>
    simp only [List.map_cons, List.cons_append] at ready late ⊢
    obtain ⟨first, tail⟩ := a.2.advance ready scalar ds
    obtain ⟨head, rest⟩ := List.forall_mem_cons.mp late
    have keep := a.2.keeps id st (ready.inputs _ (.head _)).1 head
    obtain ⟨loop, done, kept, restored⟩ :=
      ih tail (scalar.transfer keep.toStable) (a.2.restored id st) rest
    exact ⟨first.trans loop, done, keep.trans kept, restored⟩

namespace NamedLt

/-- Sufficient data to translate in a later checker state. Everything
here is obtained from the run and independent source typing below. -/
structure Available (r : NamedLt) (s : Schema) (id : Nat) (h : Header) (st : St) : Prop where
  shape : r.Shape h
  input : BodyInput s h
  positions : r.Positions h.2.span
  plain : Plain st
  slot : st.types[id]? = some ⟨s.state, .struct [⟨r.field.text, .int⟩]⟩
  saved : r.Recorded id h st

namespace Available
variable {r : NamedLt}

theorem transfer (a : r.Available s id h st) (keep : Earlier cut st t)
    (early : h.2.span.hi ≤ cut) : r.Available s id h t :=
  ⟨a.shape, a.input, a.positions, keep.toStable.plain a.plain, keep.types.symm ▸ a.slot,
    keep.recorded a.saved a.positions early⟩

theorem translate (a : r.Available s id h st) :
    statePredFn st .int (fun _ => none) (h.2, 0, headerKey h) = .ok r.target :=
  r.translate a.shape a.input a.plain a.saved a.slot

/-- The recorded resolution, including its key, selects the actual checked
definition. No spelling-based fallback is needed. -/
theorem reference (a : r.Available s id h st) (p : _root_.Surface.Path) (sp : Span)
    (resolved : st.resAt.get? (0,p.span.lo,p.span.hi) = some (.fn (headerKey h))) :
    let e : SExpr := .mk (.path p) sp
    refFn st e = .ok (h.2, 0, headerKey h) ∧ statePred st .int e = .ok r.target := by
  have found : refFn st (.mk (.path p) sp) = .ok (h.2, 0, headerKey h) := by
    simp only [refFn, refPath, pathKey, Bind.bind, Except.bind, pure, Except.pure,
      resolved, a.saved.definition]
  refine ⟨found, ?_⟩
  simp only [statePred, statePredIn, found]
  exact a.translate

end Available

def checkedState (r : NamedLt) (id : Nat) (h : Header) (st : St) (pre post : Covered) : St :=
  afterCovered id (r.finish id h (afterCovered id st pre)) post

theorem through_bodies (r : NamedLt) (pre post : Covered)
    (ready : LoopReady s id (pre.map Sigma.fst ++ h :: post.map Sigma.fst) st)
    (shape : r.Shape h) (scalar : Scalar s id st) (plain : Plain st)
    (ordinary : st.synthetic = false) (ds : List Check.Diag) :
    let mid := r.finish id h (afterCovered id st pre)
    let last := r.checkedState id h st pre post
    (bodyLoop (pre.map Sigma.fst ++ h :: post.map Sigma.fst) ds).run st = .ok (ds, last) ∧
    Stable st last ∧ Earlier h.2.span.hi mid last ∧ last.cur = 0 ∧ last.synthetic = false ∧
    r.Available s id h last := by
  obtain ⟨first, atH, before, _⟩ := covered_prefix pre (h :: post.map Sigma.fst)
    ready scalar ordinary (cut := 0) (fun _ _ => Nat.zero_le _) ds
  obtain ⟨placed, input, _⟩ := atH.inputs _ (.head _)
  obtain ⟨_, fields, _⟩ := scalar.layout
  have eq := r.fields input shape (by rw [fields]; rfl)
  have atSlot := (scalar.transfer before.toStable).slot eq
  obtain ⟨step, saved, tail⟩ := r.advance atH shape atSlot (by simp) ds
  have current := (CoveredBody.comparison r shape).keeps id (afterCovered id st pre)
    placed (Nat.zero_le _)
  have combined := before.toStable.trans current.toStable
  have available : r.Available s id h (r.finish id h (afterCovered id st pre)) :=
    ⟨shape, input, r.positions placed shape, combined.plain plain,
      (scalar.transfer combined).slot eq, saved⟩
  have sep := (List.pairwise_cons.mp atH.ordered).1
  have rest := covered_prefix post [] (cut := h.2.span.hi)
    (by rw [List.append_nil]; exact tail) (scalar.transfer combined) rfl sep ds
  simp only [List.append_nil] at rest
  obtain ⟨loop, done, later, restored⟩ := rest
  exact ⟨first.trans (step.trans (loop.trans (bodyLoop_nil _ _ done.pending))),
    combined.trans later.toStable, later, done.scope.plain.cur, restored,
    available.transfer later (Nat.le_refl _)⟩

end NamedLt
/-- Start from independent validity, with no assumptions about recordings,
checker success or translation. The singleton restriction chooses the Int
target, and the ordered cases delimit the body syntax proved here. -/
theorem define_covered {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) (pre post : Covered) (r : NamedLt)
    (order : f.ast.items.flatMap headers = pre.map Sigma.fst ++ h :: post.map Sigma.fst)
    (shape : r.Shape h) (size : src.layout.fields.length = 1) :
    ∃ mo id st, Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      declarationRun g f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
      let mid := r.finish id h (afterCovered id st pre)
      let last := r.checkedState id h st pre post
      Check.defineCallables.run st = .ok ([], last) ∧
      Stable st last ∧ Earlier h.2.span.hi mid last ∧ last.cur = 0 ∧ last.synthetic = false ∧
      r.Available src.layout id h last ∧
      statePredFn last .int (fun _ => none) (h.2, 0, headerKey h) = .ok r.target := by
  obtain ⟨file, mo, files, hm, resolved, defined, calls, st, id, sp, passes, tables,
    declared, specs, _, _, start⟩ := define_consts v
  obtain rfl := List.singleton_inj.mp (files.symm.trans hf)
  have ready := recording_start v hf start
  rw [order] at ready
  have input := (ready.inputs h (List.mem_append_right _ (.head _))).2.1
  have fields := r.fields input shape size
  have hit := declared.owner.hit
  rw [declared.names] at hit
  have slot := IntRecord.int_layout v hf tables hit fields
  have scalar : Scalar src.layout id st :=
    ⟨⟨r.field.text, fields, by rw [specs.types, declared.types, slot]⟩, start.fresh.fields⟩
  have plain : NamedLt.Plain st :=
    ⟨declaration_effects v hf hm passes, declaration_transparent v hf hm passes,
     start.fresh.expected, start.fresh.monoExpected⟩
  obtain ⟨loop, stable, keep, cur, restored, a⟩ :=
    r.through_bodies pre post ready shape scalar plain start.fresh.synthetic []
  exact ⟨mo, id, st, hm, resolved, passes, start, by rw [start.traversal, order, loop],
    stable, keep, cur, restored, a, a.translate⟩

end Pipeline.Surface.Tr.Fragment
