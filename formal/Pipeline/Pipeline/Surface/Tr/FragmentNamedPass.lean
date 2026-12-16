import Pipeline.Surface.Tr.FragmentNamedTr

/-! # Experimental F0019 / #248, named predicates in the callable pass -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

namespace NamedLt
variable {s : Schema} {id : Nat} {h : Header} {hs : List Header} {st : St}

theorem Plain.visits (plain : Plain st) (id : Nat) (front : Visits) :
    Plain (afterVisits id st front) := by
  induction front generalizing st with
  | nil => exact plain
  | cons a as ih =>
    change Plain (afterVisits id (a.2.finish id st) as)
    apply ih
    rcases a with ⟨h, c⟩
    cases c with
    | @predicate _ _ _ spans _ _ =>
      change Plain {leaveBody st (saveBools (enterBody id h st) (headerKey h) spans) with cur := 0}
      rw [saveBools_frame]
      exact ⟨plain.effects, plain.clear, plain.wants, plain.mono⟩
    | receiver | parameter =>
      cases syn : lawCopy h.1 h.2 <;> constructor <;>
        simp [RecordingCase.finish, leaveBody, saveType, saveLocal, syn, enterBody,
          plain.effects, plain.clear, plain.wants, plain.mono]

theorem frame (r : NamedLt) (id : Nat) (h : Header) (plain : Plain st) :
    Plain (r.finish id h st) ∧ (r.finish id h st).types = st.types := by
  cases syn : lawCopy h.1 h.2 <;> refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [finish, leaveBody, FieldLt.written, saveType, saveLocal, syn, enterBody,
      plain.effects, plain.clear, plain.wants, plain.mono]

theorem fields (r : NamedLt) (input : BodyInput s h) (shape : r.Shape h)
    (size : s.fields.length = 1) : s.fields = [(r.field.text, .int)] := by
  have lookup := (r.inputs input shape).2
  obtain ⟨⟨label, ty⟩, eq⟩ := List.length_eq_one_iff.mp size
  rw [eq, List.lookup_cons] at lookup
  split at lookup
  · rename_i key
    cases lookup
    rw [eq, beq_iff_eq.mp key]
  · contradiction

/-- Compose body checking with translation in the very state it writes. -/
theorem checked (r : NamedLt) (ready : LoopReady s id (h :: hs) st) (shape : r.Shape h)
    (plain : Plain st) (slot : st.types[id]? = some ⟨s.state, .struct [⟨r.field.text, .int⟩]⟩)
    (ds : List Check.Diag) :
    let t := r.finish id h st
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run t ∧
    r.Recorded id h t ∧ LoopReady s id hs t ∧
    statePredFn t .int (fun _ => none) (h.2, 0, headerKey h) = .ok r.target := by
  obtain ⟨run, saved, tail⟩ := r.advance ready shape slot (by simp) ds
  obtain ⟨out, types⟩ := r.frame id h plain
  exact ⟨run, saved, tail, r.translate shape (ready.inputs h (.head _)).2.1 out saved
    (types ▸ slot : (r.finish id h st).types[id]? = _)⟩

end NamedLt

/-- Any covered prefix and arbitrary suffix. The singleton restriction
selects the scalar target layout. Validity determines the field and sort. -/
theorem recording_named {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f mo id st, g.files = [f] ∧ Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      declarationRun g f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
      ∀ (front : Visits) (h : Header) (rest : List Header) (r : NamedLt),
        f.ast.items.flatMap headers = front.map Sigma.fst ++ h :: rest →
        r.Shape h → src.layout.fields.length = 1 →
        let t := r.finish id h (afterVisits id st front)
        Check.defineCallables.run st = (bodyLoop rest []).run t ∧
        r.Recorded id h t ∧ LoopReady src.layout id rest t ∧
        statePredFn t .int (fun _ => none) (h.2, 0, headerKey h) = .ok r.target := by
  obtain ⟨f, mo, hf, hm, resolved, defined, calls, st, id, sp, passes, tables,
    declared, specs, _, _, start⟩ := define_consts v
  refine ⟨f, mo, id, st, hf, hm, resolved, passes, start, ?_⟩
  intro front h rest r order shape size
  have plain : NamedLt.Plain st :=
    ⟨declaration_effects v hf hm passes, declaration_transparent v hf hm passes,
     start.fresh.expected, start.fresh.monoExpected⟩
  have ready := recording_start v hf start
  rw [order] at ready
  obtain ⟨loop, tail⟩ := LoopReady.prefix front (h :: rest) ready []
  have fields := r.fields (tail.inputs h (.head _)).2.1 shape size
  have hit := declared.owner.hit
  rw [declared.names] at hit
  have slot := IntRecord.int_layout v hf tables hit fields
  rw [start.traversal, order, loop]
  exact r.checked tail shape (plain.visits id front)
    (by rw [afterVisits_types, specs.types, declared.types, slot]) []

end Pipeline.Surface.Tr.Fragment
