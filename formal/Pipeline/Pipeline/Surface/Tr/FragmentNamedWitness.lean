import Pipeline.Surface.Tr.FragmentNamedPass

/-! # Experimental F0019 / #248, the named predicate after a match action -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

namespace Witness
open Capture

/-- Replace the predicate suffix freely within the independent judgment.
The start and match action bodies are those of the renamed control. -/
theorem named_after_match {i : ImplItem} {src : Source} (v : Valid (withMethods i) "demo" src)
    (front : Visits) (h : Header) (r : NamedLt) (shape : r.Shape h)
    (order : ((withMethods i).files[0]'(by change 0 < 1; decide)).ast.items.flatMap headers =
      start "val" :: header "val" :: (front.map Sigma.fst ++ [h])) :
    ∃ f mo id eid st, (withMethods i).files = [f] ∧ Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast "demo" = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      declarationRun (withMethods i) f mo = .ok ([], st) ∧
      BodyStart src.layout f.ast.items id st ∧
      let last := r.finish id h (afterVisits id (after "val" id eid st) front)
      Check.defineCallables.run st = .ok ([], last) ∧ r.Recorded id h last ∧
      statePredFn last .int (fun _ => none) (h.2, 0, headerKey h) = .ok r.target := by
  obtain ⟨f, mo, hf, hm, resolved, defined, calls, st, id, sp, passes, tables,
    declared, specs, _, _, entry⟩ := define_consts v
  have file : f = (withMethods i).files[0]'(by change 0 < 1; decide) :=
    List.singleton_inj.mp hf.symm
  have seq : f.ast.items.flatMap headers =
      start "val" :: header "val" :: (front.map Sigma.fst ++ [h]) := by
    rw [file]; exact order
  have ready := recording_start v hf entry
  rw [seq] at ready
  have mem : _root_.Surface.Item.type
      ⟨ident "E" 5, [], .variant [⟨ident "A" 11, .none, ⟨11,12⟩⟩,
        ⟨ident "B" 15, .none, ⟨15,16⟩⟩], ⟨0,16⟩⟩ ∈ f.ast.items := by
    rw [file]; exact .head _
  obtain ⟨eid, k, found, layout, decl⟩ := tables.installed _ mem "E" rfl
  obtain ⟨cs, given, kind, _⟩ := decl
  change _root_.Surface.TypeDef.variant _ = _ at given
  cases given
  subst k
  have enum : st.types[eid]? = some ⟨"E", tags⟩ := by
    rw [specs.types, declared.types, layout]; rfl
  have ctor : st.ctors.get? "A" = some [(eid,0)] := by
    rw [specs.ctors, declared.ctors, tables.lookup, file]
    simp only [withMethods, List.getElem_cons_zero, List.flatMap_cons, itemHits, ident, found]
    rfl
  have empty : st.consts.contains "A" = false := by
    rw [specs.written, declared.unchanged, tables.unchanged, file]
    change (∅ : Std.HashMap String _).contains "A" = false
    simp
  have hit := declared.owner.hit
  rw [declared.names] at hit
  have first := ready.inputs (start "val") (.head _)
  have owner : "S" = src.layout.state := first.2.2.1.1
  have fields := (init.inputs first.2.1 (outer := ⟨70,84⟩) rfl).2
  have slot : st.types[id]? = some ⟨src.layout.state, state⟩ := by
    rw [specs.types, declared.types]
    exact init.layout v hf tables hit fields
  obtain ⟨run₁, actions⟩ := init.advance ready rfl (outer := ⟨70,84⟩) rfl slot []
  have law : lawCopy (start "val").1 (start "val").2 = false := by decide
  have name := ready.scope.hit
  have runStep : let t := after "val" id eid st
      (bodyLoop (header "val" :: (front.map Sigma.fst ++ [h])) []).run
        (init.finish id (start "val") st) = (bodyLoop (front.map Sigma.fst ++ [h]) []).run t ∧
      Recorded "val" id eid t ∧ LoopReady src.layout id (front.map Sigma.fst ++ [h]) t := by
    rw [← owner] at slot name
    refine advance actions (by decide) (eid := eid) ?_ ?_ ?_ ?_ ?_ [] <;>
      simp only [IntRecord.finish, leaveBody, IntRecord.written, saveType, enterBody,
        law, Bool.false_eq_true, ↓reduceIte, empty, ctor, enum, name, slot]
  obtain ⟨run₂, _, visits⟩ := runStep
  obtain ⟨run₃, tail⟩ := LoopReady.prefix front [h] visits []
  have label := r.fields (tail.inputs h (.head _)).2.1 shape (by rw [fields]; rfl)
  have same : r.field.text = "n" := by
    rw [fields] at label
    exact (Prod.mk.inj (List.cons.inj label.symm).1).1
  have plain : NamedLt.Plain st :=
    ⟨declaration_effects v hf hm passes, declaration_transparent v hf hm passes,
     entry.fresh.expected, entry.fresh.monoExpected⟩
  have frame : NamedLt.Plain (after "val" id eid st) ∧
      (after "val" id eid st).types = st.types := by
    simp only [after, finish, leaveBody, written, defaulted, used, tagged, bound,
      IntRecord.finish, IntRecord.written, saveType, enterBody, law, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨plain.effects, plain.clear, plain.wants, plain.mono⟩, trivial⟩
  obtain ⟨run₄, saved, done, translated⟩ := r.checked tail shape (frame.1.visits id front)
    (by rw [afterVisits_types, frame.2, same]; exact slot) []
  refine ⟨f, mo, id, eid, st, hf, hm, resolved, passes, entry, ?_, saved, translated⟩
  rw [entry.traversal, seq, run₁, run₂, run₃, run₄, bodyLoop_nil _ _ done.pending]

def namedLt : NamedLt :=
  ⟨⟨⟨303,304⟩, ident "n" 305, ⟨303,306⟩, 2, ⟨309,310⟩, ⟨303,310⟩⟩,
    ident "s" 303, ⟨303,304⟩⟩

def namedHeader : Header :=
  (some (ident "S" 42),
    ⟨false, .fn, ident "safe" 279, none, [.mk (ident "s" 284) (ty "S" 287) ⟨284,288⟩],
      ty "Bool" 293, .mk [] (namedLt.term namedLt.kind) ⟨298,312⟩, ⟨276,312⟩, []⟩)

theorem named_source {src : Source} (v : Valid named "demo" src) :
    src.invariant = ⟨["S", "safe"], namedHeader.2⟩ := by
  have h := v.1
  unfold read at h
  dsimp only [named, withMethods] at h
  simp only [List.filterMap_cons, List.filterMap_nil] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, hq, _, _, rfl⟩ := h
  have selected := congrArg (Option.map (fun t => t.1.invariant)) hq
  exact Option.some.inj selected.symm

/-- Non-vacuity with the invariant chosen by the independent request reader. -/
theorem named_predicate :
    ∃ src f mo id st last, Valid named "demo" src ∧ named.files = [f] ∧
      Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast "demo" = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      declarationRun named f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
      Check.defineCallables.run st = .ok ([], last) ∧ namedLt.Recorded id namedHeader last ∧
      statePredFn last .int (fun _ => none)
        (src.invariant.decl, 0, "::".intercalate src.invariant.path) = .ok namedLt.target := by
  obtain ⟨src, v, _⟩ := named_valid
  let permit : RecordingCase allowed :=
    .predicate rfl (outer := ⟨263,271⟩) (nest := .lit true ⟨265,269⟩) rfl
  have shape : namedLt.Shape namedHeader :=
    ⟨rfl, rfl, ⟨ident "s" 284, ty "S" 287, ⟨284,288⟩, rfl⟩, ⟨⟨298,312⟩, rfl⟩⟩
  have req := named_source v
  unfold named at v
  obtain ⟨f, mo, id, eid, st, hf, hm, resolved, passes, entry, run, saved, translated⟩ :=
    named_after_match v [⟨allowed, permit⟩] namedHeader namedLt shape rfl
  refine ⟨src, f, mo, id, st, _, v, hf, hm, resolved, passes, entry, run, saved, ?_⟩
  rw [req]
  exact translated

/-- The state formal shadows constructor A. The initializer follows
the comparison, so the proof must also keep its recording slots free. -/
def shadowLt : NamedLt :=
  ⟨⟨⟨147,148⟩, ident "n" 149, ⟨147,150⟩, 7, ⟨153,154⟩, ⟨147,154⟩⟩,
    ident "A" 147, ⟨147,148⟩⟩

def shadowHeader : Header :=
  (some orderedMethods.ty,
    ⟨false, .fn, ident "safe" 126, none, [.mk (ident "A" 131) (ty "S" 134) ⟨131,135⟩],
      ty "Bool" 140, .mk [] (shadowLt.term shadowLt.kind) ⟨145,155⟩, ⟨123,155⟩, []⟩)

def shadowGraph : Graph :=
  withMethods {orderedMethods with items := orderedMethods.items.set 2 shadowHeader.2}

theorem shadow_predicate :
    ∃ src f mo id st, Valid shadowGraph "demo" src ∧ shadowGraph.files = [f] ∧
      Effects.models f.ast = [mo] ∧ declarationRun shadowGraph f mo = .ok ([], st) ∧
      let t := shadowLt.finish id shadowHeader (afterVisits id st (firstThree.take 2))
      Check.defineCallables.run st = (bodyLoop [lastHeader] []).run t ∧
      shadowLt.Recorded id shadowHeader t ∧ LoopReady src.layout id [lastHeader] t ∧
      statePredFn t .int (fun _ => none) (shadowHeader.2, 0, headerKey shadowHeader) =
        .ok shadowLt.target := by
  have valid : ((bounded shadowGraph "demo").map fun s => s.layout.fields.length) = some 1 := by
    decide +kernel
  obtain ⟨src, bounded, size⟩ := Option.map_eq_some_iff.mp valid
  have v := bounded_iff.mp bounded
  obtain ⟨f, mo, id, st, hf, hm, _, passes, _, step⟩ := recording_named v
  have file : f = shadowGraph.files[0]'(by decide) := List.singleton_inj.mp hf.symm
  have shape : shadowLt.Shape shadowHeader :=
    ⟨rfl, rfl, ⟨ident "A" 131, ty "S" 134, ⟨131,135⟩, rfl⟩, ⟨⟨145,155⟩, rfl⟩⟩
  exact ⟨src, f, mo, id, st, v, hf, hm, passes,
    step _ _ _ _ (by rw [file]; rfl) shape size⟩

end Witness
end Pipeline.Surface.Tr.Fragment
