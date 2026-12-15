import Pipeline.Surface.Tr.FragmentCaptureFront

/-! # Experimental F0019 / #248, the capture state in the translator

The front end returns a named struct. Its layout uses the single Int field
directly, provided the type is absent from the opaque type list.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

private theorem allocation_opaque (xs : List _root_.Surface.Item) (st : St) :
    (xs.foldl allocateItem st).opaqueTys = st.opaqueTys := by
  induction xs generalizing st with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, ih]
    cases i <;> rfl

theorem declaration_transparent {g m src f mo st} (v : Valid g m src)
    (hf : g.files = [f]) (hm : Effects.models f.ast = [mo])
    (run : declarationRun g f mo = .ok ([], st)) : st.opaqueTys = [] := by
  obtain ⟨file, model, files, models, _, _, _, t, _, _, passes, tables,
    declared, specs, _⟩ := define_consts v
  obtain rfl := List.singleton_inj.mp (files.symm.trans hf)
  obtain rfl := List.singleton_inj.mp (models.symm.trans hm)
  have eq : t = st := (Prod.mk.inj (Except.ok.inj (passes.symm.trans run))).2
  subst t
  rw [specs.written, declared.unchanged, tables.unchanged]
  exact allocation_opaque file.ast.items (Capture.initial g file model)

namespace Capture
open Witness

theorem layout_frame (x : String) (id eid : Nat) (st : St) :
    let last := lowered id (result x id eid st)
    last.types = st.types ∧ last.opaqueTys = st.opaqueTys := by
  have law : lawCopy (start x).1 (start x).2 = false := by
    change lawCopy (start "").1 (start "").2 = false
    decide
  simp only [lowered, stateSet, actionRefs, resolve, result, compared, permitted,
    after, finish, leaveBody, written, defaulted, used, tagged, bound,
    IntRecord.finish, IntRecord.written, saveType, enterBody, law,
    Bool.false_eq_true, ↓reduceIte, and_self]

theorem lowered_ready {id st} (r : Ready id st) : Ready id (lowered id st) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [lowered, stateSet, actionRefs, resolve, r.cur, r.root, r.uses, r.record,
      r.mono, r.synthetic, r.dispatch, r.entries, r.selected, r.init, r.next, r.invariant, r.constraint]

theorem stateful {st : St} (entries : st.model.entries = model.entries) :
    stateless st = false := by
  rw [stateless, entries]
  rfl

/-- Three levels suffice for the named struct, the field list and its
element (or the empty tail). Keep the unused fuel symbolic. -/
theorem lay_state {st : St} {id : Nat} {name : String}
    (clear : st.opaqueTys = []) (slot : st.types[id]? = some ⟨name, state⟩) (n : Nat) :
    Front.lay st (n + 3) (.def_ id) = some .int := by
  rw [Front.lay, clear]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, slot,
    Bind.bind, Option.bind, state, List.map_cons, List.map_nil]
  rw [Front.layAll, Front.lay, Front.layAll]
  rfl

theorem state_of {st : St} {id : Nat} {name : String}
    (ty : st.stateTy = some (.def_ id)) (clear : st.opaqueTys = [])
    (slot : st.types[id]? = some ⟨name, state⟩) :
    stateOf st = .ok (.def_ id, .int) := by
  have layout : Front.lay st Front.layDepth (.def_ id) = some .int :=
    lay_state clear slot (Front.layDepth - 3)
  unfold stateOf
  rw [ty]
  simp only [layout]
  rfl

/-- The stateful translation path on the actual front-end result. The type
identifier comes from the checked slot, independently of its numeric value. -/
def StateResult (x : String) (src : Source) : Prop :=
  ∃ id eid st,
    let checked := result x id eid st
    let last := lowered id checked
    Front.run (graph x) "demo" = .ok last ∧ last.effects = [] ∧
    Ready id last ∧ stateless last = false ∧
    last.opaqueTys = [] ∧ last.types[id]? = some ⟨src.layout.state, state⟩ ∧
    last.stateTy = some (.def_ id) ∧ stateOf last = .ok (.def_ id, .int) ∧
    ResolvedRefs last ∧ Recorded x id eid last ∧ PredicateTypes id last ∧
    last.typed = trace st.units[0]!.path x id eid ∧ last.wantAt = checked.wantAt ∧
    accept (graph x) "demo" = trFull last

theorem state_ok {x : String} {src : Source} (v : Valid (graph x) "demo" src) :
    StateResult x src := by
  obtain ⟨f, mo, id, eid, st, hf, hm, _, decl, entry, slot, _, effects, front, _,
    ty, _, refs, saved, types, postorder, wants, translation⟩ := front_ok v
  have order : f.ast.items.flatMap headers = start x :: header x :: predicates x := by
    have fileEq : f = (graph x).files[0]'(by change 0 < 1; decide) :=
      List.singleton_inj.mp hf.symm
    rw [fileEq]
    rfl
  have ready := lowered_ready (ready_to_lower v hf hm decl entry order eid)
  obtain ⟨table, opacity⟩ := layout_frame x id eid st
  have clear := opacity.trans (declaration_transparent v hf hm decl)
  rw [← table] at slot
  exact ⟨id, eid, st, front, effects, ready, stateful ready.entries, clear, slot, ty,
    state_of ty clear slot, refs, saved, types, postorder, wants, translation⟩

end Capture

theorem Witness.capture_state :
    ∃ src, Valid (Witness.graph "__s") "demo" src ∧ Capture.StateResult "__s" src := by
  obtain ⟨src, valid⟩ := Witness.capture_valid
  exact ⟨src, valid, Capture.state_ok valid⟩

end Pipeline.Surface.Tr.Fragment
