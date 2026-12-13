import Pipeline.Surface.Tr.FragmentRecursion

/-! # Experimental F0019 / #248, front-end success for the capture graph

The effect-free wrapper writes an empty list after checking. The checker
already has that list, so the exact lowered state reaches translation.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

private theorem allocation_effects (xs : List _root_.Surface.Item) (st : St) :
    (xs.foldl allocateItem st).effects = st.effects := by
  induction xs generalizing st with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, ih]
    cases i <;> rfl

theorem declaration_effects {g m src f mo st} (v : Valid g m src)
    (hf : g.files = [f]) (hm : Effects.models f.ast = [mo])
    (run : declarationRun g f mo = .ok ([], st)) : st.effects = [] := by
  obtain ⟨file, model, files, models, _, _, _, t, _, _, passes, tables,
    declared, specs, _⟩ := define_consts v
  obtain rfl := List.singleton_inj.mp (files.symm.trans hf)
  obtain rfl := List.singleton_inj.mp (models.symm.trans hm)
  have eq : t = st := (Prod.mk.inj (Except.ok.inj (passes.symm.trans run))).2
  subst t
  rw [specs.written, declared.unchanged, tables.unchanged]
  exact allocation_effects file.ast.items (Capture.initial g file model)

/-- Reuse the exact checker state when the effect-free update is the identity. -/
theorem front_from_run {g m src f mo info st} (v : Valid g m src)
    (hf : g.files = [f]) (hm : Effects.models f.ast = [mo])
    (run : (Check.run false).run (Capture.initial g f mo) = .ok (info, st))
    (effects : st.effects = []) : Front.run g m = .ok st ∧ accept g m = trFull st := by
  have front : Front.run g m = .ok st := by
    obtain ⟨file, model, files, models, _, _, eq⟩ := front_plain v
    obtain rfl := List.singleton_inj.mp (files.symm.trans hf)
    obtain rfl := List.singleton_inj.mp (models.symm.trans hm)
    rw [eq]
    dsimp only
    unfold Capture.initial at run
    rw [run]
    change Except.ok { st with effects := [] } = Except.ok st
    rw [← effects]
  refine ⟨front, ?_⟩
  rw [accept_plain v, front]
  rfl

namespace Capture
open Witness

theorem lowered_result_effects (x : String) (id eid : Nat) (st : St) :
    (lowered id (result x id eid st)).effects = st.effects := by
  have law : lawCopy (start x).1 (start x).2 = false := by
    change lawCopy (start "").1 (start "").2 = false
    decide
  simp only [lowered, stateSet, actionRefs, resolve, result, compared, permitted,
    after, finish, leaveBody, written, defaulted, used, tagged, bound,
    IntRecord.finish, IntRecord.written, saveType, enterBody, law,
    Bool.false_eq_true, ↓reduceIte]

/-- Both runs return the same state. Acceptance still has to translate it. -/
def FrontResult (x : String) (src : Source) : Prop :=
  ∃ f mo id eid st, (graph x).files = [f] ∧ Effects.models f.ast = [mo] ∧
    Check.resolveModel f.ast "demo" = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
    declarationRun (graph x) f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
    st.types[id]? = some ⟨src.layout.state, state⟩ ∧
    let checked := result x id eid st
    let last := lowered id checked
    (Check.run false).run (initial (graph x) f mo) = .ok (info, last) ∧
    last.effects = [] ∧ Front.run (graph x) "demo" = .ok last ∧
    last.refs = {} ∧ last.stateTy = some (.def_ id) ∧ last.pending = [] ∧
    ResolvedRefs last ∧ Recorded x id eid last ∧ PredicateTypes id last ∧
    last.typed = trace st.units[0]!.path x id eid ∧ last.wantAt = checked.wantAt ∧
    accept (graph x) "demo" = trFull last

theorem front_ok {x : String} {src : Source} (v : Valid (graph x) "demo" src) :
    FrontResult x src := by
  obtain ⟨f, mo, id, eid, st, hf, hm, resolved, decl, entry, slot, empty, _, run,
    stateTy, queue, refs, saved, types, postorder, wants⟩ := run_ok v
  let last := lowered id (result x id eid st)
  have effects : last.effects = [] :=
    (lowered_result_effects x id eid st).trans (declaration_effects v hf hm decl)
  obtain ⟨front, translation⟩ := front_from_run v hf hm run effects
  exact ⟨f, mo, id, eid, st, hf, hm, resolved, decl, entry, slot, run, effects,
    front, empty, stateTy, queue, refs, saved, types, postorder, wants, translation⟩

end Capture

theorem Witness.capture_front :
    ∃ src, Valid (Witness.graph "__s") "demo" src ∧ Capture.FrontResult "__s" src := by
  obtain ⟨src, valid⟩ := Witness.capture_valid
  exact ⟨src, valid, Capture.front_ok valid⟩

end Pipeline.Surface.Tr.Fragment
