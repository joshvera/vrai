import Pipeline.Surface.Tr.FragmentLower

/-! # Experimental F0019 / #248, recursion checking for the capture graph

The checker records resolutions in `resAt`. Its recursion traversal instead
reads `refs`, the graph of calls made from bodies. The four model references
therefore coexist with an empty worklist for every action.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

/-- With no outgoing references, every action breaks out on the first
iteration. Functions and formulas are skipped, in any traversal order. -/
theorem mark_recursion_empty (st : St) (empty : st.refs = {}) :
    Check.markRecursion.run st = .ok ((), st) := by
  unfold Check.markRecursion
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind]
  generalize stepEq : (fun (p : String × Callable) (_ : PUnit) => _) = step
  have visit (a : String) (c : Callable) :
      (step (a, c) .unit).run st = .ok (.yield .unit, st) := by
    rw [← stepEq]
    cases c with
    | fn | formula => rfl
    | action ps ret =>
      dsimp only
      rw [empty, Std.HashMap.getD_empty]
      erw [Std.Legacy.Range.forIn_eq_forIn_range']
      have steps : ([:checkDepth] : Std.Legacy.Range).size = 99999 + 1 := by decide
      rw [steps, List.range'_succ, List.forIn_cons]
      rfl
  have walk (xs : List (String × Callable)) :
      (forIn xs PUnit.unit step).run st = .ok (.unit, st) := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      obtain ⟨a, c⟩ := p
      rw [List.forIn_cons, StateT.run_bind, visit]
      exact ih
  rw [walk]
  rfl

private theorem allocation_refs (xs : List _root_.Surface.Item) (st : St) :
    (xs.foldl allocateItem st).refs = st.refs := by
  induction xs generalizing st with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, ih]
    cases i <;> rfl

/-- No declaration pass installs a call edge. The state here is uniquely
determined by the file and selected model from independent validity. -/
theorem declaration_refs {g m src f mo st} (v : Valid g m src)
    (hf : g.files = [f]) (hm : Effects.models f.ast = [mo])
    (run : declarationRun g f mo = .ok ([], st)) : st.refs = {} := by
  obtain ⟨file, model, files, models, _, defined, calls, t, _, _, passes, tables,
    declared, specs, _⟩ := define_consts v
  obtain rfl := List.singleton_inj.mp (files.symm.trans hf)
  obtain rfl := List.singleton_inj.mp (models.symm.trans hm)
  have eq : t = st := (Prod.mk.inj (Except.ok.inj (passes.symm.trans run))).2
  subst t
  rw [specs.written, declared.unchanged, tables.unchanged]
  exact allocation_refs file.ast.items (Capture.initial g file model)

namespace Capture
open Witness

/-- The four capture bodies leave the reference graph unchanged. -/
theorem result_refs (x : String) (id eid : Nat) (st : St) :
    (result x id eid st).refs = st.refs := by
  have law : lawCopy (start x).1 (start x).2 = false := by
    change lawCopy (start "").1 (start "").2 = false
    decide
  simp only [result, compared, permitted, after, finish, leaveBody, written,
    defaulted, used, tagged, bound, IntRecord.finish, IntRecord.written,
    saveType, enterBody, law, Bool.false_eq_true, ↓reduceIte]

theorem lowered_refs (id : Nat) (st : St) :
    (lowered id st).refs = st.refs := by
  simp only [lowered, stateSet, actionRefs, resolve]

/-- The production checker returns the exact lowered state, including
both body recordings and model resolutions, with no diagnostic. -/
def Run (x : String) (src : Source) : Prop :=
  ∃ f mo id eid st, (graph x).files = [f] ∧ Effects.models f.ast = [mo] ∧
    Check.resolveModel f.ast "demo" = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
    declarationRun (graph x) f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
    st.types[id]? = some ⟨src.layout.state, state⟩ ∧
    let checked := result x id eid st
    let last := lowered id checked
    last.refs = {} ∧ Check.markRecursion.run last = .ok ((), last) ∧
    (Check.run false).run (initial (graph x) f mo) = .ok (info, last) ∧
    last.stateTy = some (.def_ id) ∧ last.pending = [] ∧
    ResolvedRefs last ∧ Recorded x id eid last ∧ PredicateTypes id last ∧
    last.typed = trace st.units[0]!.path x id eid ∧ last.wantAt = checked.wantAt

theorem run_ok {x : String} {src : Source} (v : Valid (graph x) "demo" src) :
    Run x src := by
  obtain ⟨f, mo, id, eid, st, hf, hm, resolved, decl, entry, slot, _, _, _, _, _,
    stateTy, queue, _, _, refs, saved, types, postorder, wants, remaining⟩ := through_lower v
  have empty : (lowered id (result x id eid st)).refs = {} := by
    rw [lowered_refs, result_refs]
    exact declaration_refs v hf hm decl
  have done := mark_recursion_empty _ empty
  refine ⟨f, mo, id, eid, st, hf, hm, resolved, decl, entry, slot, empty, done, ?_,
    stateTy, queue, refs, saved, types, postorder, wants⟩
  rw [remaining, StateT.run_bind, done]
  rfl

end Capture

theorem Witness.capture_run :
    ∃ src, Valid (Witness.graph "__s") "demo" src ∧ Capture.Run "__s" src := by
  obtain ⟨src, valid⟩ := Witness.capture_valid
  exact ⟨src, valid, Capture.run_ok valid⟩

end Pipeline.Surface.Tr.Fragment
