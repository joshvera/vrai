import Pipeline.Surface.Tr.FragmentRequestPlan

/-! # Experimental F0019 / #248, reference reads for methods and free functions -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check
open Capture (requested refsFor)

variable {f : SourceFile} {src : Source} {mo : ModelItem} {sp : SpecItem}
  {xs ys : Entries} {ps : Paths} {st last : St} {id : Nat} {b : Binding}
  {p : _root_.Surface.Path} {key : String}

theorem Chosen.lookup (choice : Chosen f src b) (start : BodyStart src.layout f.ast.items id st)
    (keep : Stable st last) (name : p.segments.map (·.text) = b.path) :
    last.fnDefs.get? (Paths.key p) = some (b.decl, 0) := by
  rw [keep.defs, Paths.key, name]
  exact choice.hit start

theorem Chosen.reference (choice : Chosen f src b)
    (start : BodyStart src.layout f.ast.items id st) (keep : Stable st last)
    (name : p.segments.map (·.text) = b.path) (rec : Paths.Recorded last p) (loc : Span) :
    refFn last (.mk (.path p) loc) = .ok (b.decl, 0, "::".intercalate b.path) := by
  rw [rec.ref (choice.lookup start keep name), Paths.key, name]

structure Predicate (last : St) (key : String) (b : Binding) : Prop where
  oneRef : ∃ e, refsFor last key = [e] ∧
    refFn last e = .ok (b.decl, 0, "::".intercalate b.path)

theorem Predicate.names (r : Predicate last key b) :
    (refsFor last key).mapM (refName last) = .ok [b.decl.name.text] := by
  obtain ⟨e,refs,found⟩ := r.oneRef
  simp only [refs, List.mapM_cons, refName, found, Bind.bind, Except.bind]
  rfl

/-- Includes failures of the actual predicate translator, with the same diagnostic. -/
theorem Predicate.terms (r : Predicate last key b) (S : TypedTLA.Ty) :
    (refsFor last key).mapM (statePred last S) =
      (statePredFn last S (fun _ => none) (b.decl, 0, "::".intercalate b.path)).map
        (fun t => [t]) := by
  obtain ⟨e,refs,found⟩ := r.oneRef
  simp only [refs, List.mapM_cons, statePred, statePredIn, found, Bind.bind, Except.bind]
  cases statePredFn last S (fun _ => none) (b.decl, 0, "::".intercalate b.path) <;> rfl

theorem Plan.predicate (h : Plan f src mo sp xs ys ps)
    (start : BodyStart src.layout f.ast.items id st) (keep : Stable st last)
    (entries : entriesIn last = .ok (xs ++ sp.entries ++ ys, 0))
    (choice : Chosen f src b) (name : p.segments.map (·.text) = b.path)
    (rec : Paths.Recorded last p) (other : key ≠ "init" ∧ key ≠ "next")
    (slot : ∃ e loc, settingIn mo.entries key = some e ∧ listOf e = [.mk (.path p) loc]) :
    Predicate last key b := by
  obtain ⟨e,loc,hit,form⟩ := slot
  have settingEq : setting last key = some e := by
    rw [setting, entriesOf, entries]
    exact (h.expansion.local_setting other).trans hit
  refine ⟨_, ?_, choice.reference start keep name rec loc⟩
  rw [refsFor, settingEq]
  exact form

theorem Plan.behavior (h : Plan f src mo sp xs ys ps)
    (start : BodyStart src.layout f.ast.items id st) (keep : Stable st last)
    (entries : entriesIn last = .ok (xs ++ sp.entries ++ ys, 0))
    (refs : ps.Resolved last) (effects : last.effects = [])
    (state : last.stateTy = some (.def_ id)) :
    behaviorOf last = .ok (requested src) := by
  obtain ⟨_, first⟩ := h.first
  obtain ⟨_, step⟩ := h.step
  have i := (h.expansion.action (.inl rfl)).trans first
  have n := (h.expansion.action (.inr rfl)).trans step
  have ai := h.targets.init.lookup start keep h.selected.initName
  have bn := h.targets.next.lookup start keep h.selected.nextName
  have a := refs.init
  have b := refs.next
  unfold Paths.Recorded at a b
  obtain ⟨fs, slot⟩ := start.owner.layout
  have ni : Paths.key ps.init = "::".intercalate src.init.path := by
    rw [Paths.key, h.selected.initName]
  have nn : Paths.key ps.next = "::".intercalate src.next.path := by
    rw [Paths.key, h.selected.nextName]
  simp only [behaviorOf, entries, Bind.bind, Except.bind, i, n, refPath, pure, Except.pure,
    a, b, ai, bn, effects, requested]
  rw [ni,nn]
  have shape := h.targets.init.shape
  rw [← h.selected.initName] at shape
  generalize ps.init = path at shape ⊢
  obtain ⟨parts, loc⟩ := path
  cases parts with
  | nil => simp at shape
  | cons x rest =>
    cases rest with
    | nil => simp [state, keep.types, slot]
    | cons y tail =>
      simp at shape
      rw [shape.2.2]
      simp [shape.1]

end Pipeline.Surface.Tr.Fragment.Inventory
