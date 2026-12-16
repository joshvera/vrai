import Pipeline.Surface.Tr.FragmentCaptureState

/-! # Experimental F0019 / #248, the capture model's recorded actions -/

namespace Pipeline.Surface.Tr.Fragment
namespace Capture
open _root_.Surface _root_.Surface.Check Witness

def expanded : List _root_.Surface.ModelEntry :=
  spec.entries ++ model.entries.drop 1

/-- The selected spec supplies the first two settings in unit zero.
All remaining model entries follow them in source order. -/
theorem entries_in {id st} (r : Ready id st) :
    entriesIn st = .ok (expanded, 0) := by
  have root : { st with cur := 0 } = st := by rw [← r.cur]
  unfold entriesIn
  rw [r.entries]
  change (do
    let a ← forIn (.spec (path "behavior" 390) ⟨383,399⟩ :: model.entries.drop 1) _ _
    pure _ : E _) = _
  rw [List.forIn_cons]
  dsimp only
  rw [root, find_spec r]
  rfl

/-- The recorded action spans select these definitions in the entry unit. -/
def Actions (x : String) (st : St) : Prop :=
  st.fnDefs.get? "S::start" = some ((start x).2, 0) ∧
  st.fnDefs.get? "S::step" = some (Witness.step x, 0)

theorem action_frame (x : String) (id eid : Nat) (st : St) :
    (lowered id (result x id eid st)).fnDefs = st.fnDefs := by
  have law : lawCopy (start x).1 (start x).2 = false := by
    change lawCopy (start "").1 (start "").2 = false
    decide
  simp only [lowered, stateSet, actionRefs, resolve, result, compared, permitted,
    after, finish, leaveBody, written, defaulted, used, tagged, bound,
    IntRecord.finish, IntRecord.written, saveType, enterBody, law,
    Bool.false_eq_true, ↓reduceIte]

theorem action_defs {x : String} {f : SourceFile} {s id st}
    (hf : (graph x).files = [f]) (entry : BodyStart s f.ast.items id st) (eid : Nat) :
    Actions x (lowered id (result x id eid st)) := by
  have fileEq : f = (graph x).files[0]'(by change 0 < 1; decide) :=
    List.singleton_inj.mp hf.symm
  have installed := entry.inputs
  rw [fileEq] at installed
  change ∀ h ∈ start x :: header x :: predicates x, _ at installed
  unfold Actions
  rw [action_frame]
  exact ⟨(installed (start x) (.head _)).2.2.2, (installed (header x) (.tail _ (.head _))).2.2.2⟩

def actionBehavior (x : String) : Behavior :=
  ⟨0, "S", ((start x).2, 0, "S::start"), (Witness.step x, 0, "S::step")⟩

theorem behavior_of {x : String} {id st} (r : Ready id st) (refs : ResolvedRefs st)
    (defs : Actions x st) (effects : st.effects = []) :
    behaviorOf st = .ok (actionBehavior x) := by
  have i : settingIn expanded "init" = some (methodRef "start" 338 346) := by rfl
  have n : settingIn expanded "next" = some (methodRef "step" 355 362) := by rfl
  simp only [behaviorOf, entries_in r, Bind.bind, Except.bind, i, n, refPath, methodRef,
    pure, Except.pure, refs.1, refs.2.1, defs.1, defs.2, effects]
  rfl

/-- Read the selected source declarations without evaluating the bodies. -/
theorem source_actions {x : String} {src : Source} (v : Valid (graph x) "demo" src) :
    src.layout.state = "S" ∧ src.init = ⟨["S", "start"], (start x).2⟩ ∧
    src.next = ⟨["S", "step"], Witness.step x⟩ := by
  have h := v.1
  unfold read at h
  dsimp only [graph, withMethods] at h
  simp only [List.filterMap_cons, List.filterMap_nil] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, _, s, hs, _, _, q, hq, _, _, rfl⟩ := h
  have owner := congrArg (Option.map (fun s => s.state)) hs
  have actions := congrArg (Option.map (fun t => (t.1.init, t.1.next))) hq
  refine ⟨Option.some.inj owner.symm, ?_⟩
  exact Prod.mk.inj (Option.some.inj actions.symm)

/-- Tie the recorded keys to the declarations and paths selected by
the independent reader. The two triples are the inputs to stepActOf. -/
def BehaviorResult (x : String) (src : Source) : Prop :=
  ∃ last, Front.run (graph x) "demo" = .ok last ∧
    entriesIn last = .ok (expanded, 0) ∧ ResolvedRefs last ∧
    last.fnDefs.get? "S::start" = some (src.init.decl, 0) ∧
    last.fnDefs.get? "S::step" = some (src.next.decl, 0) ∧
    behaviorOf last = .ok ⟨0, src.layout.state,
      (src.init.decl, 0, "::".intercalate src.init.path),
      (src.next.decl, 0, "::".intercalate src.next.path)⟩

theorem recorded_behavior {x : String} {src : Source} (v : Valid (graph x) "demo" src) :
    BehaviorResult x src := by
  obtain ⟨f, mo, id, eid, st, hf, _, _, _, entry, _, _, effects, front, _, _, _, refs, _⟩ :=
    front_ok v
  have defs := action_defs hf entry eid
  obtain ⟨i, e, t, same, _, ready, _⟩ := state_ok v
  have eq := Except.ok.inj (same.symm.trans front)
  rw [eq] at ready
  have behavior := behavior_of ready refs defs effects
  obtain ⟨owner, init, next⟩ := source_actions v
  refine ⟨_, front, entries_in ready, refs, ?_⟩
  rw [owner, init, next]
  exact ⟨defs.1, defs.2, behavior⟩

end Capture

theorem Witness.capture_behavior :
    ∃ src, Valid (Witness.graph "__s") "demo" src ∧ Capture.BehaviorResult "__s" src := by
  obtain ⟨src, valid⟩ := Witness.capture_valid
  exact ⟨src, valid, Capture.recorded_behavior valid⟩

end Pipeline.Surface.Tr.Fragment
