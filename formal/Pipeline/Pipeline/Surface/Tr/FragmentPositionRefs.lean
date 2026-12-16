import Pipeline.Surface.Tr.FragmentPositionInputs

/-! # Experimental F0019 / #248, exact reference reads on the lowered state -/

namespace Pipeline.Surface.Tr.Fragment.Positions
open _root_.Surface _root_.Surface.Check

variable {p : Positions} {id : Nat} {st t : St} {src : Source} {f : SourceFile}

def expanded (p : Positions) : List _root_.Surface.ModelEntry :=
  p.spec.entries ++ p.model.entries.drop 1

theorem entries_in (r : Ready p id st) :
    entriesIn st = .ok (p.expanded, 0) := by
  have root : { st with cur := 0 } = st := by rw [← r.cur]
  unfold entriesIn
  rw [r.entries]
  change (do
    let a ← forIn (.spec p.useSpec p.useEntry :: p.model.entries.drop 1) _ _
    pure _ : E _) = _
  rw [List.forIn_cons]
  dsimp only
  rw [root, find_spec r]
  rfl

structure References (p : Positions) (src : Source) (st : St) : Prop where
  init : refFn st (p.init.ref "start") = .ok (src.init.decl, 0, "::".intercalate src.init.path)
  next : refFn st (p.next.ref "step") = .ok (src.next.decl, 0, "::".intercalate src.next.path)
  allow : refFn st (p.allow.ref "allowed") =
    .ok (src.constraint.decl, 0, "::".intercalate src.constraint.path)
  safe : refFn st (p.safe.ref "safe") =
    .ok (src.invariant.decl, 0, "::".intercalate src.invariant.path)

theorem Methods.references (m : Methods f src) (entry : BodyStart src.layout f.ast.items id st)
    (keep : Stable st t) (refs : p.paths.Resolved t) : References p src t := by
  obtain ⟨_, _, i⟩ := m.init.source
  obtain ⟨_, _, n⟩ := m.next.source
  obtain ⟨_, _, c⟩ := m.allow.source
  obtain ⟨_, _, v⟩ := m.safe.source
  constructor
  · rw [i.path]
    exact refs.init.ref (by rw [keep.defs]; exact (m.init.installed m entry).2) _
  · rw [n.path]
    exact refs.next.ref (by rw [keep.defs]; exact (m.next.installed m entry).2) _
  · rw [c.path]
    exact refs.allow.ref (by rw [keep.defs]; exact (m.allow.installed m entry).2) _
  · rw [v.path]
    exact refs.safe.ref (by rw [keep.defs]; exact (m.safe.installed m entry).2) _

theorem Methods.behavior (m : Methods f src) (entry : BodyStart src.layout f.ast.items id st)
    (keep : Stable st t) (r : Ready p id t) (refs : p.paths.Resolved t) (effects : t.effects = []) :
    behaviorOf t = .ok (Capture.requested src) := by
  obtain ⟨_, _, init⟩ := m.init.source
  obtain ⟨_, _, next⟩ := m.next.source
  have i : settingIn p.expanded "init" = some (p.init.ref "start") := rfl
  have n : settingIn p.expanded "next" = some (p.next.ref "step") := rfl
  have a : t.resAt.get? (0,p.init.path.lo,p.init.path.hi) = some (.fn "S::start") := refs.init
  have b : t.resAt.get? (0,p.next.path.lo,p.next.path.hi) = some (.fn "S::step") := refs.next
  have ai : st.fnDefs.get? "S::start" = some (src.init.decl,0) := (m.init.installed m entry).2
  have bn : st.fnDefs.get? "S::step" = some (src.next.decl,0) := (m.next.installed m entry).2
  simp only [behaviorOf, entries_in r, Bind.bind, Except.bind, i, n, refPath, MethodSpans.ref,
    MethodSpans.name, pure, Except.pure, a, b, keep.defs, ai, bn, effects,
    Capture.requested, init.path, next.path, m.init.state]
  rfl

end Pipeline.Surface.Tr.Fragment.Positions
