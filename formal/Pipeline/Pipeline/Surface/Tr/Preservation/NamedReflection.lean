import Pipeline.Surface.Tr.Preservation.ScalarReach

/-! # Experimental #249, reflect a named witness into a source execution

Replay stores the newest state first. Each chronological label after reset
must be the destination of a complete, admitted source step.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open TypedTLA (Val)
open Pipeline.Witness (replayNamedInvC replayNamedInvC_sound)
open ScalarDemo (admitted)

/-- A repeated label still consumes a real edge. -/
def sourceLine (src : Source) (r : Record) (label : Val) (r' : Record) : Prop :=
  admitted src (successors src r) r' ∧
    ∃ n : Int, label = .int n ∧ r' = row "n" n

variable {src : Source}

/-- The induction recovers the integer at the head. Carry an arbitrary
continuation so each newest edge can be prepended to it with Steps.step. -/
private theorem reflect_path {m : Pipeline.Model}
    (reset : m.evA (fun _ => none) m.init = ([.int 0], false))
    (agree : ∀ n, Same "n" (successors src (row "n" n)) (m.evA (targetEnv n) m.next))
    (allow : ∀ n, predicate src.layout src.constraint (row "n" n) = some true)
    {tr : List Val} (path : Pipeline.IsTraceC m tr)
    (clean : ∀ s ∈ tr.tail, (m.evA (Pipeline.Model.env s) m.next).2 = false) :
    ∃ ls n, tr.reverse = .int 0 :: ls ∧ tr.head? = some (.int n) ∧
      ∀ {more r}, Composed.Prog.Steps (sourceLine src) (row "n" n) more r →
        Composed.Prog.Steps (sourceLine src) (row "n" 0) (ls ++ more) r := by
  induction tr with
  | nil => cases path
  | cons x past ih =>
    cases past with
    | nil =>
      have init : x ∈ (m.evA (fun _ => none) m.init).1 := path.1
      rw [reset, List.mem_singleton] at init
      subst x
      exact ⟨[], 0, rfl, rfl, fun h => h⟩
    | cons y ys =>
      obtain ⟨ls, n, rev, head, extend⟩ := ih path.1 (fun s hs => clean s (.tail _ hs))
      have eq : y = .int n := Option.some.inj head
      subst y
      have ok : (m.evA (targetEnv n) m.next).2 = false := clean _ (.head _)
      have mem : x ∈ (m.evA (targetEnv n) m.next).1 := path.2.1
      obtain ⟨ns, rows, values, err⟩ := agree n
      rw [values, List.mem_map] at mem
      obtain ⟨k, inside, rfl⟩ := mem
      have edge : sourceLine src (row "n" n) (.int k) (row "n" k) :=
        ⟨⟨⟨_, by simp [expansion, err, ok, rows], List.mem_map_of_mem inside⟩, allow k⟩,
          k, rfl, rfl⟩
      refine ⟨ls ++ [.int k], k, by rw [List.reverse_cons, rev, List.cons_append], rfl, ?_⟩
      intro more r tail
      rw [List.append_assoc, List.singleton_append]
      exact extend (.step edge tail)

/-- One accepted model for all supplied witnesses. Replay determines the
index, the integer shape of every state and the entire path from reset.
The endpoint violates the selected source invariant, regardless of whether
expanding the endpoint itself would succeed. -/
theorem Trace.reflect_named {ss e ps xs} (trace : Trace ss e ps xs)
    (v : Valid (graph ss e) "demo" src) :
    ∃ t, Corresponds (graph ss e) src ps t ∧ t.invNames = ["safe"] ∧
      src.invariant.path = ["S", "safe"] ∧
      ∀ (tr : List Val) (i : Nat), replayNamedInvC t.model.M tr i = true →
        i = 0 ∧ ∃ ls r, tr.reverse = .int 0 :: ls ∧
          admitted src (initial src) (row "n" 0) ∧
          Composed.Prog.Steps (sourceLine src) (row "n" 0) ls r ∧
          predicate src.layout src.invariant r = some false := by
  obtain ⟨t, next, c, names, model⟩ := trace.replay_model v
  obtain ⟨reset, _, safe, preds⟩ := ScalarDemo.fixed (ss := ss) (e := e) v
  refine ⟨t, c, names, safe, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, agree⟩ := c
  rw [model] at agree ⊢
  intro tr i hit
  obtain ⟨clean, path, ⟨s, φ, head, inv, failed⟩, _⟩ := replayNamedInvC_sound hit
  change [Capture.safeTerm.e][i]? = some φ at inv
  cases i with
  | succ j => simp at inv
  | zero =>
    have eq : Capture.safeTerm.e = φ := Option.some.inj inv
    subst φ
    simp only [Pipeline.Witness.clean, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at clean
    obtain ⟨ls, n, rev, last, extend⟩ :=
      reflect_path rfl agree (fun n => (preds n).1) path clean.2
    obtain rfl := Option.some.inj (head.symm.trans last)
    change TypedTLA.EvalRes.ok (Val.bool (decide (n < 2))) = .ok (.bool false) at failed
    have bad : decide (n < 2) = false := by simpa using failed
    refine ⟨rfl, ls, row "n" n, rev, ?_, ?_, (preds n).2.trans (congrArg some bad)⟩
    · rw [reset]
      exact ⟨⟨_, rfl, .head _⟩, (preds 0).1⟩
    · simpa using extend (.refl _)

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
