import Pipeline.Surface.Tr.Preservation.ScalarReach

/-! # Experimental #249, reflect a named witness into a source execution

Replay stores the newest state first. Each chronological label after reset
must be the destination of a complete, admitted source step.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open TypedTLA (Val)
open ScalarDemo (admitted)

/-- A repeated label still consumes a real edge. -/
def sourceLine (src : Source) (r : Record) (label : Val) (r' : Record) : Prop :=
  admitted src (successors src r) r' ∧
    ∃ n : Int, label = .int n ∧ r' = row "n" n

variable {src : Source}

/-- The induction recovers the integer at the head. Carry an arbitrary
continuation so each newest edge can be prepended to it with Steps.step. -/
theorem sourceLine.reflect_path {m : Pipeline.Model} {start : Int}
    (reset : m.evA (fun _ => none) m.init = ([.int start], false))
    (agree : ∀ n, Same "n" (successors src (row "n" n)) (m.evA (targetEnv n) m.next))
    (allow : ∀ n, predicate src.layout src.constraint (row "n" n) = some true)
    {tr : List Val} (path : Pipeline.IsTraceC m tr)
    (clean : ∀ s ∈ tr.tail, (m.evA (Pipeline.Model.env s) m.next).2 = false) :
    ∃ ls n, tr.reverse = .int start :: ls ∧ tr.head? = some (.int n) ∧
      ∀ {more r}, Composed.Prog.Steps (sourceLine src) (row "n" n) more r →
        Composed.Prog.Steps (sourceLine src) (row "n" start) (ls ++ more) r := by
  induction tr with
  | nil => cases path
  | cons x past ih =>
    cases past with
    | nil =>
      have init : x ∈ (m.evA (fun _ => none) m.init).1 := path.1
      rw [reset, List.mem_singleton] at init
      subst x
      exact ⟨[], start, rfl, rfl, fun h => h⟩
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

/-- An admitted source execution ending in a violation of the sole invariant. -/
def NamedFailure (src : Source) (start : Int) (tr : List Val) (i : Nat) : Prop :=
  i = 0 ∧ ∃ ls r, tr.reverse = .int start :: ls ∧
    admitted src (initial src) (row "n" start) ∧
    Composed.Prog.Steps (sourceLine src) (row "n" start) ls r ∧
    predicate src.layout src.invariant r = some false

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
