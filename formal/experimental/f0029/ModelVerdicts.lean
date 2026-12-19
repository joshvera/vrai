import ModelMeaning
import Pipeline.Replay

namespace F0029.Machine
open TypedTLA Pipeline

namespace Checked
variable {g : Surface.Graph} {name : String} (c : Checked g name)

theorem verified (ok : verifyK c.model fuel = true) :
    Safe c.model ∧ c.source.safe :=
  ⟨verifyK_sound ok, c.safe_iff.mp (verifyK_sound ok)⟩

theorem trace_iff (tr : List Val) : IsTrace c.model tr ↔ c.source.trace tr := by
  induction tr using IsTrace.induct <;>
    simp_all only [IsTrace, Source.trace, c.starts, c.follows]

theorem reachable (v : Val) :
    Reachable c.model.Init c.model.Next v ↔ Reachable c.source.starts c.source.follows v := by
  rw [c.starts, c.follows]

/-- For models where a single execution visits all states, verify both
directions. The full state search alone gives only the upper bound. -/
theorem exact_reach {tr : List Val} (ok : verifyK c.model fuel = true)
    (path : isTraceB c.model tr = true)
    (cover : (SearchK.search c.model fuel).all (fun v => decide (v ∈ tr)) = true) (v : Val) :
    Reachable c.source.starts c.source.follows v ↔ v ∈ tr := by
  rw [← c.reachable]
  exact ⟨fun h => of_decide_eq_true
    (Tree.all_sound cover v (checkTree_reach (M := c.model) (t := SearchK.search c.model fuel) ok v h)),
    isTrace_reachable (isTraceB_sound path) v⟩

/-- Stricter than replay alone. No action or predicate faults anywhere
on the trace and every predicate is true at every earlier state. -/
def clean (tr : List Val) : Bool :=
  (c.model.assumes.all (fun e => isTrue (c.model.ev (fun _ => none) e)) &&
    !(c.model.evA (fun _ => none) c.model.init).2) &&
  tr.all (fun v => !(c.model.evA (Model.env v) c.model.next).2 &&
    c.model.invs.all (fun e => match c.model.ev (Model.env v) e with
      | .ok (.bool _) => true
      | _ => false)) &&
  tr.tail.all (fun v => c.model.invs.all (fun e => isTrue (c.model.ev (Model.env v) e)))

structure Clean (tr : List Val) : Prop where
  assumptions : ∀ r ∈ c.source.assumptions, r = .ok (.bool true)
  initial : c.source.initial.2 = false
  steps : ∀ v ∈ tr, (c.source.successors v).2 = false
  boolean : ∀ v ∈ tr, ∀ r ∈ c.source.observations v, ∃ b, r = .ok (.bool b)
  earlier : ∀ v ∈ tr.tail, ∀ r ∈ c.source.observations v, r = .ok (.bool true)

theorem clean_sound (h : c.clean tr = true) : c.Clean tr := by
  simp only [clean, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, isTrue_iff,
    c.initial, c.successors] at h
  have ha : ∀ r ∈ c.source.assumptions, r = .ok (.bool true) := by
    simpa [← c.assumptions] using h.1.1.1
  refine ⟨ha,h.1.1.2, fun v mem => (h.1.2 v mem).1, ?_, fun v mem => (c.holds v).mp (h.2 v mem)⟩
  intro v mem r hr
  rw [← c.observations v] at hr
  obtain ⟨φ,hφ,rfl⟩ := List.mem_map.mp hr
  have ok := (h.1.2 v mem).2 φ hφ
  split at ok
  · rename_i b he; exact ⟨b,he⟩
  · contradiction

/-- Names a raw occurrence, its resolved body, and the same false result
in the source and core, in addition to refuting both safety claims. -/
structure Violation (tr : List Val) (i : Nat) : Prop where
  replay : replayInv c.model tr (c.source.index i) = true
  coreTrace : IsTrace c.model tr
  sourceTrace : c.source.trace tr
  reached : ∀ v ∈ tr, Reachable c.source.starts c.source.follows v
  clean : c.Clean tr
  failed : ∃ v r e φ, tr.head? = some v ∧ c.source.frame.header.invs[i]? = some r ∧
    c.source.plan.lookup r = some e ∧ c.source.invs[i]? = some e ∧
    c.model.invs[c.source.index i]? = some φ ∧ c.model.ev (Model.env v) φ = .ok (.bool false) ∧
    e.eval c.source.size (Source.bind v) = .ok (.bool false)
  unsafeCore : ¬ Safe c.model
  unsafeSource : ¬ c.source.safe

theorem violation (h : replayInv c.model tr (c.source.index i) = true) (clean : c.clean tr = true) :
    c.Violation tr i := by
  obtain ⟨path,v,φ,head,atIndex,bad⟩ := replay_violation h
  have unsafeCore : ¬ Safe c.model := replay_refutes (tr := tr) (.inl ⟨c.source.index i,h⟩)
  refine ⟨h,path,(c.trace_iff tr).mp path,fun w mem =>
    (c.reachable w).mp (isTrace_reachable path w mem),c.clean_sound clean,?_,
    unsafeCore,fun ok => unsafeCore (c.safe_iff.mpr ok)⟩
  have eq := (c.request i v).2
  rw [atIndex,Option.map_some,bad] at eq
  obtain ⟨e,bind,fail⟩ := Option.map_eq_some_iff.mp eq.symm
  obtain ⟨r,ref,decl⟩ := Option.bind_eq_some_iff.mp bind
  exact ⟨v,r,e,φ,head,ref,decl,(Program.position c.source.origins i).1.trans bind,atIndex,bad,fail⟩

end Checked
end F0029.Machine
