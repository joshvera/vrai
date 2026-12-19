import ModelVerdicts

namespace F0029.Certificate
open TypedTLA Pipeline

/-- Close a branch only at an already checked self-loop or a permitted
terminal state. Otherwise visit every successor. Out of fuel is false. -/
def covers (m : Model) : Nat → Val → Bool
  | 0, _ => false
  | d+1, v =>
    let r := m.evA (Model.env v) m.next
    !r.2 && (!m.deadlock || !r.1.isEmpty) &&
      m.invs.all (fun e => isTrue (m.ev (Model.env v) e)) &&
      r.1.all (fun w => decide (v = w) || covers m d w)

def Covered (m : Model) (v : Val) := ∃ d, covers m d v = true

theorem closed {m : Model} {v : Val} (h : Covered m v) :
    m.Local v ∧ ∀ w, m.Next v w → Covered m w := by
  obtain ⟨d,h⟩ := h
  cases d with
  | zero => contradiction
  | succ d =>
    have self : Covered m v := ⟨d+1,h⟩
    simp only [covers,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,isTrue_iff,
      Bool.or_eq_true,List.isEmpty_eq_false_iff,decide_eq_true_eq] at h
    obtain ⟨⟨⟨ok,progress⟩,invs⟩,steps⟩ := h
    refine ⟨⟨ok,invs,fun hd => ?_⟩,fun w hw => ?_⟩
    · simpa [hd] using progress
    · rcases steps w hw with eq | tail
      · exact eq ▸ self
      · exact ⟨d,tail⟩

theorem paths_sound {m : Model} (setup : m.Global)
    (starts : ∀ v, m.Init v → Covered m v) : Safe m := by
  refine ⟨setup,fun v h => (closed ?_).1⟩
  induction h with
  | init hv => exact starts _ hv
  | step _ step ih =>
    rcases step with edge | rfl
    · exact (closed ih).2 _ edge
    · exact ih

theorem certifyPaths {m : Model} {vs : List Val} {depth : Nat}
    (assumes : m.assumes.all (fun e => isTrue (m.ev (fun _ => none) e)) = true)
    (init : m.evA (fun _ => none) m.init = (vs,false)) (nonempty : vs ≠ [])
    (checked : vs.all (covers m depth) = true) : Safe m := by
  rw [List.all_eq_true] at checked
  simp only [List.all_eq_true,isTrue_iff] at assumes
  apply paths_sound
  · refine ⟨assumes,by rw [init],?_⟩
    unfold Model.Init
    rw [init]
    exact List.exists_mem_of_ne_nil vs nonempty
  · intro v hv
    rw [Model.Init,init] at hv
    exact ⟨depth,checked _ hv⟩

theorem headPath {p : Val → Bool} {v : Val} {vs : List Val}
    (a : p v = true) (b : vs.all p = true) : (v :: vs).all p = true := by
  rw [List.all_cons,a,b,Bool.and_self]

#print axioms closed
#print axioms paths_sound
#print axioms certifyPaths
end F0029.Certificate
