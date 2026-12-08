import Composed.Lawful

/-!
# Steps with the same candidates

`Act.Equiv` (`Lawful.lean`) is equivalence of programs: the same runs and the same halting
states. Its readings, and its congruences for `bind` and `loop`, are proved there. This file
adds the two facts about atomic steps that `Finite.lean` needs: a step, or a choice, with the
same candidates in every state is an equivalent program.
-/

namespace Composed

namespace Act

namespace Equiv

variable {σ ε α : Type}

/-- Steps with the same candidates in every state. -/
theorem step {f g : σ → Dom (Out σ ε α)} (h : ∀ s o, (f s).Mem o ↔ (g s).Mem o) :
    Equiv (Act.step f) (Act.step g) :=
  ⟨fun s o => run_step.trans ((h s o).trans run_step.symm),
    fun _ => ⟨fun _ => Halts.step, fun _ => Halts.step⟩⟩

/-- Choices with the same candidates. -/
theorem pick {d d' : Dom α} (h : ∀ x, d.Mem x ↔ d'.Mem x) :
    Equiv (Act.pick d : Act σ ε α) (Act.pick d') :=
  ⟨fun _ _ => ⟨fun hr => by
        obtain ⟨x, hx, ho⟩ := run_pick.1 hr
        exact run_pick.2 ⟨x, (h x).1 hx, ho⟩,
      fun hr => by
        obtain ⟨x, hx, ho⟩ := run_pick.1 hr
        exact run_pick.2 ⟨x, (h x).2 hx, ho⟩⟩,
    fun _ => ⟨fun _ => Halts.step, fun _ => Halts.step⟩⟩

end Equiv

end Act

end Composed
