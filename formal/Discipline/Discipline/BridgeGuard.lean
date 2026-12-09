import Discipline.Bridge

/-!
# Guards: a model restricted to the steps a predicate keeps

Spock bounds a search with state and step constraints (`SpockIR.Constraint`): a step the
constraints exclude is not in the model. The bridge states the IR side and the model with
effects relative to a guard, so that the unconstrained statements are the case of the guard
that keeps everything.

* `Guard`: a Boolean predicate of initial states and one of steps, over IR states.
  `Guard.top` keeps everything.
* `Act.guard g a`: the action `a` with its good runs restricted to the steps `g` keeps. Its
  failing runs are those of `a`.
* `Spec.guard M i g`: `M` with its initial states restricted to `i` and every action guarded by
  `g`. `Spec.guard_next`, `Spec.guard_errFree`; `Spec.guard_trivial`: guards that always hold
  leave the behaviours as they are.

The guard of a bound model is applied to the bound action, in the world, and not inside the
workload's program: a constraint reads the whole IR state, carrier included, and a workload
reads the carrier only through operations.
-/

namespace Discipline

open SpockIR

/-- A restriction of an IR model: the initial states and the steps it keeps. -/
structure Guard where
  init : Val → Bool
  step : Val → Val → Bool

/-- The guard that keeps every state and step. -/
def Guard.top : Guard := ⟨fun _ => true, fun _ _ => true⟩

end Discipline

namespace Composed

variable {σ ε : Type}

/-- **An action guarded by `g`**: the good runs of `a` whose step `g` keeps, and every failing
run of `a`. Where `g` excludes every successor the action is disabled. -/
def Act.guard (g : σ → σ → Prop) (a : Act σ ε Unit) : Act σ ε Unit :=
  .step fun w => .pred fun o => a.Run w o ∧ ∀ w', o = .ok () w' → g w w'

theorem Act.guard_toTransition {g : σ → σ → Prop} {a : Act σ ε Unit} {w w' : σ} :
    (a.guard g).toTransition w w' ↔ a.toTransition w w' ∧ g w w' := by
  simp only [Act.toTransition, Act.guard, Act.run_step, Dom.mem_pred]
  constructor
  · rintro ⟨u, hr, hg⟩; exact ⟨⟨u, hr⟩, hg w' rfl⟩
  · rintro ⟨⟨⟨⟩, hr⟩, hg⟩; exact ⟨(), hr, fun _ h => by cases h; exact hg⟩

theorem Act.guard_errs {g : σ → σ → Prop} {a : Act σ ε Unit} {w : σ} :
    (a.guard g).Errs w ↔ a.Errs w := by
  simp only [Act.Errs, Act.guard, Act.run_step, Dom.mem_pred]
  constructor
  · rintro ⟨e, w', hr, -⟩; exact ⟨e, w', hr⟩
  · rintro ⟨e, w', hr⟩; exact ⟨e, w', hr, fun _ h => by cases h⟩

/-- **A spec restricted by guards**: initial states in `i`, steps `g` keeps. -/
def Spec.guard (M : Spec σ ε) (i : σ → Prop) (g : σ → σ → Prop) : Spec σ ε where
  init w := M.init w ∧ i w
  actions := M.actions.map (Act.guard g)

theorem Spec.guard_next (M : Spec σ ε) (i : σ → Prop) (g : σ → σ → Prop) (w w' : σ) :
    (M.guard i g).next w w' ↔ M.next w w' ∧ g w w' := by
  simp only [Spec.next, Spec.guard, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, ht⟩
    exact ⟨⟨a, ha, (Act.guard_toTransition.1 ht).1⟩, (Act.guard_toTransition.1 ht).2⟩
  · rintro ⟨⟨a, ha, ht⟩, hg⟩
    exact ⟨_, ⟨a, ha, rfl⟩, Act.guard_toTransition.2 ⟨ht, hg⟩⟩

theorem Spec.guard_errFree (M : Spec σ ε) (i : σ → Prop) (g : σ → σ → Prop) (w : σ) :
    (M.guard i g).ErrFree w ↔ M.ErrFree w := by
  simp only [Spec.ErrFree, Spec.guard, List.mem_map]
  constructor
  · intro h a ha he; exact h _ ⟨a, ha, rfl⟩ (Act.guard_errs.2 he)
  · rintro h _ ⟨a, ha, rfl⟩ he; exact h a ha (Act.guard_errs.1 he)

/-- Guards that always hold change no behaviour. -/
theorem Spec.guard_trivial (M : Spec σ ε) {i : σ → Prop} {g : σ → σ → Prop} (hi : ∀ w, i w)
    (hg : ∀ w w', g w w') (b : TypedTLA.Behavior σ) :
    (M.guard i g).IsBehavior b ↔ M.IsBehavior b := by
  simp only [Spec.IsBehavior, TypedTLA.NextOrStutter, Spec.guard_next, hg, and_true]
  exact and_congr ⟨fun h => h.1, fun h => ⟨h, hi _⟩⟩ Iff.rfl

end Composed
