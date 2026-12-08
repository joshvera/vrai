import Composed.Act

/-!
# Programs with the same runs

`Act.Same x y`: `x` and `y` have the same outcomes (`Run`) and halt from the same states
(`Halts`). Every reading in `Act.lean` is defined from these two, so `Same` programs have
the same readings. `Same` is a congruence for `bind` and `loop`, and choices with the same
candidates are `Same`. All statements are proved.
-/

namespace Composed

namespace Act

variable {σ ε α β : Type}

/-- `x` and `y` have the same outcomes and halt from the same states. Every reading in
`Act.lean` is defined from `Run` and `Halts`, so `Same` programs have the same readings.
`Halts` does not follow from `Run`: `diverge` and an empty choice both have no outcome. -/
def Same (x y : Act σ ε α) : Prop :=
  ∀ s, (∀ o, x.Run s o ↔ y.Run s o) ∧ (x.Halts s ↔ y.Halts s)

namespace Same

theorem refl (x : Act σ ε α) : Same x x := fun _ => ⟨fun _ => Iff.rfl, Iff.rfl⟩

theorem symm {x y : Act σ ε α} (h : Same x y) : Same y x :=
  fun s => ⟨fun o => ((h s).1 o).symm, (h s).2.symm⟩

theorem trans {x y z : Act σ ε α} (h : Same x y) (h' : Same y z) : Same x z :=
  fun s => ⟨fun o => ((h s).1 o).trans ((h' s).1 o), (h s).2.trans (h' s).2⟩

section readings
variable {x y : Act σ ε α} {Q : α → σ → Prop} {E : ε → σ → Prop} {s : σ}

theorem run (h : Same x y) {o : Out σ ε α} : x.Run s o ↔ y.Run s o := (h s).1 o

theorem halts (h : Same x y) : x.Halts s ↔ y.Halts s := (h s).2

theorem diverges (h : Same x y) : x.Diverges s ↔ y.Diverges s := not_congr h.halts

theorem wlp (h : Same x y) : x.wlp Q E s ↔ y.wlp Q E s :=
  ⟨fun hw o ho => hw o (h.run.2 ho), fun hw o ho => hw o (h.run.1 ho)⟩

/-- `Same` programs have the same demonic precondition, at any divergence postcondition. -/
theorem wpD (h : Same x y) {D : Prop} : x.wpD D Q E s ↔ y.wpD D Q E s :=
  ⟨fun hw => ⟨hw.1.imp_right h.halts.1, h.wlp.1 hw.2⟩,
   fun hw => ⟨hw.1.imp_right h.halts.2, h.wlp.2 hw.2⟩⟩

theorem wp (h : Same x y) : x.wp Q E s ↔ y.wp Q E s := h.wpD

theorem wpA (h : Same x y) : x.wpA Q E s ↔ y.wpA Q E s :=
  ⟨fun ⟨o, ho, hp⟩ => ⟨o, h.run.1 ho, hp⟩, fun ⟨o, ho, hp⟩ => ⟨o, h.run.2 ho, hp⟩⟩

theorem toTransition (h : Same x y) {s' : σ} : x.toTransition s s' ↔ y.toTransition s s' :=
  ⟨fun ⟨a, ha⟩ => ⟨a, h.run.1 ha⟩, fun ⟨a, ha⟩ => ⟨a, h.run.2 ha⟩⟩

theorem errs (h : Same x y) : x.Errs s ↔ y.Errs s :=
  ⟨fun ⟨e, s', he⟩ => ⟨e, s', h.run.1 he⟩, fun ⟨e, s', he⟩ => ⟨e, s', h.run.2 he⟩⟩

end readings

/-- Steps with the same candidates in every state. -/
theorem step {f g : σ → Dom (Out σ ε α)} (h : ∀ s o, (f s).Mem o ↔ (g s).Mem o) :
    Same (Act.step f) (Act.step g) :=
  fun s => ⟨fun o => run_step.trans ((h s o).trans run_step.symm),
    ⟨fun _ => Halts.step, fun _ => Halts.step⟩⟩

/-- `Same` is a congruence for `bind`. -/
theorem bind {x y : Act σ ε α} {f g : α → Act σ ε β} (hx : Same x y)
    (hf : ∀ a, Same (f a) (g a)) : Same (Act.bind x f) (Act.bind y g) := by
  intro s
  constructor
  · intro o
    rw [run_bind, run_bind]
    constructor
    · intro h
      rcases h with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
      · exact Or.inl ⟨a, s', hx.run.1 h1, (hf a).run.1 h2⟩
      · exact Or.inr ⟨e, s', hx.run.1 h1, h2⟩
    · intro h
      rcases h with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
      · exact Or.inl ⟨a, s', hx.run.2 h1, (hf a).run.2 h2⟩
      · exact Or.inr ⟨e, s', hx.run.2 h1, h2⟩
  · rw [halts_bind, halts_bind]
    exact ⟨fun h => ⟨hx.halts.1 h.1, fun a s' hr => (hf a).halts.1 (h.2 a s' (hx.run.2 hr))⟩,
      fun h => ⟨hx.halts.2 h.1, fun a s' hr => (hf a).halts.2 (h.2 a s' (hx.run.1 hr))⟩⟩


end Same

private theorem run_loop_le_aux : ∀ {α : Type} {x : Act σ ε α} {s : σ} {o : Out σ ε α},
    x.Run s o →
    ∀ {γ : Type} (k k' : γ → Act σ ε (γ ⊕ α)),
      (∀ a s o, (k a).Run s o → (k' a).Run s o) →
      ∀ a, (x = Act.loop k a ∨ x = Act.bind (k a) (again k)) →
        (Act.bind (k' a) (again k')).Run s o := by
  intro α x s o h
  induction h with
  | step h =>
    intro γ k k' _ a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
  | @bindOk _ _ _ _ _ s' r _ hx hf ihx ihf =>
    intro γ k k' hk a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      refine Run.bindOk (hk _ _ _ hx) ?_
      cases r with
      | inl a' => exact Run.loop (ihf _ k' hk a' (Or.inl rfl))
      | inr b => exact hf
  | bindErr hx ihx =>
    intro γ k k' hk a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      exact Run.bindErr (hk _ _ _ hx)
  | loop h ih =>
    intro γ k k' hk a heq
    rcases heq with heq | heq
    · cases heq
      exact ih _ k' hk _ (Or.inr rfl)
    · cases heq

private theorem halts_loop_le_aux : ∀ {α : Type} {x : Act σ ε α} {s : σ}, x.Halts s →
    ∀ {γ : Type} (k k' : γ → Act σ ε (γ ⊕ α)),
      (∀ a s, (k a).Halts s → (k' a).Halts s) →
      (∀ a s o, (k' a).Run s o → (k a).Run s o) →
      ∀ a, (x = Act.loop k a ∨ x = Act.bind (k a) (again k)) →
        (Act.bind (k' a) (again k')).Halts s := by
  intro α x s h
  induction h with
  | step =>
    intro γ k k' _ _ a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
  | bind hx hf ihx ihf =>
    intro γ k k' hh hr a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      refine Halts.bind (hh _ _ hx) ?_
      intro r s' hr'
      cases r with
      | inl a' =>
        exact Halts.loop (ihf (Sum.inl a') s' (hr _ _ _ hr') _ k' hh hr a' (Or.inl rfl))
      | inr b => exact Halts.step
  | loop h ih =>
    intro γ k k' hh hr a heq
    rcases heq with heq | heq
    · cases heq
      exact ih _ k' hh hr _ (Or.inr rfl)
    · cases heq

namespace Same

/-- `Same` is a congruence for `loop`: loops with pointwise `Same` bodies are `Same`. -/
theorem loop {k k' : α → Act σ ε (α ⊕ β)} (hk : ∀ a, Same (k a) (k' a)) (a : α) :
    Same (Act.loop k a) (Act.loop k' a) := by
  intro s
  refine ⟨fun o => ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact Run.loop (run_loop_le_aux h k k' (fun a _ _ => (hk a).run.1) a (Or.inl rfl))
  · exact Run.loop (run_loop_le_aux h k' k (fun a _ _ => (hk a).run.2) a (Or.inl rfl))
  · exact Halts.loop (halts_loop_le_aux h k k' (fun a _ => (hk a).halts.1)
      (fun a _ _ => (hk a).run.2) a (Or.inl rfl))
  · exact Halts.loop (halts_loop_le_aux h k' k (fun a _ => (hk a).halts.2)
      (fun a _ _ => (hk a).run.1) a (Or.inl rfl))

/-- Choices with the same candidates are `Same`. -/
theorem pick {d d' : Dom α} (h : ∀ x, d.Mem x ↔ d'.Mem x) :
    Same (Act.pick d : Act σ ε α) (Act.pick d') :=
  fun _ => ⟨fun _ => ⟨fun hr => by
        obtain ⟨x, hx, ho⟩ := run_pick.1 hr
        exact run_pick.2 ⟨x, (h x).1 hx, ho⟩,
      fun hr => by
        obtain ⟨x, hx, ho⟩ := run_pick.1 hr
        exact run_pick.2 ⟨x, (h x).2 hx, ho⟩⟩,
    ⟨fun _ => Halts.step, fun _ => Halts.step⟩⟩

end Same

end Act

end Composed
