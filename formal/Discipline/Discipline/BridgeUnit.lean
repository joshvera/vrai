import Composed.EffectConservative

/-!
# A workload over no state, in the world of a data state

A term of the source calculus translates to a program over the workload state `Unit`
(`Source.trans`). An action of `EModel.ofIR` (`Discipline.Bridge`) runs such a program on a data
state `ρ` that it reads first and writes last. This file is that wrapping, for any operations
`E`; nothing here mentions the IR.

* `unitLens`, `runL_unit`: a workload over no state has the same logged runs in the world of a
  data state, which it leaves.
* `wrap x g`: read the data state, run `x` on it, store `g` of what it returns.
* `runL_wrap`: the logged runs of a wrapped workload, good and failing, under any handler.
-/

namespace Discipline

open Composed
open Composed.Prog (RunL inWorld PSim HSim ESim ORel)
open Composed.Source (worldH)

/-! ## The lens from any state to no state -/

/-- Every state has the trivial part. -/
def unitLens (ρ : Type) : Lens ρ Unit where
  get _ := ()
  set s _ := s
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

section Unit

variable {E : Type → Type} {ε τ ρ : Type}

/-- A step over no state, in the world of a data state `d`, is the step in the world over no
state; `d` stays. -/
theorem run_zoom_unit {α : Type} (y : Act Unit ε α) (d : ρ) (t : τ) (O : Out (ρ × τ) ε α) :
    (Act.zoom (Lens.fst ρ τ) (Act.zoom (unitLens ρ) y)).Run (d, t) O ↔
      ∃ O₀, (Act.zoom (Lens.fst Unit τ) y).Run ((), t) O₀ ∧ O = O₀.mapState fun w => (d, w.2) := by
  constructor
  · intro h
    obtain ⟨o', ho', rfl⟩ := (Act.run_zoom _ _ _ _).1 h
    obtain ⟨o'', ho'', rfl⟩ := (Act.run_zoom _ _ _ _).1 ho'
    refine ⟨o''.mapState ((Lens.fst Unit τ).set ((), t)),
      (Act.run_zoom _ _ _ _).2 ⟨o'', ho'', rfl⟩, ?_⟩
    cases o'' <;> rfl
  · rintro ⟨O₀, h, rfl⟩
    obtain ⟨o'', ho'', rfl⟩ := (Act.run_zoom _ _ _ _).1 h
    refine (Act.run_zoom _ _ _ _).2 ⟨o''.mapState ((unitLens ρ).set d),
      (Act.run_zoom _ _ _ _).2 ⟨o'', ho'', rfl⟩, ?_⟩
    cases o'' <;> rfl

/-- An operation in the world of a data state `d` is the operation in the world over no
state. -/
theorem run_op_unit (h : Handler E τ ε) {β : Type} (c : E β) (d : ρ) (t : τ)
    (O : Out (ρ × τ) ε β) :
    (worldH ρ h β c).Run (d, t) O ↔
      ∃ O₀, (worldH Unit h β c).Run ((), t) O₀ ∧ O = O₀.mapState fun w => (d, w.2) := by
  constructor
  · intro hr
    obtain ⟨o, ho, rfl⟩ := (Act.run_zoom _ _ _ _).1 hr
    refine ⟨o.mapState ((Lens.snd Unit τ).set ((), t)), (Act.run_zoom _ _ _ _).2 ⟨o, ho, rfl⟩, ?_⟩
    cases o <;> rfl
  · rintro ⟨O₀, hr, rfl⟩
    obtain ⟨o, ho, rfl⟩ := (Act.run_zoom _ _ _ _).1 hr
    refine (Act.run_zoom _ _ _ _).2 ⟨o, ho, ?_⟩
    cases o <;> rfl

/-- The world over the data state `d` and the world over no state, with one handle. -/
def AtD (d : ρ) (w : ρ × τ) (u : Unit × τ) : Prop := w = (d, u.2)

theorem orel_atD {α : Type} {d : ρ} {O : Out (ρ × τ) ε α} {O₀ : Out (Unit × τ) ε α}
    (h : O = O₀.mapState fun w => (d, w.2)) : ORel (AtD d) O O₀ ∧ ORel (fun u w => AtD d w u) O₀ O := by
  subst h
  cases O₀ <;> exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem eq_of_orel_atD {α : Type} {d : ρ} {O : Out (ρ × τ) ε α} {O₀ : Out (Unit × τ) ε α}
    (h : ORel (AtD d) O O₀) : O = O₀.mapState fun w => (d, w.2) := by
  obtain ⟨he, hs⟩ := h
  cases O <;> cases O₀ <;> cases he <;> cases (show _ = _ from hs) <;> rfl

theorem eq_of_orel_atD' {α : Type} {d : ρ} {O : Out (ρ × τ) ε α} {O₀ : Out (Unit × τ) ε α}
    (h : ORel (fun u w => AtD d w u) O₀ O) : O = O₀.mapState fun w => (d, w.2) :=
  eq_of_orel_atD ⟨h.1.symm, h.2⟩

/-- A workload over no state, lifted to a data state, simulates itself both ways. -/
theorem psim_unit (d : ρ) : ∀ {α : Type} (x : Prog E Unit ε α),
    PSim (AtD (τ := τ) d) (inWorld τ (Prog.lift (unitLens ρ) x)) (inWorld τ x) ∧
      PSim (fun u w => AtD (τ := τ) d w u) (inWorld τ x) (inWorld τ (Prog.lift (unitLens ρ) x))
  | _, .act y => by
    refine ⟨.act fun w u O hR ho => ?_, .act fun u w O₀ hR ho => ?_⟩
    · obtain ⟨⟨⟩, t⟩ := u
      cases (show w = (d, t) from hR)
      obtain ⟨O₀, h₀, he⟩ := (run_zoom_unit y d t O).1 ho
      exact ⟨O₀, h₀, (orel_atD he).1⟩
    · obtain ⟨⟨⟩, t⟩ := u
      cases (show w = (d, t) from hR)
      exact ⟨_, (run_zoom_unit y d t _).2 ⟨O₀, ho, rfl⟩, (orel_atD rfl).2⟩
  | _, .op c => ⟨.op c, .op c⟩
  | _, .bind x f => ⟨.bind (psim_unit d x).1 fun a => (psim_unit d (f a)).1,
      .bind (psim_unit d x).2 fun a => (psim_unit d (f a)).2⟩
  | _, .loop k a => ⟨.loop (fun a => (psim_unit d (k a)).1) a,
      .loop (fun a => (psim_unit d (k a)).2) a⟩

/-- **A workload over no state runs the same in the world of a data state**: same log, same
outcome, the data state untouched. -/
theorem runL_unit (h : Handler E τ ε) {α : Type} (x : Prog E Unit ε α) (d : ρ) (t : τ)
    (tr : List (Event E)) (O : Out (ρ × τ) ε α) :
    RunL (worldH ρ h) (inWorld τ (Prog.lift (unitLens ρ) x)) (d, t) tr O ↔
      ∃ O₀, RunL (worldH Unit h) (inWorld τ x) ((), t) tr O₀ ∧
        O = O₀.mapState fun w => (d, w.2) := by
  constructor
  · intro hr
    have hh : HSim (AtD d) (worldH ρ h) (worldH Unit h) := by
      rintro β c w ⟨⟨⟩, t₀⟩ b w' hR ho
      cases (show w = (d, t₀) from hR)
      obtain ⟨O₀, h₀, he⟩ := (run_op_unit h c d t₀ _).1 ho
      cases O₀ with
      | err _ _ => cases he
      | ok b' u' => cases he; exact ⟨u', h₀, rfl⟩
    have hE : ESim (AtD d) (worldH ρ h) (worldH Unit h) := by
      rintro β c w ⟨⟨⟩, t₀⟩ e w' hR ho
      cases (show w = (d, t₀) from hR)
      obtain ⟨O₀, h₀, he⟩ := (run_op_unit h c d t₀ _).1 ho
      cases O₀ with
      | ok _ _ => cases he
      | err e' u' => cases he; exact ⟨u', h₀, rfl⟩
    obtain ⟨O₀, h₀, hrel⟩ := Prog.runL_sim_all hh hE hr _ ((), t) (psim_unit d x).1 rfl
    exact ⟨O₀, h₀, eq_of_orel_atD hrel⟩
  · rintro ⟨O₀, hr, rfl⟩
    have hh : HSim (fun u w => AtD d w u) (worldH Unit h) (worldH ρ h) := by
      rintro β c ⟨⟨⟩, t₀⟩ w b u' hR ho
      cases (show w = (d, t₀) from hR)
      exact ⟨_, (run_op_unit h c d t₀ _).2 ⟨_, ho, rfl⟩, rfl⟩
    have hE : ESim (fun u w => AtD d w u) (worldH Unit h) (worldH ρ h) := by
      rintro β c ⟨⟨⟩, t₀⟩ w e u' hR ho
      cases (show w = (d, t₀) from hR)
      exact ⟨_, (run_op_unit h c d t₀ _).2 ⟨_, ho, rfl⟩, rfl⟩
    obtain ⟨O, hO, hrel⟩ := Prog.runL_sim_all hh hE hr _ (d, t) (psim_unit d x).2 rfl
    rw [← eq_of_orel_atD' hrel]
    exact hO

/-- Read the data state, run a workload over no state on it, store what it returns. -/
def wrap (x : ρ → Prog E Unit ε ρ) (g : ρ → ρ) : Prog E ρ ε Unit :=
  .bind (.act Act.get) fun d =>
  .bind (Prog.lift (unitLens ρ) (x d)) fun d' => .act (Act.set (g d'))

/-- **The runs of a wrapped workload**: a good run stores the returned datum; a failing run
leaves the data state. -/
theorem runL_wrap (h : Handler E τ ε) (x : ρ → Prog E Unit ε ρ) (g : ρ → ρ) (d : ρ) (t : τ)
    (tr : List (Event E)) (O : Out (ρ × τ) ε Unit) :
    RunL (worldH ρ h) (inWorld τ (wrap x g)) (d, t) tr O ↔
      (∃ d' t', RunL (worldH Unit h) (inWorld τ (x d)) ((), t) tr (.ok d' ((), t')) ∧
        O = .ok () (g d', t')) ∨
      (∃ e t', RunL (worldH Unit h) (inWorld τ (x d)) ((), t) tr (.err e ((), t')) ∧
        O = .err e (d, t')) := by
  constructor
  · intro hr
    have hr' : RunL (worldH ρ h) (.bind (.act (Act.zoom (Lens.fst ρ τ) Act.get)) fun d₀ =>
        .bind (inWorld τ (Prog.lift (unitLens ρ) (x d₀))) fun d' =>
          .act (Act.zoom (Lens.fst ρ τ) (Act.set (g d')))) (d, t) tr O := hr
    rcases Prog.runL_bind_iff.1 hr' with ⟨d₀, w₀, tr₁, tr₂, h₁, h₂, rfl⟩ | ⟨e, w₀, h₁, rfl⟩
    · obtain ⟨rfl, o, ho, hO⟩ := Source.runL_wact_inv h₁
      rw [Act.run_get] at ho
      subst ho
      cases hO
      rcases Prog.runL_bind_iff.1 h₂ with ⟨d', w₁, tr₃, tr₄, h₃, h₄, rfl⟩ | ⟨e, w₁, h₃, rfl⟩
      · obtain ⟨O₀, hO₀, hE⟩ := (runL_unit h (x d) d t tr₃ _).1 h₃
        cases O₀ with
        | err _ _ => cases hE
        | ok a u =>
          obtain ⟨⟨⟩, t'⟩ := u
          cases hE
          obtain ⟨rfl, o, ho, rfl⟩ := Source.runL_wact_inv h₄
          rw [Act.run_set] at ho
          subst ho
          refine Or.inl ⟨d', t', ?_, rfl⟩
          simpa using hO₀
      · obtain ⟨O₀, hO₀, hE⟩ := (runL_unit h (x d) d t _ _).1 h₃
        cases O₀ with
        | ok _ _ => cases hE
        | err e' u =>
          obtain ⟨⟨⟩, t'⟩ := u
          cases hE
          exact Or.inr ⟨e, t', by simpa using hO₀, rfl⟩
    · obtain ⟨-, o, ho, hO⟩ := Source.runL_wact_inv h₁
      rw [Act.run_get] at ho
      subst ho
      cases hO
  · rintro (⟨d', t', hr, rfl⟩ | ⟨e, t', hr, rfl⟩)
    · have h₁ := Source.runL_wact (hd := h) (t := t) (Act.run_get.2 rfl : (Act.get : Act ρ ε ρ).Run d _)
      have h₃ := (runL_unit h (x d) d t tr _).2 ⟨_, hr, rfl⟩
      have h₄ := Source.runL_wact (hd := h) (t := t')
        (Act.run_set.2 rfl : (Act.set (g d') : Act ρ ε Unit).Run d _)
      have := RunL.bindOk (f := fun d₀ => Prog.bind (inWorld τ (Prog.lift (unitLens ρ) (x d₀)))
        fun d' => .act (Act.zoom (Lens.fst ρ τ) (Act.set (g d')))) h₁ (RunL.bindOk h₃ h₄)
      simp only [List.nil_append, List.append_nil] at this
      exact this
    · have h₁ := Source.runL_wact (hd := h) (t := t) (Act.run_get.2 rfl : (Act.get : Act ρ ε ρ).Run d _)
      have h₃ := (runL_unit h (x d) d t tr _).2 ⟨_, hr, rfl⟩
      have := RunL.bindOk (f := fun d₀ => Prog.bind (inWorld τ (Prog.lift (unitLens ρ) (x d₀)))
        fun d' => .act (Act.zoom (Lens.fst ρ τ) (Act.set (g d')))) h₁
        (RunL.bindErr (f := fun d' => .act (Act.zoom (Lens.fst ρ τ) (Act.set (g d')))) h₃)
      simp only [List.nil_append] at this
      exact this

end Unit

end Discipline
