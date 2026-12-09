import Discipline.Instance
import Composed.EffectConservative

/-!
# An IR model as a model with effects

The effects theorems of `formal/Composed` are about an `EModel`: a workload over its own state
`ρ` whose actions are programs `Prog E ρ ε Unit`, bound to a handler over `τ` in the world
`ρ × τ`. A Spock model reaches Lean as IR (`SpockIR.Program`), where the handler is already
lowered: its state is a field of the state struct (the carrier, `L.cf`) and an operation is a
`bind` of the handler's action. This file builds the `EModel` of an IR model and says how a
run of one of its actions relates to a run of a translated term; `Discipline.BridgeStep`
relates that to the IR action's denotation (`SpockIR.actionProg`, the `stepD` image).

* `EModel.ofIR L c fuel labels`: the workload state is the IR state with the placeholder `P` in
  the carrier field; the handler's state is the carrier. A label is an action of the state and
  its arguments after `self` (`Label`). The action `irAct` reads the data state, runs the term
  that `Discipline.translate` gives for the IR action (`Source.trans`, lifted from the term's
  `Unit` state), and stores the datum it returns. A label that the discipline check refuses
  (`labelB`) has no run at all, so every statement here holds of every label.
* `split`, `join`: an IR state as a world and back (`join_split`).
* `runL_irAct_ok`, `runL_irAct_err`: under any handler, the logged runs of an action in the
  world are the logged runs of its term over no workload state.
* `step_seval`: under any handler `h₁` (the model's or a driver's), a step of the bound model is
  a good source run (`Source.SEval`) of the term. This is `EModel.ofSource_step` for a model
  that comes from IR.

Nothing here assumes that the term means the IR action: that is `Discipline.faithful`, used in
`Discipline.BridgeStep`.
-/

namespace Discipline

open SpockIR
open Composed
open Composed.Prog (RunL inWorld PSim HSim ESim ORel ActSim)
open Composed.Source (SEval trans worldH initEnv)

/-! ## A state as a world -/

/-- A label of an IR model: an action of the state and its arguments after `self`. -/
abbrev Label := ActionId × List Val

/-- An initial state: a good run of the IR's `init`. -/
def IRInit (c : Ctx) (fuel : Nat) (s : Val) : Prop :=
  (actionProg c fuel c.prog.model.init []).Run default (.ok () s)

/-- A step of the IR action `l` from `s`: a good run of its denotation. -/
def IRStep (c : Ctx) (fuel : Nat) (l : Label) (s s' : Val) : Prop :=
  (actionProg c fuel l.1 (s :: l.2)).Run default (.ok () s')

/-- The IR action `l` has a failing run from `s`. -/
def IRErrs (c : Ctx) (fuel : Nat) (l : Label) (s : Val) : Prop :=
  ∃ e s', (actionProg c fuel l.1 (s :: l.2)).Run default (.err e s')

/-- An IR state as a world: the state with the placeholder in the carrier field, and the
carrier. -/
def split (cf : Nat) (s : Val) : Val × Val := (plug cf s P, (carrier cf s).getD P)

/-- A world as an IR state: the handle put back into the carrier field. -/
def join (cf : Nat) (w : Val × Val) : Val := plug cf w.1 w.2

theorem plug_plug (cf : Nat) (d x y : Val) : plug cf (plug cf d x) y = plug cf d y := by
  cases d <;> simp [plug, List.set_set]

/-- Putting a state's own carrier back changes nothing. -/
theorem plug_carrier {cf : Nat} {s t : Val} (h : carrier cf s = some t) : plug cf s t = s := by
  obtain ⟨T, fs, rfl, -, hset⟩ := carrier_struct h
  simp [plug, hset]

theorem join_split {cf : Nat} {s t : Val} (h : carrier cf s = some t) :
    join cf (split cf s) = s := by
  simp only [join, split, h, Option.getD_some, plug_plug]
  exact plug_carrier h

theorem split_fst {cf : Nat} {s t : Val} (h : carrier cf s = some t) :
    split cf s = (plug cf s P, t) := by
  simp [split, h]

/-- The world of the successor a good outcome stands for. -/
theorem good_split {L : Layout} {o : Out Unit Err (Val × Val)} {s' : Val} (h : Good L o s') :
    ∃ d t', o = .ok (d, t') () ∧ s' = plug L.cf d t' ∧ carrier L.cf s' = some t' ∧
      split L.cf s' = (plug L.cf d P, t') := by
  obtain ⟨T, fs, t', rfl, hlt, rfl⟩ := h
  have hc : carrier L.cf (.struct T (fs.set L.cf t')) = some t' := by simp [carrier, hlt]
  exact ⟨_, _, rfl, rfl, hc, by rw [split_fst hc]; simp [plug, List.set_set]⟩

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

/-! ## The model -/

/-- The check of one label: the action translates, it is not `init`, the checker accepts its
term, and the label gives the action its number of arguments. -/
def labelB (L : Layout) (l : Label) : Bool :=
  match translate L l.1 with
  | .ok t => !t.init && disciplineB [t.fr] t.ℓ t.term && wellCalledB L.prog l.1 (l.2.length + 1)
  | .error _ => false

/-- The term of a label, where it translates. -/
def termOf (L : Layout) (K : Den) (l : Label) (d : Val) : Prog OpE Unit Err Val :=
  match translate L l.1 with
  | .ok t => trans (t.term.toTm K) fun _ => frame0 L l.1 d l.2
  | .error _ => .act (Act.pick (.list []))

/-- **The action of a label**: read the data state, run the term the translator gives for the
IR action on the frame of that state and the label's arguments, and store the datum the term
returns, the placeholder in its carrier field. A label the check refuses has no run. -/
def irAct (L : Layout) (K : Den) (l : Label) : Prog OpE Val Err Unit :=
  if labelB L l then wrap (termOf L K l) fun d' => plug L.cf d' P
  else .act (Act.pick (.list []))

/-- **The model with effects of an IR model.** Its initial data states are those of the IR's
initial states; its actions are the terms of the labels. -/
def EModel.ofIR (L : Layout) (c : Ctx) (fuel : Nat) (labels : List Label) :
    EModel OpE Val Err Label where
  init d := ∃ s, IRInit c fuel s ∧ d = plug L.cf s P
  labels := labels
  acts := irAct L (L.den c fuel)

/-- What the check of a label gives. -/
theorem labelB_spec {L : Layout} {l : Label} (h : labelB L l = true) :
    ∃ t, translate L l.1 = .ok t ∧ t.init = false ∧ disciplineB [t.fr] t.ℓ t.term = true ∧
      WellCalled L.prog l.1 (l.2.length + 1) ∧ t.ℓ ∉ [t.fr] := by
  unfold labelB at h
  cases ht : translate L l.1 with
  | error e => rw [ht] at h; cases h
  | ok t =>
    rw [ht] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨_, _, hfr, hl, _, _⟩ := translate_spec ht h.1.1
    exact ⟨t, rfl, h.1.1, h.1.2, wellCalled_of_check h.2, by rw [hfr, hl]; decide⟩

variable {L : Layout} {K : Den} {τ : Type}

/-- A refused label has no run. -/
theorem runL_refused {h : Handler OpE τ Err} {l : Label} (hl : labelB L l = false) {w : Val × τ}
    {tr : List (Event OpE)} {O : Out (Val × τ) Err Unit} :
    ¬ RunL (worldH Val h) (inWorld τ (irAct L K l)) w tr O := by
  intro hr
  simp only [irAct, hl, Bool.false_eq_true, ↓reduceIte] at hr
  obtain ⟨-, hx⟩ := Prog.runL_act_iff.1 hr
  obtain ⟨o, ho, -⟩ := (Act.run_zoom _ _ _ _).1 hx
  simp [Act.run_pick, Dom.Mem] at ho

/-- **A good run of an action in the world** is a good run of its term over no workload state,
with the same log, and the datum it returns stored. Any handler. -/
theorem runL_irAct_ok {h : Handler OpE τ Err} {l : Label} {d : Val} {t₁ : τ}
    {tr : List (Event OpE)} {w' : Val × τ} :
    RunL (worldH Val h) (inWorld τ (irAct L K l)) (d, t₁) tr (.ok () w') ↔
      ∃ t, translate L l.1 = .ok t ∧ labelB L l = true ∧ ∃ d' t',
        RunL (worldH Unit h) (inWorld τ (trans (t.term.toTm K) fun _ => frame0 L l.1 d l.2))
          ((), t₁) tr (.ok d' ((), t')) ∧ w' = (plug L.cf d' P, t') := by
  cases hl : labelB L l with
  | false => exact ⟨fun hr => (runL_refused hl hr).elim, fun ⟨_, _, h, _⟩ => by cases h⟩
  | true =>
    obtain ⟨t, ht, -⟩ := labelB_spec hl
    have hterm : termOf L K l d = trans (t.term.toTm K) fun _ => frame0 L l.1 d l.2 := by
      simp [termOf, ht]
    have hact : irAct L K l = wrap (termOf L K l) fun d' => plug L.cf d' P := by
      simp [irAct, hl]
    rw [hact, runL_wrap, hterm]
    constructor
    · rintro (⟨d', t', hr, he⟩ | ⟨e, t', -, he⟩)
      · cases he; exact ⟨t, ht, rfl, d', t', hr, rfl⟩
      · cases he
    · rintro ⟨t₂, ht₂, -, d', t', hr, rfl⟩
      cases ht.symm.trans ht₂
      exact Or.inl ⟨d', t', hr, rfl⟩

/-- **A failing run of an action in the world** is a failing run of its term; the data state is
as it was. -/
theorem runL_irAct_err {h : Handler OpE τ Err} {l : Label} {d : Val} {t₁ : τ}
    {tr : List (Event OpE)} {e : Err} {w' : Val × τ} :
    RunL (worldH Val h) (inWorld τ (irAct L K l)) (d, t₁) tr (.err e w') ↔
      ∃ t, translate L l.1 = .ok t ∧ labelB L l = true ∧ ∃ t',
        RunL (worldH Unit h) (inWorld τ (trans (t.term.toTm K) fun _ => frame0 L l.1 d l.2))
          ((), t₁) tr (.err e ((), t')) ∧ w' = (d, t') := by
  cases hl : labelB L l with
  | false => exact ⟨fun hr => (runL_refused hl hr).elim, fun ⟨_, _, h, _⟩ => by cases h⟩
  | true =>
    obtain ⟨t, ht, -⟩ := labelB_spec hl
    have hterm : termOf L K l d = trans (t.term.toTm K) fun _ => frame0 L l.1 d l.2 := by
      simp [termOf, ht]
    have hact : irAct L K l = wrap (termOf L K l) fun d' => plug L.cf d' P := by
      simp [irAct, hl]
    rw [hact, runL_wrap, hterm]
    constructor
    · rintro (⟨d', t', -, he⟩ | ⟨e', t', hr, he⟩)
      · cases he
      · cases he; exact ⟨t, ht, rfl, t', hr, rfl⟩
    · rintro ⟨t₂, ht₂, -, t', hr, rfl⟩
      cases ht.symm.trans ht₂
      exact Or.inr ⟨e, t', hr, rfl⟩

/-- **A bound step is a good source run**, under any handler `h₁`: the model's, or a driver's
over its own state. From the data state `d` and the handle `t₁`, the bound action `l` steps to
`w'` iff its term has a source run from the frame of `d` that returns a datum `d'` and a handle
`t'` with `w' = (d' with the placeholder, t')`. No `Prog.handle` on the right. -/
theorem step_seval {c : Ctx} {fuel : Nat} {labels : List Label} (h₁ : Handler OpE τ Err)
    (ob : τ → Val) (l : Label) (d : Val) (t₁ : τ) (w' : Val × τ) :
    (EModel.ofIR L c fuel labels).step h₁ l (d, t₁) w' ↔
      ∃ t, translate L l.1 = .ok t ∧ labelB L l = true ∧ ∃ tr d' t',
        SEval h₁ ob (t.term.toTm (L.den c fuel)) (env0 t (frame0 L l.1 d l.2) t₁) () tr
          (.ok (d', t') ()) ∧ w' = (plug L.cf d' P, t') := by
  simp only [EModel.step, EModel.bound, Prog.toTransition_handle, EModel.ofIR]
  constructor
  · rintro ⟨⟨⟩, tr, hr⟩
    obtain ⟨t, ht, hl, d', t', hr', rfl⟩ := runL_irAct_ok.1 hr
    obtain ⟨_, _, hi, hok, -, hnot⟩ := labelB_spec hl
    rename_i t₂ ht₂
    cases ht₂.symm.trans ht
    exact ⟨t, ht, hl, tr, d', t', (Source.adequacy_ok ob (disciplineB_sound _ hok).1
      (Source.rel_initEnv _ t₁ hnot) _ _ _ _ _).2 hr', rfl⟩
  · rintro ⟨t, ht, hl, tr, d', t', hs, rfl⟩
    obtain ⟨t₂, ht₂, hi, hok, -, hnot⟩ := labelB_spec hl
    cases ht₂.symm.trans ht
    exact ⟨(), tr, runL_irAct_ok.2 ⟨t, ht, hl, d', t', (Source.adequacy_ok ob
      (disciplineB_sound _ hok).1 (Source.rel_initEnv _ t₁ hnot) _ _ _ _ _).1 hs, rfl⟩⟩

end Discipline
