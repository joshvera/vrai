import Discipline.Instance
import Discipline.BridgeUnit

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
* `runL_irAct` (`_ok`, `_err`; over `runL_wrap` of `Discipline.BridgeUnit`): under any handler,
  the logged runs of an action in the world are the logged runs of its term over no workload
  state.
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
def split (cf : List Nat) (s : Val) : Val × Val := (plugL cf s P, (carrierL cf s).getD P)

/-- A world as an IR state: the handle put back into the carrier fields. -/
def join (cf : List Nat) (w : Val × Val) : Val := plugL cf w.1 w.2

/-- Putting a state's own carrier back changes nothing. -/
theorem plug_carrier {cf : List Nat} {s t : Val} (h : carrierL cf s = some t) : plugL cf s t = s :=
  plugL_carrierL h

theorem join_split {cf : List Nat} {s t : Val} (h : carrierL cf s = some t) :
    join cf (split cf s) = s := by
  simp only [join, split, h, Option.getD_some, plugL_plugL]
  exact plug_carrier h

theorem split_fst {cf : List Nat} {s t : Val} (h : carrierL cf s = some t) :
    split cf s = (plugL cf s P, t) := by
  simp [split, h]

/-- The world of the successor a good outcome stands for. -/
theorem good_split {L : Layout} (hn : L.cf.Nodup) {o : Out Unit Err (Val × Val)} {s' : Val}
    (h : Good L o s') :
    ∃ d t', o = .ok (d, t') () ∧ s' = plugL L.cf d t' ∧ carrierL L.cf s' = some t' ∧
      split L.cf s' = (plugL L.cf d P, t') := by
  obtain ⟨T, fs, t', rfl, hlt, rfl, htup⟩ := h
  have hc : carrierL L.cf (.struct T (plugF L.cf fs t')) = some t' := carrierL_plugF hn hlt htup
  refine ⟨_, _, rfl, rfl, hc, ?_⟩
  rw [split_fst hc]
  show (plugL L.cf (plugL L.cf (.struct T fs) t') P, t') = _
  rw [plugL_plugL]

/-! ## The model -/

/-- The check of one label: the action translates, it is not `init`, the checker accepts its
term with reads (`disciplineRB`), and the label gives the action its number of arguments. -/
def labelB (L : Layout) (l : Label) : Bool :=
  match translate L l.1 with
  | .ok t => !t.init && disciplineRB [t.fr] t.ℓ t.term && wellCalledB L.prog l.1 (l.2.length + 1)
  | .error _ => false

/-- The strict check of a label's term (`disciplineB`): every operation is a commit point,
reads included. -/
def strictB (L : Layout) (l : Label) : Bool :=
  match translate L l.1 with
  | .ok t => disciplineB [t.fr] t.ℓ t.term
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
  if labelB L l then wrap (termOf L K l) fun d' => plugL L.cf d' P
  else .act (Act.pick (.list []))

/-- **The model with effects of an IR model.** Its initial data states are those of the IR's
initial states; its actions are the terms of the labels. -/
def EModel.ofIR (L : Layout) (c : Ctx) (fuel : Nat) (labels : List Label) :
    EModel OpE Val Err Label where
  init d := ∃ s, IRInit c fuel s ∧ d = plugL L.cf s P
  labels := labels
  acts := irAct L (L.den c fuel)

/-- What the check of a label gives. -/
theorem labelB_spec {L : Layout} {l : Label} (h : labelB L l = true) :
    ∃ t, translate L l.1 = .ok t ∧ t.init = false ∧ disciplineRB [t.fr] t.ℓ t.term = true ∧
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

/-- **The runs of an action in the world** are the runs of its term over no workload state,
with the same log, under any handler: a good run stores the datum the term returns, a failing
run leaves the data state as it was. -/
theorem runL_irAct {h : Handler OpE τ Err} {l : Label} {d : Val} {t₁ : τ}
    {tr : List (Event OpE)} {O : Out (Val × τ) Err Unit} :
    RunL (worldH Val h) (inWorld τ (irAct L K l)) (d, t₁) tr O ↔
      ∃ t, translate L l.1 = .ok t ∧ labelB L l = true ∧
        ((∃ d' t', RunL (worldH Unit h)
            (inWorld τ (trans (t.term.toTm K) fun _ => frame0 L l.1 d l.2)) ((), t₁) tr
            (.ok d' ((), t')) ∧ O = .ok () (plugL L.cf d' P, t')) ∨
          ∃ e t', RunL (worldH Unit h)
            (inWorld τ (trans (t.term.toTm K) fun _ => frame0 L l.1 d l.2)) ((), t₁) tr
            (.err e ((), t')) ∧ O = .err e (d, t')) := by
  cases hl : labelB L l with
  | false => exact ⟨fun hr => (runL_refused hl hr).elim, fun ⟨_, _, h, _⟩ => by cases h⟩
  | true =>
    obtain ⟨t, ht, -⟩ := labelB_spec hl
    have hterm : termOf L K l d = trans (t.term.toTm K) fun _ => frame0 L l.1 d l.2 := by
      simp [termOf, ht]
    have hact : irAct L K l = wrap (termOf L K l) fun d' => plugL L.cf d' P := by
      simp [irAct, hl]
    rw [hact, runL_wrap, hterm]
    exact ⟨fun h => ⟨t, ht, rfl, h⟩, fun ⟨t₂, ht₂, _, h⟩ => by cases ht.symm.trans ht₂; exact h⟩

/-- **A good run of an action in the world** is a good run of its term, the datum stored. -/
theorem runL_irAct_ok {h : Handler OpE τ Err} {l : Label} {d : Val} {t₁ : τ}
    {tr : List (Event OpE)} {w' : Val × τ} :
    RunL (worldH Val h) (inWorld τ (irAct L K l)) (d, t₁) tr (.ok () w') ↔
      ∃ t, translate L l.1 = .ok t ∧ labelB L l = true ∧ ∃ d' t',
        RunL (worldH Unit h) (inWorld τ (trans (t.term.toTm K) fun _ => frame0 L l.1 d l.2))
          ((), t₁) tr (.ok d' ((), t')) ∧ w' = (plugL L.cf d' P, t') := by
  rw [runL_irAct]
  constructor
  · rintro ⟨t, ht, hl, ⟨d', t', hr, he⟩ | ⟨e, t', -, he⟩⟩ <;> cases he
    exact ⟨t, ht, hl, d', t', hr, rfl⟩
  · rintro ⟨t, ht, hl, d', t', hr, rfl⟩
    exact ⟨t, ht, hl, Or.inl ⟨d', t', hr, rfl⟩⟩

/-- **A failing run of an action in the world** is a failing run of its term; the data state is
as it was. -/
theorem runL_irAct_err {h : Handler OpE τ Err} {l : Label} {d : Val} {t₁ : τ}
    {tr : List (Event OpE)} {e : Err} {w' : Val × τ} :
    RunL (worldH Val h) (inWorld τ (irAct L K l)) (d, t₁) tr (.err e w') ↔
      ∃ t, translate L l.1 = .ok t ∧ labelB L l = true ∧ ∃ t',
        RunL (worldH Unit h) (inWorld τ (trans (t.term.toTm K) fun _ => frame0 L l.1 d l.2))
          ((), t₁) tr (.err e ((), t')) ∧ w' = (d, t') := by
  rw [runL_irAct]
  constructor
  · rintro ⟨t, ht, hl, ⟨d', t', -, he⟩ | ⟨e', t', hr, he⟩⟩ <;> cases he
    exact ⟨t, ht, hl, t', hr, rfl⟩
  · rintro ⟨t, ht, hl, t', hr, rfl⟩
    exact ⟨t, ht, hl, Or.inr ⟨e, t', hr, rfl⟩⟩

/-- **A bound step is a good source run**, under any handler `h₁`: the model's, or a driver's
over its own state. From the data state `d` and the handle `t₁`, the bound action `l` steps to
`w'` iff its term has a source run from the frame of `d` that returns a datum `d'` and a handle
`t'` with `w' = (d' with the placeholder, t')`. No `Prog.handle` on the right. -/
theorem step_seval {c : Ctx} {fuel : Nat} {labels : List Label} (h₁ : Handler OpE τ Err)
    (ob : τ → Val) (l : Label) (d : Val) (t₁ : τ) (w' : Val × τ) :
    (EModel.ofIR L c fuel labels).step h₁ l (d, t₁) w' ↔
      ∃ t, translate L l.1 = .ok t ∧ labelB L l = true ∧ ∃ tr d' t',
        SEval h₁ ob (t.term.toTm (L.den c fuel)) (env0 t (frame0 L l.1 d l.2) t₁) () tr
          (.ok (d', t') ()) ∧ w' = (plugL L.cf d' P, t') := by
  simp only [EModel.step, EModel.bound, Prog.toTransition_handle, EModel.ofIR]
  constructor
  · rintro ⟨⟨⟩, tr, hr⟩
    obtain ⟨t, ht, hl, d', t', hr', rfl⟩ := runL_irAct_ok.1 hr
    obtain ⟨_, _, hi, hok, -, hnot⟩ := labelB_spec hl
    rename_i t₂ ht₂
    cases ht₂.symm.trans ht
    exact ⟨t, ht, hl, tr, d', t', (Source.adequacy_ok ob (disciplineRB_sound _ hok).1
      (Source.rel_initEnv _ t₁ hnot) _ _ _ _ _).2 hr', rfl⟩
  · rintro ⟨t, ht, hl, tr, d', t', hs, rfl⟩
    obtain ⟨t₂, ht₂, hi, hok, -, hnot⟩ := labelB_spec hl
    cases ht₂.symm.trans ht
    exact ⟨(), tr, runL_irAct_ok.2 ⟨t, ht, hl, d', t', (Source.adequacy_ok ob
      (disciplineRB_sound _ hok).1 (Source.rel_initEnv _ t₁ hnot) _ _ _ _ _).1 hs, rfl⟩⟩

end Discipline
