import Discipline.Instance
import Composed.EffectSourceRuns

/-!
# A driver with its own state

`accepted_discipline` takes any driver `h₁` over any state type with `HSim R h₁ hd`, `Total`
and `SHalts`. `Discipline.Instance` meets them for `orGiveUp hd`, which runs the model's own
handler on the model's own handle. This file meets them for a driver that shares nothing with
the model's handler: a **table driver** (`tableH`) over a state type `σ` of its own. Each row
names an operation, its arguments, the driver state it applies in, the result it answers and
the driver state it moves to; an operation with no row is a harness failure.

* `hsim_table`: if the kernel checks each row against the evaluator (`rowOkB`: from the
  encoding of the row's state, the model's handler action lists the row's result and the
  encoding of the row's next state), the driver simulates the model's handler through
  `fun s t => t = enc s`.
* `total_table`, `noLoop_table`: every operation returns, and none loops.
* `accepted_discipline_driver` (in `Discipline.Instance`): `accepted_discipline` for any such
  driver, from checks.
* `driver_good_run`: where `Source.runs` lists, for each successor of the IR action, a run of
  the term under the driver that ends in it (`goodB`), each successor is the end of a good run
  of the driver, with a log that is not empty and that the driver replays.

The table is finite, so the driver answers finitely many (operation, state) pairs. That is the
limit of this driver, not of `accepted_discipline`.
-/

namespace Discipline

open SpockIR Composed
open Composed.Source (SEval SHalts SPrefix SVia)

variable {σ : Type}

/-- A row of a table driver. -/
structure Row (σ : Type) where
  /-- The operation. -/
  name : OpName
  /-- Its arguments. -/
  args : List Val
  /-- The driver state the row applies in. -/
  pre : σ
  /-- The result the driver answers. -/
  res : Val
  /-- The driver state after it. -/
  post : σ

/-- Does the row answer this operation in this state? -/
def Row.applies [DecidableEq σ] (r : Row σ) (n : OpName) (args : List Val) (s : σ) : Bool :=
  r.name == n && valEqL r.args args && decide (r.pre = s)

/-- The outcome of an operation under a table: the first row that applies, or a failure. -/
def tableOut [DecidableEq σ] (tb : List (Row σ)) : {β : Type} → OpE β → σ → Out σ Err β
  | _, .call n [] args, s => match tb.find? (·.applies n args s) with
    | some r => .ok r.res r.post
    | none => .err (.unsupported "an operation the driver's table has no row for") s
  | _, .call _ (_ :: _) _, s => .err (.unsupported "the driver has no per-key carrier") s
  | _, .fill _ _, s => .err (.unsupported "the driver has no per-key carrier") s
  | _, .read _ _ _, s => .err (.unsupported "the driver's table has no reads") s

/-- The table driver: one deterministic step per operation. -/
def tableH [DecidableEq σ] (tb : List (Row σ)) : Handler OpE σ Err := fun _ c =>
  Act.det (tableOut tb c)

/-- Every operation of a table driver returns. -/
theorem total_table [DecidableEq σ] (tb : List (Row σ)) : Prog.Total (tableH tb) :=
  fun _ _ _ => ⟨_, Act.run_det.2 rfl⟩

/-- A table driver has no loop. -/
theorem noLoop_table [DecidableEq σ] (tb : List (Row σ)) :
    ∀ β (c : OpE β), (tableH tb β c).NoLoop := fun _ _ => trivial

/-- The check of one row against the model: the operation has a handler action, and from the
encoding of the row's state the evaluator lists, among the action's outcomes, the row's result
with the encoding of the row's next state. -/
def rowOkB (L : Layout) (c : Ctx) (fuel : Nat) (enc : σ → Val) (r : Row σ) : Bool :=
  match L.impl r.name with
  | none => false
  | some a =>
    if (L.den c fuel).res a then
      (succs c fuel a (enc r.pre :: r.args)).any fun y => valEq y (.tuple [enc r.post, r.res])
    else
      valEq r.res P && (succs c fuel a (enc r.pre :: r.args)).any fun y => valEq y (enc r.post)

theorem run_of_mem_succs {c : Ctx} {fuel : Nat} {a : ActionId} {args : List Val} {s : Val}
    (h : s ∈ succs c fuel a args) : (actionProg c fuel a args).Run default (.ok () s) := by
  unfold succs at h
  cases hl : runAction c fuel a args with
  | error e => rw [hl] at h; cases h
  | ok l => rw [hl] at h; exact ((runAction_ok hl).2.2 s).1 h

/-- A checked row is a good run of the model's handler. -/
theorem rowOk_run {L : Layout} {c : Ctx} {fuel : Nat} {enc : σ → Val} {r : Row σ}
    (h : rowOkB L c fuel enc r = true) :
    (hd (L.den c fuel) Val (.call r.name [] r.args)).Run (enc r.pre) (.ok r.res (enc r.post)) := by
  unfold rowOkB at h
  cases hi : L.impl r.name with
  | none => rw [hi] at h; cases h
  | some a =>
    rw [hi] at h
    dsimp only at h
    rw [hd_call hi, opProg_ok]
    cases hres : (L.den c fuel).res a with
    | true =>
      rw [hres] at h
      simp only [ite_true, List.any_eq_true] at h
      obtain ⟨y, hy, he⟩ := h
      exact ⟨y, actionProg_indep (run_of_mem_succs hy), Or.inl ⟨rfl, valEq_sound he⟩⟩
    | false =>
      rw [hres] at h
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨hp, y, hy, he⟩ := h
      exact ⟨y, actionProg_indep (run_of_mem_succs hy),
        Or.inr ⟨rfl, (valEq_sound he).symm, valEq_sound hp⟩⟩

/-- **A checked table driver simulates the model's handler**, through the encoding of its
states. -/
theorem hsim_table [DecidableEq σ] {L : Layout} {c : Ctx} {fuel : Nat} {enc : σ → Val}
    {tb : List (Row σ)} (h : tb.all (rowOkB L c fuel enc) = true) :
    Prog.HSim (fun s t => t = enc s) (tableH tb) (hd (L.den c fuel)) := by
  intro β cmd s₁ s₂ b s₁' hR hr
  subst hR
  have ho := Act.run_det.1 hr
  cases cmd with
  | fill pre m => cases ho
  | read n p args => cases ho
  | call n key args =>
    cases key with
    | cons k ks => cases ho
    | nil =>
      simp only [tableOut] at ho
      cases hf : tb.find? (·.applies n args s₁) with
      | none => rw [hf] at ho; cases ho
      | some r =>
        rw [hf] at ho
        cases ho
        have hm := List.mem_of_find?_eq_some hf
        have hp := List.find?_some hf
        simp only [Row.applies, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        obtain ⟨⟨rfl, ha⟩, rfl⟩ := hp
        cases valEqL_sound ha
        exact ⟨_, rowOk_run (List.all_eq_true.1 h r hm), rfl⟩

variable {L : Layout} {c : Ctx} {fuel : Nat}

/-- The check that each successor the evaluator lists is the end of a listed run of the term
under the driver `h₁` from `t₁`, with a log that is not empty. -/
def goodB {τ₁ : Type} (h₁ : Handler OpE τ₁ Err) (enc : τ₁ → Val) (L : Layout) (c : Ctx)
    (fuel : Nat) (t : Translated) (a : ActionId) (self : Val) (args : List Val) (t₁ : τ₁) : Bool :=
  (succs c fuel a (self :: args)).all fun s' =>
    (Source.runs h₁ enc (t.term.toTm (L.den c fuel)) (env0 t (frame0 L a self args) t₁) ()).any
      fun r => valEq s' (plugL L.cf r.2.1 (enc r.2.2.1)) && !r.1.isEmpty

/-- **A good run of the driver for every successor.** Where `goodB` holds, each successor `s'`
of the IR action is the end of a good run of the term under the driver: it returns a datum `d`
and a driver state `t'` with `s' = plugL L.cf d (enc t')`, its log is not empty, and the driver
replays it from `t₁` to `t'`. -/
theorem driver_good_run {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false)
    (hok : disciplineB [t.fr] t.ℓ t.term = true)
    {τ₁ : Type} {h₁ : Handler OpE τ₁ Err} {enc : τ₁ → Val} {self : Val} {args : List Val}
    {t₁ : τ₁} (hg : goodB h₁ enc L c fuel t a self args t₁ = true) {s' : Val}
    (hmem : s' ∈ succs c fuel a (self :: args)) :
    ∃ log d t', SEval h₁ enc (t.term.toTm (L.den c fuel)) (env0 t (frame0 L a self args) t₁) ()
        log (.ok (d, t') ()) ∧
      s' = plugL L.cf d (enc t') ∧ log ≠ [] ∧ Prog.Replay h₁ log t₁ t' := by
  obtain ⟨_, _, hfr, hl, _, _⟩ := translate_spec ht hi
  have hnot : t.ℓ ∉ [t.fr] := by rw [hfr, hl]; decide
  have hwt := disciplineB_sound (L.den c fuel) hok
  unfold goodB at hg
  obtain ⟨r, hr, hv⟩ := List.any_eq_true.1 (List.all_eq_true.1 hg s' hmem)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hv
  have hse := Source.seval_of_runs hr
  exact ⟨r.1, r.2.1, r.2.2.1, hse, valEq_sound hv.1, hv.2,
    Source.frame hwt.1 (Source.rel_initEnv (fun _ => frame0 L a self args) t₁ hnot) hse⟩

end Discipline
