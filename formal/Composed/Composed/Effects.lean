import Composed.Act

/-!
# User-defined effects on the loop core

A user effect is a signature `E : Type → Type`, one constructor per operation (`Net.send`,
`Net.recv`). A program `Prog E σ ε α` has the shape of the step layer's `Act` (atomic steps,
`bind`, `loop`) plus one constructor, `op`, that performs an operation of `E`. It corresponds to Velvet's
`FreerMonad (EffSum (BaseEff (Act σ ε)) E)` with its `iter` (`Velvet/Core/FreerMonad` at
ce0dc5c), over the loop core's `Act`; no translation between the two is proved, and `Prog` is
a syntax tree with a `bind` node, so it is not a lawful monad up to equality as `FreerMonad` is.

An effect has two independent meanings, as in Velvet:

* a **specification** `OpSpec`: a predicate transformer per operation, which proofs use
  (Velvet's `WP (E β) β Pred EPred`);
* any number of **handlers** `Handler`: an `Act` program per operation, which the checker runs
  (Velvet's `HasInterpreter E m`). A model's handler, another model's handler and (outside Lean)
  a driver are handlers of the same signature.

The one obligation that ties them is `Refines h sp` (Velvet's `LawfulEffWP`), and this file
proves:

* `soundness`: a partial-correctness property proved against the specification holds under
  every refining handler; loops use the invariant rule, as Velvet's `iter` does. `wlp` reads an
  operation up to consequence, so it is monotone (`wlp_mono`) with no condition on the
  specification.
* `wlp_specOf`: a handler-defined specification needs no proof and is exact.
* `run_handle`: the runs of the handled program are exactly the runs of `RunL`, which logs every
  operation with its result (`Event`). A log is what a driver performs and a trace records.
* `refines_specOf_iff`, `runL_mono`: a contract can be another handler; outcome inclusion
  (`Within`) is refinement, and carries to logs.
* `runL_ok_covers`, `covers_iff_wpA`: coverage (`Covers`, the angelic obligation) transfers good
  runs, so enabledness and deadlock freedom. `Refines` alone is safety only (`stuck_refines`).
* `runL_sim`: a forward simulation `R` between two state types carries good logged runs from one
  handler to another with the same log. This is the driver theorem's core: a driver has its own
  state, and `Within` compares handlers over one state.
* `steps_iff`, `steps_mono`: logged behaviours of a labelled family of actions, one log line per
  step, are the reachability of the handled system.

The angelic reading of a handled program is `wpA_handle`, read through logs. The executable
validator is in `EffectReplay.lean`; handlers over their own state are in `EffectLift.lean`.
-/

namespace Composed

/-- A program over the step layer and the operations of the signature `E`. -/
inductive Prog (E : Type → Type) (σ ε : Type) : Type → Type 1 where
  /-- A step-layer program. -/
  | act {α : Type} (x : Act σ ε α) : Prog E σ ε α
  /-- Perform an operation of `E`. -/
  | op {α : Type} (c : E α) : Prog E σ ε α
  /-- Run `x`, then `f` on its result. -/
  | bind {α β : Type} (x : Prog E σ ε α) (f : α → Prog E σ ε β) : Prog E σ ε β
  /-- Run `k a`; on `.inl a'` go round again, on `.inr b` return `b`. -/
  | loop {α β : Type} (k : α → Prog E σ ε (α ⊕ β)) (a : α) : Prog E σ ε β

/-- A handler gives every operation a meaning as a step-layer program. -/
abbrev Handler (E : Type → Type) (σ ε : Type) : Type 1 := (β : Type) → E β → Act σ ε β

/-- The handler whose every call fails at once and changes nothing. -/
def Handler.null {E : Type → Type} {σ ε : Type} (e : ε) : Handler E σ ε := fun _ _ => Act.fail e

/-- A specification gives every operation a demonic predicate transformer: `sp β c Q Er s` is a
precondition for `c`, run from `s`, to end in `Q` or fail in `Er` (partial correctness). -/
abbrev OpSpec (E : Type → Type) (σ ε : Type) : Type 1 :=
  (β : Type) → E β → (β → σ → Prop) → (ε → σ → Prop) → σ → Prop

/-- One performed operation and the result it returned. A failure is not an event: it ends the
run (errors the model handles are results, in `β`). -/
structure Event (E : Type → Type) : Type 1 where
  {β : Type}
  op : E β
  res : β

/-- What an outcome of the operation `c` logs: its result, or nothing if it failed. -/
def Out.log {E : Type → Type} {σ ε α : Type} (c : E α) : Out σ ε α → List (Event E)
  | .ok b _ => [⟨c, b⟩]
  | .err _ _ => []

/-- The result of an outcome, without its state. -/
def Out.toExcept {σ ε α : Type} : Out σ ε α → Except ε α
  | .ok a _ => .ok a
  | .err e _ => .error e

/-- The state of an outcome. -/
def Out.state {σ ε α : Type} : Out σ ε α → σ
  | .ok _ s => s
  | .err _ s => s

/-- The outcome ended well. -/
def Out.IsOk {σ ε α : Type} : Out σ ε α → Prop
  | .ok _ _ => True
  | .err _ _ => False

namespace Prog

variable {E : Type → Type} {σ ε α β γ : Type}

instance : Monad (Prog E σ ε) where
  pure a := .act (Act.pure a)
  bind := .bind

/-- What follows one round of a loop. -/
def again (k : α → Prog E σ ε (α ⊕ β)) : α ⊕ β → Prog E σ ε β
  | .inl a => .loop k a
  | .inr b => .act (Act.pure b)

/-- Run a program with a handler (Velvet's `FreerMonad.interp`). -/
def handle (h : Handler E σ ε) : {α : Type} → Prog E σ ε α → Act σ ε α
  | _, .act x => x
  | _, .op c => h _ c
  | _, .bind x f => Act.bind (handle h x) (fun a => handle h (f a))
  | _, .loop k a => Act.loop (fun a => handle h (k a)) a

theorem handle_again (h : Handler E σ ε) (k : α → Prog E σ ε (α ⊕ β)) :
    (fun r => handle h (again k r)) = Act.again (fun a => handle h (k a)) := by
  funext r
  cases r <;> rfl

/-! ## Specifications -/

/-- One unfolding of a loop, for partial correctness. -/
theorem _root_.Composed.Act.wlp_loop_unfold {k : α → Act σ ε (α ⊕ β)} {a : α} {Q : β → σ → Prop}
    {Er : ε → σ → Prop} {s : σ} (h : (Act.loop k a).wlp Q Er s) :
    (k a).wlp (Act.sumPost (fun a' s' => (Act.loop k a').wlp Q Er s') Q) Er s := by
  rw [← Act.wpD_true, Act.wpD_loop, Act.wpD_true] at h
  refine Act.wlp_mono (fun r t hr => ?_) (fun _ _ he => he) h
  cases r with
  | inl a' => exact Act.wpD_true.1 hr
  | inr b => exact hr

/-- The demonic weakest liberal precondition of a program, reading each operation by `sp`. A loop
needs an invariant (Velvet's partial `iter` rule). -/
def wlp (sp : OpSpec E σ ε) : {α : Type} → Prog E σ ε α → (α → σ → Prop) → (ε → σ → Prop) → σ → Prop
  | _, .act x, Q, Er, s => x.wlp Q Er s
  | _, .op c, Q, Er, s =>
      ∃ Q' Er', sp _ c Q' Er' s ∧ (∀ b t, Q' b t → Q b t) ∧ ∀ e t, Er' e t → Er e t
  | _, .bind x f, Q, Er, s => wlp sp x (fun a s' => wlp sp (f a) Q Er s') Er s
  | _, .loop k a, Q, Er, s =>
      ∃ I : _ → σ → Prop, I a s ∧ ∀ a' s', I a' s' → wlp sp (k a') (Act.sumPost I Q) Er s'

/-- The consequence rule, for any specification: `wlp` reads an operation up to consequence, so
`OpSpec` needs no monotonicity field (Velvet's `wp_trans_monotone`). -/
theorem wlp_mono (sp : OpSpec E σ ε) : ∀ {α : Type} (x : Prog E σ ε α) {Q Q' : α → σ → Prop}
    {Er Er' : ε → σ → Prop} {s : σ}, (∀ a t, Q a t → Q' a t) → (∀ e t, Er e t → Er' e t) →
    wlp sp x Q Er s → wlp sp x Q' Er' s := by
  intro α x
  induction x with
  | act x => intro Q Q' Er Er' s hQ hE h; exact Act.wlp_mono hQ hE h
  | op c =>
    rintro Q Q' Er Er' s hQ hE ⟨Q₀, E₀, h, h1, h2⟩
    exact ⟨Q₀, E₀, h, fun b t hb => hQ b t (h1 b t hb), fun e t he => hE e t (h2 e t he)⟩
  | bind x f ihx ihf =>
    intro Q Q' Er Er' s hQ hE h
    exact ihx (fun a t ha => ihf a hQ hE ha) hE h
  | loop k a ih =>
    rintro Q Q' Er Er' s hQ hE ⟨I, hI, hstep⟩
    refine ⟨I, hI, fun a' s' hI' => ih a' (fun r t hr => ?_) hE (hstep a' s' hI')⟩
    cases r with
    | inl a'' => exact hr
    | inr b => exact hQ b t hr

/-- An operation read by its specification, without weakening. -/
theorem wlp_op {sp : OpSpec E σ ε} {c : E β} {Q : β → σ → Prop} {Er : ε → σ → Prop} {s : σ}
    (h : sp β c Q Er s) : wlp sp (.op c) Q Er s :=
  ⟨Q, Er, h, fun _ _ h => h, fun _ _ h => h⟩

/-- The per-effect obligation (Velvet's `LawfulEffWP`). -/
def Refines (h : Handler E σ ε) (sp : OpSpec E σ ε) : Prop :=
  ∀ (β : Type) (c : E β) (Q : β → σ → Prop) (Er : ε → σ → Prop) (s : σ),
    sp β c Q Er s → (h β c).wlp Q Er s

/-- **Soundness** (Velvet's `FreerMonad.soundness`). -/
theorem soundness {h : Handler E σ ε} {sp : OpSpec E σ ε} (hr : Refines h sp) :
    ∀ {α : Type} (x : Prog E σ ε α) (Q : α → σ → Prop) (Er : ε → σ → Prop) (s : σ),
      wlp sp x Q Er s → (handle h x).wlp Q Er s := by
  intro α x
  induction x with
  | act x => intro Q Er s hw; exact hw
  | op c =>
    rintro Q Er s ⟨Q', Er', hw, h1, h2⟩
    exact Act.wlp_mono h1 h2 (hr _ c Q' Er' s hw)
  | bind x f ihx ihf =>
    intro Q Er s hw
    simp only [handle, Act.wlp_bind]
    exact Act.wlp_mono (fun a t ha => ihf a Q Er t ha) (fun _ _ he => he) (ihx _ Er s hw)
  | loop k a ih =>
    intro Q Er s hw
    obtain ⟨I, hI, hstep⟩ := hw
    exact Act.wlp_loop_inv (I := I) (fun a' s' hI' => ih a' _ Er s' (hstep a' s' hI')) hI

/-- The specification a handler defines. -/
def specOf (h : Handler E σ ε) : OpSpec E σ ε := fun _ c Q Er s => (h _ c).wlp Q Er s

theorem refines_specOf (h : Handler E σ ε) : Refines h (specOf h) := fun _ _ _ _ _ hs => hs

/-- **Exactness.** A handler-defined specification computes the handled program's precondition;
for a loop, the strongest invariant is the loop's own precondition. -/
theorem wlp_specOf (h : Handler E σ ε) :
    ∀ {α : Type} (x : Prog E σ ε α) (Q : α → σ → Prop) (Er : ε → σ → Prop) (s : σ),
      wlp (specOf h) x Q Er s ↔ (handle h x).wlp Q Er s := by
  intro α x
  induction x with
  | act x => intro Q Er s; exact Iff.rfl
  | op c =>
    intro Q Er s
    exact ⟨fun ⟨_, _, hw, h1, h2⟩ => Act.wlp_mono h1 h2 hw, fun hw => wlp_op hw⟩
  | bind x f ihx ihf =>
    intro Q Er s
    simp only [wlp, handle, Act.wlp_bind]
    rw [ihx]
    exact ⟨Act.wlp_mono (fun a t ha => (ihf a Q Er t).1 ha) (fun _ _ he => he),
      Act.wlp_mono (fun a t ha => (ihf a Q Er t).2 ha) (fun _ _ he => he)⟩
  | loop k a ih =>
    intro Q Er s
    simp only [wlp, handle]
    constructor
    · rintro ⟨I, hI, hstep⟩
      exact Act.wlp_loop_inv (I := I) (fun a' s' hI' => (ih a' _ Er s').1 (hstep a' s' hI')) hI
    · intro hw
      refine ⟨fun a' s' => (Act.loop (fun a => handle h (k a)) a').wlp Q Er s', hw, ?_⟩
      intro a' s' hI'
      exact (ih a' _ Er s').2 (Act.wlp_loop_unfold hI')

/-- `Refines` is about safety only: a handler with no outcomes refines every specification. -/
theorem stuck_refines (sp : OpSpec E σ ε) (h : Handler E σ ε)
    (hstuck : ∀ (β : Type) (c : E β) (s : σ) (o : Out σ ε β), ¬ (h β c).Run s o) : Refines h sp :=
  fun β c _ _ s _ o ho => absurd ho (hstuck β c s o)

/-! ## Logged runs -/

/-- `RunL h x s tr o`: a run of `x` from `s` under `h` performs the operations `tr`, with their
results, in order, and ends in `o`. A failing operation ends the run and logs nothing. -/
inductive RunL (h : Handler E σ ε) : {α : Type} → Prog E σ ε α → σ → List (Event E) →
    Out σ ε α → Prop where
  | act {α : Type} {x : Act σ ε α} {s : σ} {o : Out σ ε α} (hx : x.Run s o) :
      RunL h (.act x) s [] o
  | op {α : Type} {c : E α} {s : σ} {o : Out σ ε α} (hc : (h α c).Run s o) :
      RunL h (.op c) s (o.log c) o
  | bindOk {α β : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s s' : σ} {a : α}
      {tr₁ tr₂ : List (Event E)} {o : Out σ ε β}
      (hx : RunL h x s tr₁ (.ok a s')) (hf : RunL h (f a) s' tr₂ o) :
      RunL h (.bind x f) s (tr₁ ++ tr₂) o
  | bindErr {α β : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s s' : σ} {e : ε}
      {tr : List (Event E)} (hx : RunL h x s tr (.err e s')) :
      RunL h (.bind x f) s tr (.err e s')
  | loop {α β : Type} {k : α → Prog E σ ε (α ⊕ β)} {a : α} {s : σ} {tr : List (Event E)}
      {o : Out σ ε β} (hl : RunL h (.bind (k a) (again k)) s tr o) :
      RunL h (.loop k a) s tr o

theorem run_of_runL {h : Handler E σ ε} {α : Type} {x : Prog E σ ε α} {s : σ}
    {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h x s tr o) : (handle h x).Run s o := by
  induction hr with
  | act hx => exact hx
  | op hc => exact hc
  | bindOk _ _ ih₁ ih₂ => exact Act.Run.bindOk ih₁ ih₂
  | bindErr _ ih => exact Act.Run.bindErr ih
  | @loop _ _ k a _ _ _ _ ih =>
    refine Act.Run.loop ?_
    have : handle h (Prog.bind (k a) (again k)) =
        Act.bind (handle h (k a)) (Act.again (fun a => handle h (k a))) := by
      simp only [handle]; rw [handle_again]
    rw [this] at ih
    exact ih

theorem runL_of_run (h : Handler E σ ε) {α : Type} {y : Act σ ε α} {s : σ} {o : Out σ ε α}
    (hr : y.Run s o) : ∀ x : Prog E σ ε α, handle h x = y → ∃ tr, RunL h x s tr o := by
  induction hr with
  | step hm =>
    intro x hx
    cases x with
    | act x' => simp only [handle] at hx; subst hx; exact ⟨[], .act (Act.Run.step hm)⟩
    | op c => simp only [handle] at hx; exact ⟨_, .op (hx ▸ Act.Run.step hm)⟩
    | bind => simp only [handle] at hx; cases hx
    | loop => simp only [handle] at hx; cases hx
  | bindOk hx hf ihx ihf =>
    intro x heq
    cases x with
    | act x' => simp only [handle] at heq; subst heq; exact ⟨[], .act (Act.Run.bindOk hx hf)⟩
    | op c => simp only [handle] at heq; exact ⟨_, .op (heq ▸ Act.Run.bindOk hx hf)⟩
    | bind x₁ f₁ =>
      simp only [handle] at heq
      cases heq
      obtain ⟨tr₁, h₁⟩ := ihx x₁ rfl
      obtain ⟨tr₂, h₂⟩ := ihf (f₁ _) rfl
      exact ⟨_, .bindOk h₁ h₂⟩
    | loop => simp only [handle] at heq; cases heq
  | bindErr hx ihx =>
    intro x heq
    cases x with
    | act x' => simp only [handle] at heq; subst heq; exact ⟨[], .act (Act.Run.bindErr hx)⟩
    | op c => simp only [handle] at heq; exact ⟨_, .op (heq ▸ Act.Run.bindErr hx)⟩
    | bind x₁ f₁ =>
      simp only [handle] at heq
      cases heq
      obtain ⟨tr, h₁⟩ := ihx x₁ rfl
      exact ⟨_, .bindErr h₁⟩
    | loop => simp only [handle] at heq; cases heq
  | loop hl ih =>
    intro x heq
    cases x with
    | act x' => simp only [handle] at heq; subst heq; exact ⟨[], .act (Act.Run.loop hl)⟩
    | op c => simp only [handle] at heq; exact ⟨_, .op (heq ▸ Act.Run.loop hl)⟩
    | bind => simp only [handle] at heq; cases heq
    | loop k₁ a₁ =>
      simp only [handle] at heq
      cases heq
      obtain ⟨tr, h₁⟩ := ih (Prog.bind (k₁ _) (again k₁)) (by
        simp only [handle]; rw [handle_again])
      exact ⟨tr, .loop h₁⟩

/-- **The handled program's runs are exactly the logged runs.** So the checker, which runs the
handled program, and trace validation, which matches logs, read the same runs. -/
theorem run_handle (h : Handler E σ ε) (x : Prog E σ ε α) (s : σ) (o : Out σ ε α) :
    (handle h x).Run s o ↔ ∃ tr, RunL h x s tr o :=
  ⟨fun hr => runL_of_run h hr x rfl, fun ⟨_, hr⟩ => run_of_runL hr⟩

theorem toTransition_handle (h : Handler E σ ε) (x : Prog E σ ε α) (s s' : σ) :
    (handle h x).toTransition s s' ↔ ∃ a tr, RunL h x s tr (.ok a s') := by
  simp only [Act.toTransition, run_handle]

/-- A program with its result dropped: the form of an action of a model. -/
@[reducible] def discard (x : Prog E σ ε α) : Prog E σ ε Unit :=
  .bind x fun _ => .act (Act.pure ())

/-- Good runs of a program followed by a step that only returns. `p` is `Act.pure ()`, or its
image in a larger state. -/
theorem runL_bind_unit_ok {h : Handler E σ ε} {x : Prog E σ ε α} {p : Act σ ε Unit}
    (hp : ∀ s o, p.Run s o ↔ o = .ok () s) {s s' : σ} {tr : List (Event E)} :
    RunL h (.bind x fun _ => .act p) s tr (.ok () s') ↔ ∃ a, RunL h x s tr (.ok a s') := by
  constructor
  · intro hr
    cases hr with
    | bindOk hx hf =>
      cases hf with
      | act hq =>
        cases (hp _ _).1 hq
        rw [List.append_nil]
        exact ⟨_, hx⟩
  · rintro ⟨a, hx⟩
    have := RunL.bindOk (f := fun _ => Prog.act p) hx (.act ((hp s' _).2 rfl))
    rwa [List.append_nil] at this

/-- Failing runs of a program followed by a step that only returns. -/
theorem runL_bind_unit_err {h : Handler E σ ε} {x : Prog E σ ε α} {p : Act σ ε Unit}
    (hp : ∀ s o, p.Run s o ↔ o = .ok () s) {s s' : σ} {tr : List (Event E)} {err : ε} :
    RunL h (.bind x fun _ => .act p) s tr (.err err s') ↔ RunL h x s tr (.err err s') := by
  constructor
  · intro hr
    cases hr with
    | bindOk hx hf =>
      cases hf with
      | act hq => cases (hp _ _).1 hq
    | bindErr hx => exact hx
  · intro hx
    exact .bindErr hx

/-- The angelic precondition of a handled program: some logged run ends well. -/
theorem wpA_handle (h : Handler E σ ε) (x : Prog E σ ε α) (Q : α → σ → Prop)
    (Er : ε → σ → Prop) (s : σ) :
    (handle h x).wpA Q Er s ↔ ∃ tr o, RunL h x s tr o ∧ o.post Q Er := by
  constructor
  · rintro ⟨o, ho, hp⟩
    obtain ⟨tr, htr⟩ := (run_handle h x s o).1 ho
    exact ⟨tr, o, htr, hp⟩
  · rintro ⟨tr, o, htr, hp⟩
    exact ⟨o, (run_handle h x s o).2 ⟨tr, htr⟩, hp⟩

/-! ## Handlers compared by their outcomes -/

/-- `h₁` only does what `h₂` allows. -/
def Within (h₁ h₂ : Handler E σ ε) : Prop :=
  ∀ (β : Type) (c : E β) (s : σ) (o : Out σ ε β), (h₁ β c).Run s o → (h₂ β c).Run s o

/-- **Contracts are handlers.** -/
theorem refines_specOf_iff (h₁ h₂ : Handler E σ ε) : Refines h₁ (specOf h₂) ↔ Within h₁ h₂ := by
  constructor
  · intro hr β c s o ho
    have := hr β c (fun b s' => (h₂ β c).Run s (.ok b s')) (fun e s' => (h₂ β c).Run s (.err e s'))
      s (fun o' ho' => by cases o' <;> exact ho') o ho
    cases o <;> exact this
  · intro hw β c Q Er s hs o ho
    exact hs o (hw β c s o ho)

/-! ## Simulation across state types -/

section Sim

variable {σ₁ σ₂ : Type}

/-- Related outcomes: the same result, related states. -/
def ORel (R : σ₁ → σ₂ → Prop) (o₁ : Out σ₁ ε α) (o₂ : Out σ₂ ε α) : Prop :=
  o₁.toExcept = o₂.toExcept ∧ R o₁.state o₂.state

/-- Forward simulation of step-layer programs. -/
def ActSim (R : σ₁ → σ₂ → Prop) (x₁ : Act σ₁ ε α) (x₂ : Act σ₂ ε α) : Prop :=
  ∀ s₁ s₂ o₁, R s₁ s₂ → x₁.Run s₁ o₁ → ∃ o₂, x₂.Run s₂ o₂ ∧ ORel R o₁ o₂

/-- Two programs of the same shape, with the same operations, whose step-layer parts simulate. -/
inductive PSim (R : σ₁ → σ₂ → Prop) : {α : Type} → Prog E σ₁ ε α → Prog E σ₂ ε α → Prop
  | act {α : Type} {x₁ : Act σ₁ ε α} {x₂ : Act σ₂ ε α} (h : ActSim R x₁ x₂) :
      PSim R (.act x₁) (.act x₂)
  | op {α : Type} (c : E α) : PSim R (.op c) (.op c)
  | bind {α β : Type} {x₁ : Prog E σ₁ ε α} {x₂ : Prog E σ₂ ε α} {f₁ : α → Prog E σ₁ ε β}
      {f₂ : α → Prog E σ₂ ε β} (hx : PSim R x₁ x₂) (hf : ∀ a, PSim R (f₁ a) (f₂ a)) :
      PSim R (.bind x₁ f₁) (.bind x₂ f₂)
  | loop {α β : Type} {k₁ : α → Prog E σ₁ ε (α ⊕ β)} {k₂ : α → Prog E σ₂ ε (α ⊕ β)}
      (hk : ∀ a, PSim R (k₁ a) (k₂ a)) (a : α) : PSim R (.loop k₁ a) (.loop k₂ a)

/-- `h₁` (say, a driver's) simulates `h₂` (the model's) through `R`, on good outcomes. Lines end
well, so a driver's failures (harness errors) are not matched here: they end no line. A failed
operation may still change the driver's state; what a harness that goes on after it owes is
`FSim` in `EffectAttempt.lean`. -/
def HSim (R : σ₁ → σ₂ → Prop) (h₁ : Handler E σ₁ ε) (h₂ : Handler E σ₂ ε) : Prop :=
  ∀ (β : Type) (c : E β) s₁ s₂ (b : β) s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.ok b s₁') →
    ∃ s₂', (h₂ β c).Run s₂ (.ok b s₂') ∧ R s₁' s₂'

/-- **Simulation carries good logged runs**, with the same log. -/
theorem runL_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) {α : Type} {x₁ : Prog E σ₁ ε α} {s₁ : σ₁} {tr : List (Event E)}
    {o₁ : Out σ₁ ε α} (hr : RunL h₁ x₁ s₁ tr o₁) :
    o₁.IsOk → ∀ (x₂ : Prog E σ₂ ε α) (s₂ : σ₂), PSim R x₁ x₂ → R s₁ s₂ →
      ∃ o₂, RunL h₂ x₂ s₂ tr o₂ ∧ ORel R o₁ o₂ := by
  induction hr with
  | act hx =>
    intro _ x₂ s₂ hs hR
    cases hs with
    | act h =>
      obtain ⟨o₂, ho₂, hrel⟩ := h _ _ _ hR hx
      exact ⟨o₂, .act ho₂, hrel⟩
  | @op _ c s o hc =>
    intro hok x₂ s₂ hs hR
    cases hs
    cases o with
    | err _ _ => exact hok.elim
    | ok b s' =>
      obtain ⟨s₂', ho₂, hR'⟩ := hh _ c _ _ _ _ hR hc
      exact ⟨.ok b s₂', .op ho₂, rfl, hR'⟩
  | bindOk _ _ ih₁ ih₂ =>
    intro hok x₂ s₂ hs hR
    cases hs with
    | bind hx hf =>
      obtain ⟨o₂, ho₂, he, hR'⟩ := ih₁ trivial _ _ hx hR
      cases o₂ with
      | err _ _ => cases he
      | ok a₂ t₂ =>
        cases he
        obtain ⟨o₃, ho₃, hrel⟩ := ih₂ hok _ _ (hf _) hR'
        exact ⟨o₃, .bindOk ho₂ ho₃, hrel⟩
  | bindErr _ _ => intro hok; exact hok.elim
  | @loop _ _ k₁ a s tr o _ ih =>
    intro hok x₂ s₂ hs hR
    cases hs with
    | @loop _ _ _ k₂ hk _ =>
      have hag : ∀ r, PSim R (again k₁ r) (again k₂ r) := by
        intro r
        cases r with
        | inl a => exact PSim.loop hk a
        | inr b =>
          refine PSim.act fun s₁ s₂ o₁ hR ho => ?_
          rw [Act.run_pure] at ho; subst ho
          exact ⟨.ok b s₂, Act.run_pure.2 rfl, rfl, hR⟩
      obtain ⟨o₂, ho₂, hrel⟩ := ih hok _ _ (PSim.bind (hk _) hag) hR
      exact ⟨o₂, .loop ho₂, hrel⟩

end Sim

/-- Every program simulates itself through equality; with `HSim Eq`, `runL_sim` is
`runL_mono`. -/
theorem psim_refl : ∀ {α : Type} (x : Prog E σ ε α), PSim (E := E) (ε := ε) Eq x x
  | _, .act _ => .act fun _ _ o₁ hR ho => ⟨o₁, hR ▸ ho, rfl, rfl⟩
  | _, .op c => .op c
  | _, .bind x f => .bind (psim_refl x) (fun a => psim_refl (f a))
  | _, .loop k a => .loop (fun a => psim_refl (k a)) a

theorem hsim_of_within {h₁ h₂ : Handler E σ ε} (hw : Within h₁ h₂) : HSim Eq h₁ h₂ :=
  fun β c s₁ _ _ s₁' hR ho => by subst hR; exact ⟨s₁', hw β c s₁ _ ho, rfl⟩

/-- A handler within another only produces good logs the other explains: `runL_sim` at `Eq`. -/
theorem runL_hsim_eq {h₁ h₂ : Handler E σ ε} (hh : HSim Eq h₁ h₂) {x : Prog E σ ε α} {s : σ}
    {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h₁ x s tr o) (hok : o.IsOk) :
    RunL h₂ x s tr o := by
  obtain ⟨o₂, ho₂, he, hs⟩ := runL_sim hh hr hok x s (psim_refl x) rfl
  have : o = o₂ := by cases o <;> cases o₂ <;> cases he <;> cases hs <;> rfl
  exact this ▸ ho₂

theorem runL_mono {h₁ h₂ : Handler E σ ε} (hw : Within h₁ h₂) {x : Prog E σ ε α} {s : σ}
    {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h₁ x s tr o) (hok : o.IsOk) :
    RunL h₂ x s tr o :=
  runL_hsim_eq (hsim_of_within hw) hr hok

/-- **Inclusion on an invariant of the handler's own state.** If `I` holds, is kept by every
good outcome of `h₁`, and those outcomes are `h₂`'s where `I` holds, then `h₁` simulates `h₂`
through `R a b := a = b ∧ I a`. This carries logs (`runL_sim`); it is not a `Refines`. -/
theorem hsim_inv {h₁ h₂ : Handler E σ ε} {I : σ → Prop}
    (hw : ∀ β (c : E β) s b s', I s → (h₁ β c).Run s (.ok b s') →
      (h₂ β c).Run s (.ok b s') ∧ I s') :
    HSim (fun a b => a = b ∧ I a) h₁ h₂ := by
  rintro β c s₁ s₂ b s₁' ⟨rfl, hI⟩ ho
  exact ⟨s₁', (hw β c _ _ _ hI ho).1, rfl, (hw β c _ _ _ hI ho).2⟩

/-! ## Coverage: the angelic obligation -/

/-- `h₁` keeps every good outcome of `h₂`. -/
def Covers (h₁ h₂ : Handler E σ ε) : Prop :=
  ∀ (β : Type) (c : E β) (s : σ) (b : β) (s' : σ),
    (h₂ β c).Run s (.ok b s') → (h₁ β c).Run s (.ok b s')

/-- Coverage is good-outcome inclusion: `Covers h₁ h₂` is `HSim Eq h₂ h₁`. `Within h₁ h₂`
implies `HSim Eq h₁ h₂` (`hsim_of_within`) and also includes failures. -/
theorem covers_iff_hsim (h₁ h₂ : Handler E σ ε) : Covers h₁ h₂ ↔ HSim Eq h₂ h₁ :=
  ⟨fun hc β c s₁ _ b s₁' hR ho => hR ▸ ⟨s₁', hc β c s₁ b s₁' ho, rfl⟩,
   fun hh β c s b s' ho => by
     obtain ⟨s₂', ho', rfl⟩ := hh β c s s b s' rfl ho
     exact ho'⟩

/-- **Coverage transfers good runs**, so the handled transition relation, enabledness and
deadlock freedom. -/
theorem runL_ok_covers {h₁ h₂ : Handler E σ ε} (hc : Covers h₁ h₂) {x : Prog E σ ε α} {s : σ}
    {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h₂ x s tr o) (hok : o.IsOk) :
    RunL h₁ x s tr o :=
  runL_hsim_eq ((covers_iff_hsim h₁ h₂).1 hc) hr hok

theorem toTransition_covers {h₁ h₂ : Handler E σ ε} (hc : Covers h₁ h₂) (x : Prog E σ ε α)
    {s s' : σ} : (handle h₂ x).toTransition s s' → (handle h₁ x).toTransition s s' := by
  rintro ⟨a, ha⟩
  obtain ⟨tr, htr⟩ := (run_handle h₂ x s _).1 ha
  exact ⟨a, (run_handle h₁ x s _).2 ⟨tr, runL_ok_covers hc htr trivial⟩⟩

/-- **`Covers` is the angelic obligation**: what `h₂` can reach, `h₁` can. -/
theorem covers_iff_wpA (h₁ h₂ : Handler E σ ε) :
    Covers h₁ h₂ ↔ ∀ (β : Type) (c : E β) (Q : β → σ → Prop) (s : σ),
      (h₂ β c).wpA Q (fun _ _ => False) s → (h₁ β c).wpA Q (fun _ _ => False) s := by
  constructor
  · rintro hc β c Q s ⟨o, ho, hp⟩
    cases o with
    | ok b s' => exact ⟨.ok b s', hc β c s b s' ho, hp⟩
    | err e s' => exact hp.elim
  · intro hw β c s b s' ho
    obtain ⟨o, ho', hp⟩ := hw β c (fun b' t => b' = b ∧ t = s') s ⟨_, ho, rfl, rfl⟩
    cases o with
    | ok b' t => obtain ⟨rfl, rfl⟩ := hp; exact ho'
    | err e t => exact hp.elim

theorem wpA_covers {h₁ h₂ : Handler E σ ε} (hc : Covers h₁ h₂) (x : Prog E σ ε α)
    (Q : α → σ → Prop) (s : σ) :
    (handle h₂ x).wpA Q (fun _ _ => False) s → (handle h₁ x).wpA Q (fun _ _ => False) s := by
  rintro ⟨o, ho, hp⟩
  cases o with
  | err e t => exact hp.elim
  | ok a t =>
    obtain ⟨tr, htr⟩ := (run_handle h₂ x s _).1 ho
    exact ⟨_, (run_handle h₁ x s _).2 ⟨tr, runL_ok_covers hc htr trivial⟩, hp⟩

/-! ## Logged behaviours of a labelled system -/

/-- One logged line: action `l` of the family `acts` ran from `s`, performed `tr`, and ended well
in `s'` (an RFD0008 line: the action, its operations, the state after). -/
def LStep {Lab : Type} (h : Handler E σ ε) (acts : Lab → Prog E σ ε α) (s : σ)
    (line : Lab × List (Event E)) (s' : σ) : Prop :=
  ∃ a, RunL h (acts line.1) s line.2 (.ok a s')

/-- A behaviour of steps of `r`, one line per step. -/
inductive Steps.{u, v} {S : Type u} {L : Type v} (r : S → L → S → Prop) : S → List L → S → Prop
  | refl (s : S) : Steps r s [] s
  | step {s s₁ s' : S} {l : L} {ls : List L} (h₁ : r s l s₁) (h₂ : Steps r s₁ ls s') :
      Steps r s (l :: ls) s'

/-- Reflexive-transitive closure. -/
inductive Reach {S : Type} (r : S → S → Prop) : S → S → Prop
  | refl (s : S) : Reach r s s
  | step {s t u : S} (h₁ : r s t) (h₂ : Reach r t u) : Reach r s u

/-- Reachability composes. -/
theorem Reach.trans {S : Type} {r : S → S → Prop} {s t u : S} (h₁ : Reach r s t)
    (h₂ : Reach r t u) : Reach r s u := by
  induction h₁ with
  | refl _ => exact h₂
  | step h _ ih => exact Reach.step h (ih h₂)

/-- Reachability is monotone in the relation. -/
theorem Reach.mono {S : Type} {r r' : S → S → Prop} (hrr : ∀ s t, r s t → r' s t) {s t : S}
    (h : Reach r s t) : Reach r' s t := by
  induction h with
  | refl _ => exact Reach.refl _
  | step h _ ih => exact Reach.step (hrr _ _ h) ih

/-- **Logged behaviours are the handled system's reachability.** -/
theorem steps_iff {Lab : Type} (h : Handler E σ ε) (acts : Lab → Prog E σ ε α) (s s' : σ) :
    (∃ lines, Steps (LStep h acts) s lines s') ↔
      Reach (fun t t' => ∃ l, (handle h (acts l)).toTransition t t') s s' := by
  constructor
  · rintro ⟨lines, hs⟩
    induction hs with
    | refl u => exact Reach.refl _
    | step h₁ _ ih =>
      obtain ⟨a, ha⟩ := h₁
      exact Reach.step ⟨_, a, run_of_runL ha⟩ ih
  · intro hr
    induction hr with
    | refl s => exact ⟨[], Steps.refl _⟩
    | step h₁ _ ih =>
      obtain ⟨l, a, ha⟩ := h₁
      obtain ⟨tr, htr⟩ := (run_handle h _ _ _).1 ha
      obtain ⟨lines, hs⟩ := ih
      exact ⟨(l, tr) :: lines, Steps.step ⟨a, htr⟩ hs⟩

theorem steps_mono {Lab : Type} {h₁ h₂ : Handler E σ ε} (hw : Within h₁ h₂)
    (acts : Lab → Prog E σ ε α) {s s' : σ} {lines : List (Lab × List (Event E))}
    (hs : Steps (LStep h₁ acts) s lines s') : Steps (LStep h₂ acts) s lines s' := by
  induction hs with
  | refl s => exact Steps.refl s
  | step h₁ _ ih =>
    obtain ⟨a, ha⟩ := h₁
    exact Steps.step ⟨a, runL_mono hw ha trivial⟩ ih

end Prog

end Composed
