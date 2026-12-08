import Composed.Act

/-!
# User-defined effects on the loop core

A user effect is a signature `E : Type → Type`, one constructor per operation (`Net.send`,
`Net.recv`). A program `Prog E σ ε α` has the shape of the step layer's `Act` (atomic steps,
`bind`, `loop`) plus one constructor, `op`, that performs an operation of `E`. This is Velvet's
`FreerMonad (EffSum (BaseEff (Act σ ε)) E)` with its `iter` (`Velvet/Core/FreerMonad` at
ce0dc5c), over the loop core's `Act`.

An effect has two independent meanings, as in Velvet:

* a **specification** `OpSpec`: a predicate transformer per operation, which proofs use
  (Velvet's `WP (E β) β Pred EPred`);
* any number of **handlers** `Handler`: an `Act` program per operation, which the checker runs
  (Velvet's `HasInterpreter E m`). A model's handler, another model's handler and (outside Lean)
  a driver are handlers of the same signature.

The one obligation that ties them is `Refines h sp` (Velvet's `LawfulEffWP`), and this file
proves:

* `soundness`: a partial-correctness property proved against the specification holds under
  every refining handler; loops use the invariant rule, as Velvet's `iter` does.
* `wlp_specOf`: a handler-defined specification needs no proof and is exact.
* `run_handle`: the runs of the handled program are exactly the runs of `RunL`, which logs every
  operation with its result (`Event`, an error result included). A log is what a driver performs
  and a trace records.
* `refines_specOf_iff`, `runL_mono`: a contract can be another handler; outcome inclusion
  (`Within`) is refinement, and carries to logs.
* `runL_monoOn`: inclusion checked only at **call sites** (`CallAt`), the mid-action states where
  operations run, is enough.
* `runL_ok_covers`: coverage (`Covers`) transfers good runs, so enabledness and deadlock freedom.
  `Refines` alone is safety only (`stuck_refines`).
* `steps_iff`, `steps_mono`: logged behaviours of a labelled family of actions, one log line per
  step, are the reachability of the handled system.
* `runL_frame`: a program whose own steps keep a quantity, under a handler whose operations keep
  it, keeps it.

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

/-- A specification gives every operation a demonic predicate transformer: `sp β c Q Er s` is a
precondition for `c`, run from `s`, to end in `Q` or fail in `Er` (partial correctness). -/
abbrev OpSpec (E : Type → Type) (σ ε : Type) : Type 1 :=
  (β : Type) → E β → (β → σ → Prop) → (ε → σ → Prop) → σ → Prop

/-- One performed operation and its result, an error included. -/
structure Event (E : Type → Type) (ε : Type) : Type 1 where
  {β : Type}
  op : E β
  res : Except ε β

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
  | _, .op c, Q, Er, s => sp _ c Q Er s
  | _, .bind x f, Q, Er, s => wlp sp x (fun a s' => wlp sp (f a) Q Er s') Er s
  | _, .loop k a, Q, Er, s =>
      ∃ I : _ → σ → Prop, I a s ∧ ∀ a' s', I a' s' → wlp sp (k a') (Act.sumPost I Q) Er s'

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
  | op c => intro Q Er s hw; exact hr _ c Q Er s hw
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
  | op c => intro Q Er s; exact Iff.rfl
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
results, in order, and ends in `o`. A failing operation is logged with its error. -/
inductive RunL (h : Handler E σ ε) : {α : Type} → Prog E σ ε α → σ → List (Event E ε) →
    Out σ ε α → Prop where
  | act {α : Type} {x : Act σ ε α} {s : σ} {o : Out σ ε α} (hx : x.Run s o) :
      RunL h (.act x) s [] o
  | op {α : Type} {c : E α} {s : σ} {o : Out σ ε α} (hc : (h α c).Run s o) :
      RunL h (.op c) s [⟨c, o.toExcept⟩] o
  | bindOk {α β : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s s' : σ} {a : α}
      {tr₁ tr₂ : List (Event E ε)} {o : Out σ ε β}
      (hx : RunL h x s tr₁ (.ok a s')) (hf : RunL h (f a) s' tr₂ o) :
      RunL h (.bind x f) s (tr₁ ++ tr₂) o
  | bindErr {α β : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s s' : σ} {e : ε}
      {tr : List (Event E ε)} (hx : RunL h x s tr (.err e s')) :
      RunL h (.bind x f) s tr (.err e s')
  | loop {α β : Type} {k : α → Prog E σ ε (α ⊕ β)} {a : α} {s : σ} {tr : List (Event E ε)}
      {o : Out σ ε β} (hl : RunL h (.bind (k a) (again k)) s tr o) :
      RunL h (.loop k a) s tr o

theorem run_of_runL {h : Handler E σ ε} {α : Type} {x : Prog E σ ε α} {s : σ}
    {tr : List (Event E ε)} {o : Out σ ε α} (hr : RunL h x s tr o) : (handle h x).Run s o := by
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

theorem runL_mono {h₁ h₂ : Handler E σ ε} (hw : Within h₁ h₂) {x : Prog E σ ε α} {s : σ}
    {tr : List (Event E ε)} {o : Out σ ε α} (hr : RunL h₁ x s tr o) : RunL h₂ x s tr o := by
  induction hr with
  | act hx => exact .act hx
  | op hc => exact .op (hw _ _ _ _ hc)
  | bindOk _ _ ih₁ ih₂ => exact .bindOk ih₁ ih₂
  | bindErr _ ih => exact .bindErr ih
  | loop _ ih => exact .loop ih

/-- `CallAt h x s t`: some run of `x` from `s` under `h` performs an operation in state `t`. -/
inductive CallAt (h : Handler E σ ε) : {α : Type} → Prog E σ ε α → σ → σ → Prop where
  | op {α : Type} {c : E α} {s : σ} : CallAt h (.op c) s s
  | bindL {α β : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s t : σ}
      (hx : CallAt h x s t) : CallAt h (.bind x f) s t
  | bindR {α β : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s s' t : σ} {a : α}
      {tr : List (Event E ε)} (hx : RunL h x s tr (.ok a s')) (hf : CallAt h (f a) s' t) :
      CallAt h (.bind x f) s t
  | loop {α β : Type} {k : α → Prog E σ ε (α ⊕ β)} {a : α} {s t : σ}
      (hl : CallAt h (.bind (k a) (again k)) s t) : CallAt h (.loop k a) s t

/-- Outcome inclusion in states that satisfy `I`. -/
def WithinOn (I : σ → Prop) (h₁ h₂ : Handler E σ ε) : Prop :=
  ∀ (β : Type) (c : E β) (s : σ) (o : Out σ ε β), I s → (h₁ β c).Run s o → (h₂ β c).Run s o

/-- **Inclusion at the call sites reached under the specification handler is enough.** The first
deviation of `h₁` would happen at a call site both reach. Reachable model states are not enough:
an action can write a state and call an operation in it. -/
theorem runL_monoOn {I : σ → Prop} {h₁ h₂ : Handler E σ ε} (hw : WithinOn I h₁ h₂)
    {x : Prog E σ ε α} {s : σ} {tr : List (Event E ε)} {o : Out σ ε α}
    (hr : RunL h₁ x s tr o) (hc : ∀ t, CallAt h₂ x s t → I t) : RunL h₂ x s tr o := by
  induction hr with
  | act hx => exact .act hx
  | op hx => exact .op (hw _ _ _ _ (hc _ .op) hx)
  | bindOk _ _ ih₁ ih₂ =>
    have h₁' := ih₁ fun t ht => hc t (.bindL ht)
    exact .bindOk h₁' (ih₂ fun t ht => hc t (.bindR h₁' ht))
  | bindErr _ ih => exact .bindErr (ih fun t ht => hc t (.bindL ht))
  | loop _ ih => exact .loop (ih fun t ht => hc t (.loop ht))

/-- `h₁` keeps every good outcome of `h₂`. -/
def Covers (h₁ h₂ : Handler E σ ε) : Prop :=
  ∀ (β : Type) (c : E β) (s : σ) (b : β) (s' : σ),
    (h₂ β c).Run s (.ok b s') → (h₁ β c).Run s (.ok b s')

/-- **Coverage transfers good runs**, so the handled transition relation, enabledness and
deadlock freedom. -/
theorem runL_ok_covers {h₁ h₂ : Handler E σ ε} (hc : Covers h₁ h₂) {x : Prog E σ ε α} {s : σ}
    {tr : List (Event E ε)} {o : Out σ ε α} (hr : RunL h₂ x s tr o) (hok : o.IsOk) :
    RunL h₁ x s tr o := by
  induction hr with
  | act hx => exact .act hx
  | @op _ c s o hx =>
    cases o with
    | ok b s' => exact .op (hc _ c s b s' hx)
    | err e s' => exact hok.elim
  | bindOk _ _ ih₁ ih₂ => exact .bindOk (ih₁ trivial) (ih₂ hok)
  | bindErr _ _ => exact hok.elim
  | loop _ ih => exact .loop (ih hok)

theorem toTransition_covers {h₁ h₂ : Handler E σ ε} (hc : Covers h₁ h₂) (x : Prog E σ ε α)
    {s s' : σ} : (handle h₂ x).toTransition s s' → (handle h₁ x).toTransition s s' := by
  rintro ⟨a, ha⟩
  obtain ⟨tr, htr⟩ := (run_handle h₂ x s _).1 ha
  exact ⟨a, (run_handle h₁ x s _).2 ⟨tr, runL_ok_covers hc htr trivial⟩⟩

/-! ## Logged behaviours of a labelled system -/

/-- One logged line: action `l` of the family `acts` ran from `s`, performed `tr`, and ended well
in `s'` (an RFD0008 line: the action, its operations, the state after). -/
def LStep {Lab : Type} (h : Handler E σ ε) (acts : Lab → Prog E σ ε α) (s : σ)
    (line : Lab × List (Event E ε)) (s' : σ) : Prop :=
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
    (acts : Lab → Prog E σ ε α) {s s' : σ} {lines : List (Lab × List (Event E ε))}
    (hs : Steps (LStep h₁ acts) s lines s') : Steps (LStep h₂ acts) s lines s' := by
  induction hs with
  | refl s => exact Steps.refl s
  | step h₁ _ ih =>
    obtain ⟨a, ha⟩ := h₁
    exact Steps.step ⟨a, runL_mono hw ha⟩ ih

/-! ## Frames for whole programs -/

/-- Every step-layer part of `x` keeps `f`. -/
def Keeps {ρ : Type} (f : σ → ρ) : {α : Type} → Prog E σ ε α → Prop
  | _, .act x => ∀ s o, x.Run s o → f o.state = f s
  | _, .op _ => True
  | _, .bind x g => Keeps f x ∧ ∀ a, Keeps f (g a)
  | _, .loop k _ => ∀ a, Keeps f (k a)

/-- **The frame rule for handled programs.** If the program's own steps keep `f` and every
operation of the handler keeps it, every run keeps it. -/
theorem runL_frame {ρ : Type} {h : Handler E σ ε} (f : σ → ρ)
    (hh : ∀ β (c : E β) s o, (h β c).Run s o → f o.state = f s)
    {x : Prog E σ ε α} {s : σ} {tr : List (Event E ε)} {o : Out σ ε α}
    (hr : RunL h x s tr o) (hk : Keeps f x) : f o.state = f s := by
  induction hr with
  | act hx => exact hk _ _ hx
  | op hc => exact hh _ _ _ _ hc
  | bindOk _ _ ih₁ ih₂ =>
    have h1 := ih₁ hk.1
    rw [ih₂ (hk.2 _)]
    exact h1
  | bindErr _ ih => exact ih hk.1
  | @loop _ _ k a _ _ _ _ ih =>
    refine ih ⟨hk a, ?_⟩
    intro r
    cases r with
    | inl a' => exact hk
    | inr b => intro s o ho; rw [Act.run_pure] at ho; subst ho; rfl

end Prog

end Composed
