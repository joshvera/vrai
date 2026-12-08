import Composed.Act

/-!
# User-defined effects: signatures, specifications and handlers

A user effect is a signature `E : Type → Type`, one constructor per operation (`Net.send`,
`Net.recv`). A program `Prog E σ ε α` calls the base step layer (`Act σ ε`) and the operations
of `E`. This is Velvet's `FreerMonad (EffSum (BaseEff m) E)` with `m = Act σ ε`
(`Velvet/Core/FreerMonad/{Defs,Effects}.lean` at ce0dc5c), without `iter`: Spock's actions are
loop-free step trees, and loops stay in the base layer.

An effect has two independent meanings, as in Velvet:

* a **specification** `OpSpec`: a predicate transformer per operation, which proofs use
  (Velvet's `WP (E β) β Pred EPred`);
* any number of **handlers** `Handler`: an `Act` program per operation, which the checker runs
  (Velvet's `HasInterpreter E m`). A model's handler, a different model's handler, and (outside
  Lean) a driver are all handlers of the same signature.

The one obligation that ties them is `Refines h sp` (Velvet's `LawfulEffWP`): the handler's
weakest precondition is weaker than the specification's. Then:

* `soundness`: a property proved once against the specification holds of the program under
  every refining handler (`triple_handle`);
* `wp_specOf`: an effect whose specification is its handler (`specOf`) needs no proof at all,
  and its specification is exact, not just sound: this is the case of a handler written in
  Spock;
* `run_handle`: every run of the handled program is a run of the program that performs a list
  of operations with their results (`Event`s), and conversely. That list is what a driver
  performs and what a log records, so it is the unit of trace validation.

`handle` is a monad morphism (`handle_bind`), so programs compose before or after handling.
-/

namespace Composed

/-- Sequencing in the base layer is associative. -/
theorem Act.bind_assoc' {σ ε α β γ : Type} (x : Act σ ε α) (f : α → Act σ ε β)
    (g : β → Act σ ε γ) :
    Act.bind (Act.bind x f) g = Act.bind x (fun a => Act.bind (f a) g) := by
  induction x with
  | pure a => rfl
  | get k ih => simp only [Act.bind, ih]
  | set s k ih => simp only [Act.bind, ih]
  | fail e => rfl
  | choose xs k ih => simp only [Act.bind, ih]

/-- A program over the base step layer and the operations of the signature `E`. -/
inductive Prog (E : Type → Type) (σ ε α : Type) : Type 1 where
  /-- Return `a`. -/
  | ret (a : α) : Prog E σ ε α
  /-- Run a base-layer program, then continue with its result. -/
  | base {β : Type} (x : Act σ ε β) (k : β → Prog E σ ε α) : Prog E σ ε α
  /-- Perform an operation of `E`, then continue with its result. -/
  | op {β : Type} (c : E β) (k : β → Prog E σ ε α) : Prog E σ ε α

/-- A handler gives every operation a meaning as a base-layer program. -/
abbrev Handler (E : Type → Type) (σ ε : Type) : Type 1 := ∀ {β : Type}, E β → Act σ ε β

/-- A specification gives every operation a demonic predicate transformer: `sp c Q Er s` is
the precondition for `c`, run from `s`, to end in `Q` or fail in `Er`. -/
abbrev OpSpec (E : Type → Type) (σ ε : Type) : Type 1 :=
  ∀ {β : Type}, E β → (β → σ → Prop) → (ε → σ → Prop) → σ → Prop

/-- One performed operation and its result. -/
structure Event (E : Type → Type) : Type 1 where
  {β : Type}
  op : E β
  res : β

namespace Prog

variable {E : Type → Type} {σ ε α β γ : Type}

/-- Sequential composition. -/
def bind : Prog E σ ε α → (α → Prog E σ ε β) → Prog E σ ε β
  | .ret a, f => f a
  | .base x k, f => .base x (fun b => bind (k b) f)
  | .op c k, f => .op c (fun b => bind (k b) f)

instance : Monad (Prog E σ ε) where
  pure := .ret
  bind := bind

/-- Embed a base-layer program. -/
def lift (x : Act σ ε α) : Prog E σ ε α := .base x .ret

/-- Perform one operation. -/
def perform (c : E α) : Prog E σ ε α := .op c .ret

/-- Run a program with a handler: replace every operation with its meaning (Velvet's
`FreerMonad.interp`). -/
def handle (h : Handler E σ ε) : Prog E σ ε α → Act σ ε α
  | .ret a => .pure a
  | .base x k => Act.bind x (fun b => handle h (k b))
  | .op c k => Act.bind (h c) (fun b => handle h (k b))

/-- Handling is a monad morphism. -/
theorem handle_bind (h : Handler E σ ε) (x : Prog E σ ε α) (f : α → Prog E σ ε β) :
    handle h (bind x f) = Act.bind (handle h x) (fun a => handle h (f a)) := by
  induction x with
  | ret a => rfl
  | base x k ih => simp only [bind, handle, Act.bind_assoc', ih]
  | op c k ih => simp only [bind, handle, Act.bind_assoc', ih]

/-! ## Specifications -/

/-- The demonic weakest precondition of a program, reading each operation by `sp`. -/
def wp (sp : OpSpec E σ ε) : Prog E σ ε α → (α → σ → Prop) → (ε → σ → Prop) → σ → Prop
  | .ret a, Q, _, s => Q a s
  | .base x k, Q, Er, s => x.wp (fun b s' => wp sp (k b) Q Er s') Er s
  | .op c k, Q, Er, s => sp c (fun b s' => wp sp (k b) Q Er s') Er s

/-- A Hoare triple against the specification. -/
def Triple (sp : OpSpec E σ ε) (P : σ → Prop) (x : Prog E σ ε α) (Q : α → σ → Prop)
    (Er : ε → σ → Prop) : Prop :=
  ∀ s, P s → wp sp x Q Er s

/-- **The per-effect obligation** (Velvet's `LawfulEffWP`): the handler establishes whatever
the specification promises. -/
def Refines (h : Handler E σ ε) (sp : OpSpec E σ ε) : Prop :=
  ∀ {β : Type} (c : E β) (Q : β → σ → Prop) (Er : ε → σ → Prop) (s : σ),
    sp c Q Er s → (h c).wp Q Er s

/-- **Soundness** (Velvet's `FreerMonad.soundness`): under a refining handler, the program's
specification-level precondition implies the handled program's. -/
theorem soundness {h : Handler E σ ε} {sp : OpSpec E σ ε} (hr : Refines h sp)
    (x : Prog E σ ε α) (Q : α → σ → Prop) (Er : ε → σ → Prop) (s : σ) :
    wp sp x Q Er s → (handle h x).wp Q Er s := by
  induction x generalizing s with
  | ret a => intro hq; simpa only [wp, handle, Act.wp_pure] using hq
  | base x k ih =>
    intro hw
    simp only [handle, Act.wp_bind]
    exact Act.wp_mono (fun b t hb => ih b t hb) (fun _ _ he => he) hw
  | op c k ih =>
    intro hw
    simp only [handle, Act.wp_bind]
    exact Act.wp_mono (fun b t hb => ih b t hb) (fun _ _ he => he) (hr c _ _ _ hw)

/-- A triple proved once against the specification holds under every refining handler. -/
theorem triple_handle {h : Handler E σ ε} {sp : OpSpec E σ ε} (hr : Refines h sp)
    {P : σ → Prop} {x : Prog E σ ε α} {Q : α → σ → Prop} {Er : ε → σ → Prop}
    (ht : Triple sp P x Q Er) : Act.Triple P (handle h x) Q Er :=
  fun s hP => soundness hr x Q Er s (ht s hP)

/-! ## Effects defined by their handler -/

/-- The specification a handler defines: each operation means what its handler does. -/
def specOf (h : Handler E σ ε) : OpSpec E σ ε := fun c Q Er s => (h c).wp Q Er s

/-- A handler refines the specification it defines: no proof obligation. -/
theorem refines_specOf (h : Handler E σ ε) : Refines h (specOf h) :=
  fun _ _ _ _ hs => hs

/-- ... and that specification is exact, not just sound. -/
theorem wp_specOf (h : Handler E σ ε) (x : Prog E σ ε α) (Q : α → σ → Prop)
    (Er : ε → σ → Prop) (s : σ) : wp (specOf h) x Q Er s ↔ (handle h x).wp Q Er s := by
  induction x generalizing s with
  | ret a => simp only [wp, handle, Act.wp_pure]
  | base x k ih =>
    simp only [wp, handle, Act.wp_bind]
    exact ⟨Act.wp_mono (fun b t hb => (ih b t).1 hb) (fun _ _ he => he),
      Act.wp_mono (fun b t hb => (ih b t).2 hb) (fun _ _ he => he)⟩
  | op c k ih =>
    simp only [wp, specOf, handle, Act.wp_bind]
    exact ⟨Act.wp_mono (fun b t hb => (ih b t).1 hb) (fun _ _ he => he),
      Act.wp_mono (fun b t hb => (ih b t).2 hb) (fun _ _ he => he)⟩

/-! ## Runs as lists of operations: the driver and trace boundary -/

/-- `RunL h x s tr o`: a run of `x` from `s` under `h` performs the operations `tr`, with their
results, in order, and ends in `o`. An operation whose handler fails ends the run unlogged. -/
def RunL (h : Handler E σ ε) : Prog E σ ε α → σ → List (Event E) → Out σ ε α → Prop
  | .ret a, s, tr, o => tr = [] ∧ o = .ok a s
  | .base x k, s, tr, o =>
      (∃ b s', x.Run s (.ok b s') ∧ RunL h (k b) s' tr o) ∨
      (∃ e s', x.Run s (.err e s') ∧ tr = [] ∧ o = .err e s')
  | .op c k, s, tr, o =>
      (∃ b s' tr', (h c).Run s (.ok b s') ∧ tr = ⟨c, b⟩ :: tr' ∧ RunL h (k b) s' tr' o) ∨
      (∃ e s', (h c).Run s (.err e s') ∧ tr = [] ∧ o = .err e s')

/-- **The handled program's runs are exactly the runs that perform some list of operations.**
So the checker, which enumerates the handled program, and trace validation, which matches a
logged list of operations, read the same runs. -/
theorem run_handle (h : Handler E σ ε) (x : Prog E σ ε α) (s : σ) (o : Out σ ε α) :
    (handle h x).Run s o ↔ ∃ tr, RunL h x s tr o := by
  induction x generalizing s with
  | ret a =>
    simp only [handle, Act.run_pure, RunL]
    exact ⟨fun h => ⟨[], rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  | base x k ih =>
    simp only [handle, RunL]
    rw [Act.run_bind]
    constructor
    · rintro (⟨a, s', hx, hk⟩ | ⟨e, s', hx, rfl⟩)
      · obtain ⟨tr, htr⟩ := (ih a s').1 hk
        exact ⟨tr, Or.inl ⟨a, s', hx, htr⟩⟩
      · exact ⟨[], Or.inr ⟨e, s', hx, rfl, rfl⟩⟩
    · rintro ⟨tr, (⟨a, s', hx, htr⟩ | ⟨e, s', hx, -, rfl⟩)⟩
      · exact Or.inl ⟨a, s', hx, (ih a s').2 ⟨tr, htr⟩⟩
      · exact Or.inr ⟨e, s', hx, rfl⟩
  | op c k ih =>
    simp only [handle, RunL]
    rw [Act.run_bind]
    constructor
    · rintro (⟨a, s', hx, hk⟩ | ⟨e, s', hx, rfl⟩)
      · obtain ⟨tr, htr⟩ := (ih a s').1 hk
        exact ⟨⟨c, a⟩ :: tr, Or.inl ⟨a, s', tr, hx, rfl, htr⟩⟩
      · exact ⟨[], Or.inr ⟨e, s', hx, rfl, rfl⟩⟩
    · rintro ⟨_, (⟨a, s', tr, hx, -, htr⟩ | ⟨e, s', hx, -, rfl⟩)⟩
      · exact Or.inl ⟨a, s', hx, (ih a s').2 ⟨tr, htr⟩⟩
      · exact Or.inr ⟨e, s', hx, rfl⟩

/-- The transition relation the temporal layer sees, read through the operations. -/
theorem toTransition_handle (h : Handler E σ ε) (x : Prog E σ ε α) (s s' : σ) :
    (handle h x).toTransition s s' ↔ ∃ a tr, RunL h x s tr (.ok a s') := by
  simp only [Act.toTransition, run_handle]

end Prog

end Composed
