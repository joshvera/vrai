import Discipline.BridgeConservative

/-!
# Wrong interpreters against the IR statement

`Discipline.BridgeConservative` states conservativity of an interpreter against the IR
(`IRConservative`). This file has the interpreters that are wrong and what the statement says
of each on every IR model; the refutations on a corpus action are in
`Discipline.BridgeTokenRing`. The summary is in the header of `Discipline.BridgeConservative`.

* `handleA2`: every workload step (`Prog.act`) runs twice. Wrong (`handleA2_wrong`); passes
  (`handleA2_irConservative`), because a translated term is over the workload state `Unit`
  (`handleA2_unit`).
* `handleJunk` (of `Examples/ConservativeMutants.lean`): passes
  (`handleJunk_irConservative`), because it has a failing run exactly where `handle` has one
  and the IR's failing run carries no handler state.
* `handleSpurious`: a failing run added to every program. It meets the outcomes clause
  (`handleSpurious_outcomes`) and fails the failures clause wherever the IR action cannot fail
  (`handleSpurious_refuted_at`).
-/

namespace Discipline

open SpockIR
open Composed
open Composed.Prog (inWorld handle)
open Composed.Source (trans worldH)
open Composed.Examples.ConservativeMutants (handleJunk)

/-! ## A workload step run twice -/

/-- `handle`, except that a workload step runs twice, the first result dropped. -/
def handleA2 {E : Type → Type} {σ ε : Type} (h : Handler E σ ε) :
    {α : Type} → Prog E σ ε α → Act σ ε α
  | _, .act x => Act.bind x fun _ => x
  | _, .op c => h _ c
  | _, .bind x f => Act.bind (handleA2 h x) (fun a => handleA2 h (f a))
  | _, .loop k a => Act.loop (fun a => handle h (k a)) a

/-- **It is wrong**: one increment, handled, adds two. -/
theorem handleA2_wrong (h : Handler (fun _ => Empty) Nat Empty) :
    (handleA2 h (.act (Act.modify (· + 1)) : Prog (fun _ => Empty) Nat Empty Unit)).Run 0
      (.ok () 2) :=
  Act.Run.bindOk (Act.run_det.2 rfl) (Act.run_det.2 rfl)

/-- A good step over no state, in a world, leaves the world. -/
theorem zoom_unit_state {ε τ α : Type} (y : Act Unit ε α) (w : Unit × τ) {a : α} {s' : Unit × τ}
    (h : (Act.zoom (Lens.fst Unit τ) y).Run w (.ok a s')) : s' = w := by
  obtain ⟨o, -, he⟩ := (Act.run_zoom _ _ _ _).1 h
  obtain ⟨⟨⟩, t⟩ := w
  cases o with
  | ok b u => cases he; rfl
  | err e u => cases he

/-- Over no workload state, running a workload step twice is running it once. -/
theorem handleA2_unit {E : Type → Type} {ε τ : Type} (h : Handler E (Unit × τ) ε) :
    ∀ {α : Type} (x : Prog E Unit ε α) (w : Unit × τ) (O : Out (Unit × τ) ε α),
      (handleA2 h (inWorld τ x)).Run w O ↔ (handle h (inWorld τ x)).Run w O
  | _, .act y, w, O => by
    show (Act.bind (Act.zoom _ y) fun _ => Act.zoom _ y).Run w O ↔ (Act.zoom _ y).Run w O
    rw [Act.run_bind]
    constructor
    · rintro (⟨a, s', h₁, h₂⟩ | ⟨e, s', h₁, rfl⟩)
      · cases zoom_unit_state y w h₁
        exact h₂
      · exact h₁
    · intro hr
      cases O with
      | ok a s' =>
        cases zoom_unit_state y w hr
        exact Or.inl ⟨a, _, hr, hr⟩
      | err e s' => exact Or.inr ⟨e, s', hr, rfl⟩
  | _, .op c, w, O => Iff.rfl
  | _, .bind x f, w, O => by
    show (Act.bind (handleA2 h (inWorld τ x)) fun a => handleA2 h (inWorld τ (f a))).Run w O ↔
      (Act.bind (handle h (inWorld τ x)) fun a => handle h (inWorld τ (f a))).Run w O
    simp only [Act.run_bind, handleA2_unit h x, handleA2_unit h (f _)]
  | _, .loop k a, w, O => Iff.rfl

variable {L : Layout} {c : Ctx} {fuel : Nat}

/-- **The act-twice mutant passes the statement against the IR**, on every IR model. -/
theorem handleA2_irConservative (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel)) :
    IRConservative L c fuel (handleA2 (worldH Unit (hd (L.den c fuel)))) := by
  intro l t s t₀ ht hl hs
  simp only [irTerm, handleA2_unit]
  exact irConservative_handle hc hp l t s t₀ ht hl hs

/-! ## The state a failure leaves -/

/-- **`handleJunk` passes the statement against the IR**, both clauses: its good runs are
`handle`'s, and it fails exactly where `handle` does; the state it leaves on failure is not
something the IR denotation has. -/
theorem handleJunk_irConservative (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel))
    (g : Unit × Val → Unit × Val) :
    IRConservative L c fuel (handleJunk g (worldH Unit (hd (L.den c fuel)))) := by
  intro l t s t₀ ht hl hs
  obtain ⟨hok, herr⟩ := irConservative_handle hc hp l t s t₀ ht hl hs
  refine ⟨fun hsafe s' => (hok hsafe s').trans ⟨?_, ?_⟩, fun e w' hr => ?_⟩
  · rintro ⟨d, t', hr, rfl⟩
    exact ⟨d, t', Act.Run.step (Or.inl ⟨_, _, hr, rfl⟩), rfl⟩
  · rintro ⟨d, t', hr, rfl⟩
    rcases Act.run_step.1 hr with ⟨a, w, hx, he⟩ | ⟨e, w, hx, he⟩
    · cases he; exact ⟨_, _, hx, rfl⟩
    · cases he
  · rcases Act.run_step.1 hr with ⟨a, w, hx, he⟩ | ⟨e', w, hx, he⟩
    · cases he
    · exact herr e' w hx

/-! ## A failure the model does not have -/

/-- The runs of `x`, and from every state a failing run with `e₀`. -/
def orFail {σ ε α : Type} (e₀ : ε) (x : Act σ ε α) : Act σ ε α :=
  .step fun s => .pred fun o => x.Run s o ∨ o = .err e₀ s

/-- `handle`, with a failing run added. -/
def handleSpurious {E : Type → Type} {σ ε α : Type} (e₀ : ε) (h : Handler E σ ε)
    (x : Prog E σ ε α) : Act σ ε α :=
  orFail e₀ (handle h x)

/-- **`handleSpurious` meets the outcomes clause**: its good runs are `handle`'s. -/
theorem handleSpurious_outcomes (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel)) (e₀ : Err)
    {l : Label} {t : Translated} {s t₀ : Val} (ht : translate L l.1 = .ok t)
    (hl : labelB L l = true) (hs : carrierL L.cf s = some t₀) (hsafe : ¬ IRErrs c fuel l s)
    (s' : Val) :
    IRStep c fuel l s s' ↔ ∃ d t',
      (handleSpurious e₀ (worldH Unit (hd (L.den c fuel))) (irTerm L c fuel l t s)).Run ((), t₀)
        (.ok d ((), t')) ∧ s' = plugL L.cf d t' := by
  refine ((irConservative_handle hc hp l t s t₀ ht hl hs).1 hsafe s').trans ⟨?_, ?_⟩
  · rintro ⟨d, t', hr, rfl⟩
    exact ⟨d, t', Act.Run.step (Or.inl hr), rfl⟩
  · rintro ⟨d, t', hr, rfl⟩
    rcases Act.run_step.1 hr with hx | he
    · exact ⟨_, _, hx, rfl⟩
    · cases he

/-- **`handleSpurious` fails the failures clause** at any accepted label and state with a
carrier from which the IR action has no failing run. -/
theorem handleSpurious_refuted_at (e₀ : Err) {l : Label} {t : Translated} {s t₀ : Val}
    (ht : translate L l.1 = .ok t) (hl : labelB L l = true) (hs : carrierL L.cf s = some t₀)
    (hsafe : ¬ IRErrs c fuel l s) :
    ¬ IRConservative L c fuel (handleSpurious e₀ (worldH Unit (hd (L.den c fuel)))) :=
  fun h => hsafe ((h l t s t₀ ht hl hs).2 e₀ ((), t₀) (Act.Run.step (Or.inr rfl)))

end Discipline
