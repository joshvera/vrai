import Composed.Effects

/-!
# User effects: the angelic side, logs, invariants, enabledness and frames

The theorems `docs/user-effects.md` lists as missing after rev 2:

* **Angelic reading.** `Prog.wpA` with a per-operation angelic specification, exact for
  handler-defined specifications (`wpA_specAOf`), and the angelic precondition of a handled
  program read through its logs (`wpA_handle`).
* **Log enumeration and validation.** `enumL` lists every (log, outcome) pair of a program
  under a handler (`mem_enumL`). `stepL` lists the end states of one log line, counting only runs
  that end well, so a log cut short by a failure is rejected (`mem_stepL`); `checkSteps` folds a
  frontier over a multi-line log, one line per step (`mem_checkSteps`). Events compare by an
  `eqE` the effect supplies (`logEq_iff`). `countHeads_log` runs the validator on a two-line log
  by kernel evaluation and reads off its meaning.
* **Composition of logs.** `runL_bind` splits a log at a `bind`; `Steps` chains logged steps
  and `steps_iff` ties them to the handled transition relation; `steps_mono` carries
  `runL_mono` to whole behaviours.
* **Invariant-relative refinement.** `RefinesOn I h sp` asks the obligation only where `I`
  holds; it is `Refines` of a restricted specification (`refinesOn_iff`), so `soundness` applies
  unchanged, with `I` to be shown at every operation inside `wp (restrict I sp)`. For
  handler-defined specifications it is outcome inclusion on `I` (`refinesOn_specOf_iff`). `I`
  must cover **call sites**, the mid-action states where operations run, not just reachable
  model states (`CallsIn`); then `runL_monoOn` and `steps_monoOn` carry it to logs.
* **Enabledness.** `Covers h₁ h₂` (every good outcome of `h₂` is one of `h₁`) transfers good
  logged runs and so the transition relation (`runL_ok_covers`, `toTransition_covers`):
  enabledness and deadlock freedom. Per-operation liveness (`Live`) does not, even with
  `Within` (`live_within_not_enough`): a handler can pick an outcome whose continuation is
  disabled. `Within` both ways gives equal logs (`runL_congr`).
* **Frames.** A handler written over its own state `τ` runs inside the model's state through a
  lawful lens (`zoom`); `run_zoom` says a zoomed run is a run on the focus with the rest of the
  state untouched, `wp_zoom` computes its precondition, and `zoom_frame` is the frame rule for
  one operation. `within_at` and `covers_at` move outcome inclusion and coverage from the
  handler's own state to the model's, so contracts stated over `τ` constrain the model.
-/

namespace Composed

theorem Act.wpA_mono' {σ ε β : Type} {x : Act σ ε β} {Q Q' : β → σ → Prop} {Er Er' : ε → σ → Prop} {s : σ}
    (hQ : ∀ b t, Q b t → Q' b t) (hE : ∀ e t, Er e t → Er' e t) :
    x.wpA Q Er s → x.wpA Q' Er' s := by
  rintro ⟨o, ho, hp⟩
  refine ⟨o, ho, ?_⟩
  cases o with
  | ok b t => exact hQ b t hp
  | err e t => exact hE e t hp

namespace Prog

variable {E : Type → Type} {σ ε α β γ : Type}

/-! ## The angelic reading -/

/-- The angelic weakest precondition of a program, reading each operation by an angelic
specification `spA` (same type as `OpSpec`: `spA c Q Er s` when some run of `c` from `s` ends in
`Q` or fails in `Er`). -/
def wpA (spA : OpSpec E σ ε) : Prog E σ ε α → (α → σ → Prop) → (ε → σ → Prop) → σ → Prop
  | .ret a, Q, _, s => Q a s
  | .base x k, Q, Er, s => x.wpA (fun b s' => wpA spA (k b) Q Er s') Er s
  | .op c k, Q, Er, s => spA c (fun b s' => wpA spA (k b) Q Er s') Er s

/-- The angelic specification a handler defines. -/
def specAOf (h : Handler E σ ε) : OpSpec E σ ε := fun c Q Er s => (h c).wpA Q Er s

/-- **Exactness, angelic side.** A handler-defined angelic specification computes the angelic
precondition of the handled program. -/
theorem wpA_specAOf (h : Handler E σ ε) (x : Prog E σ ε α) (Q : α → σ → Prop)
    (Er : ε → σ → Prop) (s : σ) : wpA (specAOf h) x Q Er s ↔ (handle h x).wpA Q Er s := by
  induction x generalizing s with
  | ret a => simp only [wpA, handle, Act.wpA_pure]
  | base x k ih =>
    simp only [wpA, handle, Act.wpA_bind]
    exact ⟨Composed.Act.wpA_mono' (fun b t hb => (ih b t).1 hb) (fun _ _ he => he),
      Composed.Act.wpA_mono' (fun b t hb => (ih b t).2 hb) (fun _ _ he => he)⟩
  | op c k ih =>
    simp only [wpA, specAOf, handle, Act.wpA_bind]
    exact ⟨Composed.Act.wpA_mono' (fun b t hb => (ih b t).1 hb) (fun _ _ he => he),
      Composed.Act.wpA_mono' (fun b t hb => (ih b t).2 hb) (fun _ _ he => he)⟩

/-- The angelic precondition of a handled program is "some logged run ends well". -/
theorem wpA_handle (h : Handler E σ ε) (x : Prog E σ ε α) (Q : α → σ → Prop)
    (Er : ε → σ → Prop) (s : σ) :
    (handle h x).wpA Q Er s ↔ ∃ tr o, RunL h x s tr o ∧ o.post Q Er := by
  constructor
  · rintro ⟨o, ho, hp⟩
    obtain ⟨tr, htr⟩ := (run_handle h x s o).1 ho
    exact ⟨tr, o, htr, hp⟩
  · rintro ⟨tr, o, htr, hp⟩
    exact ⟨o, (run_handle h x s o).2 ⟨tr, htr⟩, hp⟩

/-! ## Enumerating logs -/

/-- Every (log, outcome) pair of `x` from `s` under `h`. -/
def enumL (h : Handler E σ ε) : Prog E σ ε α → σ → List (List (Event E) × Out σ ε α)
  | .ret a, s => [([], .ok a s)]
  | .base x k, s => (x.enum s).flatMap fun o =>
      match o with
      | .ok b s' => enumL h (k b) s'
      | .err e s' => [([], .err e s')]
  | .op c k, s => ((h c).enum s).flatMap fun o =>
      match o with
      | .ok b s' => (enumL h (k b) s').map fun p => (⟨c, b⟩ :: p.1, p.2)
      | .err e s' => [([], .err e s')]

/-- **The enumerator lists exactly the logged runs.** -/
theorem mem_enumL (h : Handler E σ ε) (x : Prog E σ ε α) (s : σ) (tr : List (Event E))
    (o : Out σ ε α) : (tr, o) ∈ enumL h x s ↔ RunL h x s tr o := by
  induction x generalizing s tr o with
  | ret a =>
    simp only [enumL, RunL, List.mem_singleton, Prod.mk.injEq]
  | base x k ih =>
    simp only [enumL, RunL, List.mem_flatMap, Act.mem_enum]
    constructor
    · rintro ⟨o', hx, hm⟩
      cases o' with
      | ok b s' => exact Or.inl ⟨b, s', hx, (ih b s' tr o).1 hm⟩
      | err e s' =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        exact Or.inr ⟨e, s', hx, hm.1, hm.2⟩
    · rintro (⟨b, s', hx, hk⟩ | ⟨e, s', hx, htr, ho⟩)
      · exact ⟨.ok b s', hx, (ih b s' tr o).2 hk⟩
      · refine ⟨.err e s', hx, ?_⟩
        simp only [List.mem_singleton, Prod.mk.injEq]
        exact ⟨htr, ho⟩
  | op c k ih =>
    simp only [enumL, RunL, List.mem_flatMap, Act.mem_enum]
    constructor
    · rintro ⟨o', hx, hm⟩
      cases o' with
      | ok b s' =>
        simp only [List.mem_map] at hm
        obtain ⟨⟨tr', o''⟩, hp, heq⟩ := hm
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact Or.inl ⟨b, s', tr', hx, rfl, (ih b s' tr' o'').1 hp⟩
      | err e s' =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        exact Or.inr ⟨e, s', hx, hm.1, hm.2⟩
    · rintro (⟨b, s', tr', hx, rfl, hk⟩ | ⟨e, s', hx, htr, ho⟩)
      · refine ⟨.ok b s', hx, ?_⟩
        simp only [List.mem_map]
        exact ⟨(tr', o), (ih b s' tr' o).2 hk, rfl⟩
      · refine ⟨.err e s', hx, ?_⟩
        simp only [List.mem_singleton, Prod.mk.injEq]
        exact ⟨htr, ho⟩

/-- Compare logs event by event, with an event comparison the effect supplies (operations
and results of different types are never equal, so `Event E` has no generic `DecidableEq`). -/
def logEq (eqE : Event E → Event E → Bool) : List (Event E) → List (Event E) → Bool
  | [], [] => true
  | a :: as, b :: bs => eqE a b && logEq eqE as bs
  | _, _ => false

theorem logEq_iff {eqE : Event E → Event E → Bool} (heq : ∀ a b, eqE a b = true ↔ a = b) :
    ∀ l₁ l₂, logEq eqE l₁ l₂ = true ↔ l₁ = l₂
  | [], [] => by simp [logEq]
  | [], _ :: _ => by simp [logEq]
  | _ :: _, [] => by simp [logEq]
  | a :: as, b :: bs => by simp [logEq, heq, logEq_iff heq as bs]

/-- The states a logged step can end in: runs of `x` from `s` that perform exactly `tr` and end
well. A run that fails is never a valid line, so a log cut short by a failure is rejected. -/
def stepL (h : Handler E σ ε) (eqE : Event E → Event E → Bool) (x : Prog E σ ε α) (s : σ)
    (tr : List (Event E)) : List σ :=
  (enumL h x s).filterMap fun p =>
    match p.2 with
    | .ok _ s' => if logEq eqE p.1 tr then some s' else none
    | .err _ _ => none

theorem mem_stepL (h : Handler E σ ε) {eqE : Event E → Event E → Bool}
    (heq : ∀ a b, eqE a b = true ↔ a = b) (x : Prog E σ ε α) (s : σ) (tr : List (Event E))
    (s' : σ) : s' ∈ stepL h eqE x s tr ↔ ∃ a, RunL h x s tr (.ok a s') := by
  simp only [stepL, List.mem_filterMap]
  constructor
  · rintro ⟨⟨tr', o⟩, hm, hs⟩
    cases o with
    | ok a s'' =>
      by_cases hl : logEq eqE tr' tr = true
      · simp only [hl, ite_true, Option.some.injEq] at hs
        subst hs
        rw [logEq_iff heq] at hl
        subst hl
        exact ⟨a, (mem_enumL h x s tr' _).1 hm⟩
      · simp [hl] at hs
    | err e s'' => simp at hs
  · rintro ⟨a, ha⟩
    refine ⟨(tr, .ok a s'), (mem_enumL h x s tr _).2 ha, ?_⟩
    simp [(logEq_iff heq tr tr).2 rfl]

/-! ## Composing logs -/

/-- **A log splits at a `bind`.** -/
theorem runL_bind (h : Handler E σ ε) (x : Prog E σ ε α) (f : α → Prog E σ ε β) (s : σ)
    (tr : List (Event E)) (o : Out σ ε β) :
    RunL h (bind x f) s tr o ↔
      (∃ a s' tr₁ tr₂, RunL h x s tr₁ (.ok a s') ∧ RunL h (f a) s' tr₂ o ∧ tr = tr₁ ++ tr₂) ∨
      (∃ e s', RunL h x s tr (.err e s') ∧ o = .err e s') := by
  induction x generalizing s tr with
  | ret a =>
    simp only [bind, RunL, Out.ok.injEq, reduceCtorEq]
    constructor
    · intro hf; exact Or.inl ⟨a, s, [], tr, ⟨rfl, rfl, rfl⟩, hf, rfl⟩
    · rintro (⟨a', s', tr₁, tr₂, ⟨rfl, rfl, rfl⟩, hf, rfl⟩ | ⟨e, s', ⟨-, hF⟩, -⟩)
      · exact hf
      · exact hF.elim
  | base x k ih =>
    simp only [bind, RunL]
    constructor
    · rintro (⟨b, s', hx, hk⟩ | ⟨e, s', hx, rfl, rfl⟩)
      · rcases (ih b s' tr).1 hk with ⟨a, s'', tr₁, tr₂, h1, h2, rfl⟩ | ⟨e, s'', h1, rfl⟩
        · exact Or.inl ⟨a, s'', tr₁, tr₂, Or.inl ⟨b, s', hx, h1⟩, h2, rfl⟩
        · exact Or.inr ⟨e, s'', Or.inl ⟨b, s', hx, h1⟩, rfl⟩
      · exact Or.inr ⟨e, s', Or.inr ⟨e, s', hx, rfl, rfl⟩, rfl⟩
    · rintro (⟨a, s'', tr₁, tr₂, (⟨b, s', hx, h1⟩ | ⟨e, s', hx, -, he⟩), h2, rfl⟩ |
          ⟨e, s'', (⟨b, s', hx, h1⟩ | ⟨e', s', hx, rfl, he⟩), rfl⟩)
      · exact Or.inl ⟨b, s', hx, (ih b s' _).2 (Or.inl ⟨a, s'', tr₁, tr₂, h1, h2, rfl⟩)⟩
      · cases he
      · exact Or.inl ⟨b, s', hx, (ih b s' _).2 (Or.inr ⟨e, s'', h1, rfl⟩)⟩
      · cases he; exact Or.inr ⟨_, _, hx, rfl, rfl⟩
  | op c k ih =>
    simp only [bind, RunL]
    constructor
    · rintro (⟨b, s', tr', hx, rfl, hk⟩ | ⟨e, s', hx, rfl, rfl⟩)
      · rcases (ih b s' tr').1 hk with ⟨a, s'', tr₁, tr₂, h1, h2, rfl⟩ | ⟨e, s'', h1, rfl⟩
        · exact Or.inl ⟨a, s'', ⟨c, b⟩ :: tr₁, tr₂, Or.inl ⟨b, s', tr₁, hx, rfl, h1⟩, h2, rfl⟩
        · exact Or.inr ⟨e, s'', Or.inl ⟨b, s', tr', hx, rfl, h1⟩, rfl⟩
      · exact Or.inr ⟨e, s', Or.inr ⟨e, s', hx, rfl, rfl⟩, rfl⟩
    · rintro (⟨a, s'', tr₁, tr₂, (⟨b, s', tr', hx, rfl, h1⟩ | ⟨e, s', hx, -, he⟩), h2, rfl⟩ |
          ⟨e, s'', (⟨b, s', tr', hx, rfl, h1⟩ | ⟨e', s', hx, rfl, he⟩), rfl⟩)
      · exact Or.inl ⟨b, s', tr' ++ tr₂, hx, rfl,
          (ih b s' _).2 (Or.inl ⟨a, s'', tr', tr₂, h1, h2, rfl⟩)⟩
      · cases he
      · exact Or.inl ⟨b, s', tr', hx, rfl, (ih b s' _).2 (Or.inr ⟨e, s'', h1, rfl⟩)⟩
      · cases he; exact Or.inr ⟨_, _, hx, rfl, rfl⟩

/-- One logged step: a run of `x` from `s` that performs `tr` and ends well in `s'`. -/
def LStep (h : Handler E σ ε) (x : Prog E σ ε α) (s : σ) (tr : List (Event E)) (s' : σ) : Prop :=
  ∃ a, RunL h x s tr (.ok a s')

/-- A behaviour of logged steps of `r`, one log segment per step (one RFD0008 line each). -/
inductive Steps.{u, v} {S : Type u} {L : Type v} (r : S → L → S → Prop) : S → List L → S → Prop
  | refl (s : S) : Steps r s [] s
  | step {s s₁ s' : S} {l : L} {ls : List L} (h₁ : r s l s₁) (h₂ : Steps r s₁ ls s') :
      Steps r s (l :: ls) s'

/-- Reflexive-transitive closure, to state reachability without a library. -/
inductive Reach {S : Type} (r : S → S → Prop) : S → S → Prop
  | refl (s : S) : Reach r s s
  | step {s t u : S} (h₁ : r s t) (h₂ : Reach r t u) : Reach r s u

/-- **Logged behaviours are the handled program's reachability.** -/
theorem steps_iff (h : Handler E σ ε) (x : Prog E σ ε α) (s s' : σ) :
    (∃ trs, Steps (LStep h x) s trs s') ↔
      Reach (handle h x).toTransition s s' := by
  constructor
  · rintro ⟨trs, hs⟩
    induction hs with
    | refl u => exact Reach.refl _
    | step h₁ _ ih =>
      obtain ⟨a, ha⟩ := h₁
      exact Reach.step ⟨a, (run_handle h x _ _).2 ⟨_, ha⟩⟩ ih
  · intro hr
    induction hr with
    | refl s => exact ⟨[], Steps.refl _⟩
    | step h₁ _ ih =>
      obtain ⟨a, ha⟩ := h₁
      obtain ⟨tr, htr⟩ := (run_handle h x _ _).1 ha
      obtain ⟨trs, hs⟩ := ih
      exact ⟨tr :: trs, Steps.step ⟨a, htr⟩ hs⟩

/-- A handler within another explains every logged behaviour of it. -/
theorem steps_mono {h₁ h₂ : Handler E σ ε} (hw : Within h₁ h₂) (x : Prog E σ ε α)
    {s s' : σ} {trs : List (List (Event E))}
    (hs : Steps (LStep h₁ x) s trs s') : Steps (LStep h₂ x) s trs s' := by
  induction hs with
  | refl s => exact Steps.refl s
  | step h₁ _ ih =>
    obtain ⟨a, ha⟩ := h₁
    exact Steps.step ⟨a, runL_mono hw x _ _ _ ha⟩ ih

/-- **The trace validator.** The states a multi-line log can end in, from any of `front`, one
log segment per step. -/
def checkSteps (h : Handler E σ ε) (eqE : Event E → Event E → Bool) (x : Prog E σ ε α) :
    List σ → List (List (Event E)) → List σ
  | front, [] => front
  | front, tr :: trs => checkSteps h eqE x (front.flatMap fun s => stepL h eqE x s tr) trs

theorem mem_checkSteps (h : Handler E σ ε) {eqE : Event E → Event E → Bool}
    (heq : ∀ a b, eqE a b = true ↔ a = b) (x : Prog E σ ε α) :
    ∀ (front : List σ) (trs : List (List (Event E))) (s' : σ),
      s' ∈ checkSteps h eqE x front trs ↔ ∃ s, s ∈ front ∧ Steps (LStep h x) s trs s'
  | front, [], s' => by
    simp only [checkSteps]
    constructor
    · intro hs; exact ⟨s', hs, Steps.refl s'⟩
    · rintro ⟨s, hs, hst⟩; cases hst; exact hs
  | front, tr :: trs, s' => by
    simp only [checkSteps]
    rw [mem_checkSteps h heq x _ trs s']
    simp only [List.mem_flatMap, mem_stepL h heq]
    constructor
    · rintro ⟨s₁, ⟨s, hs, a, ha⟩, hst⟩
      exact ⟨s, hs, Steps.step ⟨a, ha⟩ hst⟩
    · rintro ⟨s, hs, hst⟩
      cases hst with
      | step h₁ h₂ => exact ⟨_, ⟨s, hs, h₁⟩, h₂⟩

/-! ## Refinement on an invariant -/

/-- The obligation, asked only in states that satisfy `I`. -/
def RefinesOn (I : σ → Prop) (h : Handler E σ ε) (sp : OpSpec E σ ε) : Prop :=
  ∀ {β : Type} (c : E β) (Q : β → σ → Prop) (Er : ε → σ → Prop) (s : σ),
    I s → sp c Q Er s → (h c).wp Q Er s

/-- `sp`, asked only in states that satisfy `I`: proving a program against it obliges the
prover to show `I` at every operation. -/
def restrict (I : σ → Prop) (sp : OpSpec E σ ε) : OpSpec E σ ε :=
  fun c Q Er s => I s ∧ sp c Q Er s

theorem refinesOn_iff (I : σ → Prop) (h : Handler E σ ε) (sp : OpSpec E σ ε) :
    RefinesOn I h sp ↔ Refines h (restrict I sp) :=
  ⟨fun hr _ c Q Er s hs => hr c Q Er s hs.1 hs.2, fun hr _ c Q Er s hI hs => hr c Q Er s ⟨hI, hs⟩⟩

/-- **Soundness on an invariant.** -/
theorem soundnessOn {I : σ → Prop} {h : Handler E σ ε} {sp : OpSpec E σ ε}
    (hr : RefinesOn I h sp) (x : Prog E σ ε α) (Q : α → σ → Prop) (Er : ε → σ → Prop) (s : σ) :
    wp (restrict I sp) x Q Er s → (handle h x).wp Q Er s :=
  soundness ((refinesOn_iff I h sp).1 hr) x Q Er s

/-- Outcome inclusion in states that satisfy `I`. -/
def WithinOn (I : σ → Prop) (h₁ h₂ : Handler E σ ε) : Prop :=
  ∀ {β : Type} (c : E β) (s : σ) (o : Out σ ε β), I s → (h₁ c).Run s o → (h₂ c).Run s o

/-- For a handler-defined specification, refinement on `I` is outcome inclusion on `I`. `I`
must hold at every **call site** (the mid-action state where an operation is invoked), not just
at reachable model states: see `CallsIn` and `runL_monoOn`. -/
theorem refinesOn_specOf_iff (I : σ → Prop) (h₁ h₂ : Handler E σ ε) :
    RefinesOn I h₁ (specOf h₂) ↔ WithinOn I h₁ h₂ := by
  constructor
  · intro hr β c s o hI ho
    have := hr c (fun b s' => (h₂ c).Run s (.ok b s')) (fun e s' => (h₂ c).Run s (.err e s')) s
      hI (fun o' ho' => by cases o' <;> exact ho') o ho
    cases o <;> exact this
  · intro hw β c Q Er s hI hs o ho
    exact hs o (hw c s o hI ho)

/-- `I` holds at every call site of `x` from `s`, along every run under `h`. -/
def CallsIn (I : σ → Prop) (h : Handler E σ ε) : Prog E σ ε α → σ → Prop
  | .ret _, _ => True
  | .base x k, s => ∀ b s', x.Run s (.ok b s') → CallsIn I h (k b) s'
  | .op c k, s => I s ∧ ∀ b s', (h c).Run s (.ok b s') → CallsIn I h (k b) s'

/-- **Outcome inclusion on call sites suffices for logs.** Checking `WithinOn I` where `I`
covers the call sites reached under the specification handler `h₂` gives every log of `h₁`:
the first deviation would happen at a call site both reach. -/
theorem runL_monoOn {I : σ → Prop} {h₁ h₂ : Handler E σ ε} (hw : WithinOn I h₁ h₂)
    (x : Prog E σ ε α) (s : σ) (tr : List (Event E)) (o : Out σ ε α)
    (hc : CallsIn I h₂ x s) : RunL h₁ x s tr o → RunL h₂ x s tr o := by
  induction x generalizing s tr with
  | ret a => exact fun h => h
  | base x k ih =>
    simp only [RunL, CallsIn] at hc ⊢
    rintro (⟨b, s', hx, hk⟩ | h)
    · exact Or.inl ⟨b, s', hx, ih b s' tr (hc b s' hx) hk⟩
    · exact Or.inr h
  | op c k ih =>
    simp only [RunL, CallsIn] at hc ⊢
    rintro (⟨b, s', tr', hx, htr, hk⟩ | ⟨e, s', hx, htr, ho⟩)
    · have hx₂ := hw c s _ hc.1 hx
      exact Or.inl ⟨b, s', tr', hx₂, htr, ih b s' tr' (hc.2 b s' hx₂) hk⟩
    · exact Or.inr ⟨e, s', hw c s _ hc.1 hx, htr, ho⟩

/-- Logged behaviours, when `I` covers the call sites of every step taken from a state reached
under the specification handler. -/
theorem steps_monoOn {I : σ → Prop} {h₁ h₂ : Handler E σ ε} (hw : WithinOn I h₁ h₂)
    (x : Prog E σ ε α) {s s' : σ} {trs : List (List (Event E))}
    (hc : ∀ t, Reach (handle h₂ x).toTransition s t → CallsIn I h₂ x t)
    (hs : Steps (LStep h₁ x) s trs s') : Steps (LStep h₂ x) s trs s' := by
  induction hs with
  | refl s => exact Steps.refl s
  | step h₁ _ ih =>
    obtain ⟨a, ha⟩ := h₁
    have ha₂ := runL_monoOn hw x _ _ _ (hc _ (Reach.refl _)) ha
    refine Steps.step ⟨a, ha₂⟩ (ih fun t ht => hc t (Reach.step ⟨a, ?_⟩ ht))
    exact (run_handle h₂ x _ _).2 ⟨_, ha₂⟩

/-! ## Enabledness -/

/-- Wherever an operation has an outcome under `h₂`, it has one under `h₁`. -/
def Live (h₁ h₂ : Handler E σ ε) : Prop :=
  ∀ {β : Type} (c : E β) (s : σ), (∃ o, (h₂ c).Run s o) → ∃ o, (h₁ c).Run s o

/-- Equal outcomes give equal logged runs (so equal handled transition relations,
`toTransition_handle`). -/
theorem runL_congr {h₁ h₂ : Handler E σ ε} (hw : Within h₁ h₂) (hw' : Within h₂ h₁)
    (x : Prog E σ ε α) (s : σ) (tr : List (Event E)) (o : Out σ ε α) :
    RunL h₁ x s tr o ↔ RunL h₂ x s tr o :=
  ⟨runL_mono hw x s tr o, runL_mono hw' x s tr o⟩

/-- `h₁` keeps every good outcome of `h₂`: the coverage direction of refinement. -/
def Covers (h₁ h₂ : Handler E σ ε) : Prop :=
  ∀ {β : Type} (c : E β) (s : σ) (b : β) (s' : σ), (h₂ c).Run s (.ok b s') → (h₁ c).Run s (.ok b s')

/-- **Coverage transfers enabledness.** Every good logged run under `h₂` is one under `h₁`, so
`h₁`'s handled transition relation contains `h₂`'s: whatever is enabled under `h₂` stays
enabled, and a deadlock under `h₁` is one under `h₂`. Anything weaker is program-specific
(`live_within_not_enough`), so deadlock is then checked on the handled program. -/
theorem runL_ok_covers {h₁ h₂ : Handler E σ ε} (hc : Covers h₁ h₂) (x : Prog E σ ε α) (s : σ)
    (tr : List (Event E)) (a : α) (s' : σ) : RunL h₂ x s tr (.ok a s') → RunL h₁ x s tr (.ok a s') := by
  induction x generalizing s tr with
  | ret a' => exact id
  | base x k ih =>
    simp only [RunL]
    rintro (⟨b, s₁, hx, hk⟩ | ⟨_, _, _, _, he⟩)
    · exact Or.inl ⟨b, s₁, hx, ih b s₁ tr hk⟩
    · cases he
  | op c k ih =>
    simp only [RunL]
    rintro (⟨b, s₁, tr', hx, htr, hk⟩ | ⟨_, _, _, _, he⟩)
    · exact Or.inl ⟨b, s₁, tr', hc c s b s₁ hx, htr, ih b s₁ tr' hk⟩
    · cases he

theorem toTransition_covers {h₁ h₂ : Handler E σ ε} (hc : Covers h₁ h₂) (x : Prog E σ ε α)
    {s s' : σ} : (handle h₂ x).toTransition s s' → (handle h₁ x).toTransition s s' := by
  rintro ⟨a, ha⟩
  obtain ⟨tr, htr⟩ := (run_handle h₂ x s _).1 ha
  exact ⟨a, (run_handle h₁ x s _).2 ⟨tr, runL_ok_covers hc x s tr a s' htr⟩⟩

/-- A coin with one operation. -/
inductive Coin : Type → Type where
  | flip : Coin Bool

/-- **`Within` and `Live` do not transfer enabledness to programs.** The biased coin is within
the fair one and live wherever it is, but `flip` then `assume` heads is enabled only under the
fair coin. -/
theorem live_within_not_enough :
    let fair : Handler Coin Unit Empty := fun | .flip => Act.oneOf [true, false]
    let biased : Handler Coin Unit Empty := fun | .flip => Act.oneOf [false]
    let x : Prog Coin Unit Empty Unit := .op .flip fun b => .base (Act.assume (b = true)) .ret
    Within biased fair ∧ Live biased fair ∧
      (∃ o, (handle fair x).Run () o) ∧ ¬ ∃ o, (handle biased x).Run () o := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β c s o ho
    cases c
    simp only [Act.oneOf, Act.run_choose] at ho ⊢
    obtain ⟨b, hb', hb⟩ := ho
    refine ⟨b, ?_, hb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb' ⊢
    simp [hb']
  · intro β c s _
    cases c
    exact ⟨.ok false s, false, by simp, by simp [Act.run_pure]⟩
  · exact ⟨.ok () (), by simp [handle, Act.oneOf, Act.assume, Act.run_bind, Act.run_choose]⟩
  · rintro ⟨o, ho⟩
    simp [handle, Act.oneOf, Act.assume, Act.run_bind, Act.run_choose] at ho

end Prog

/-! ## Frames: handlers over their own state -/

/-- A lawful lens from a whole state `σ` to a part `τ`. -/
structure Lens (σ τ : Type) where
  get : σ → τ
  set : σ → τ → σ
  get_set : ∀ s t, get (set s t) = t
  set_get : ∀ s, set s (get s) = s
  set_set : ∀ s t t', set (set s t) t' = set s t'

/-- Map the state of an outcome. -/
def Out.mapState {σ σ' ε α : Type} (f : σ → σ') : Out σ ε α → Out σ' ε α
  | .ok a s => .ok a (f s)
  | .err e s => .err e (f s)

namespace Act

variable {σ τ ε α : Type}

/-- Run a program over the part `τ` inside the whole state `σ`. -/
def zoom (L : Lens σ τ) : Act τ ε α → Act σ ε α
  | .pure a => .pure a
  | .get k => .get fun s => zoom L (k (L.get s))
  | .set t k => .get fun s => .set (L.set s t) (zoom L k)
  | .fail e => .fail e
  | .choose xs k => .choose xs fun x => zoom L (k x)

/-- **A zoomed run is a run on the part, with the rest of the state untouched.** -/
theorem run_zoom (L : Lens σ τ) (x : Act τ ε α) (s : σ) (o : Out σ ε α) :
    (zoom L x).Run s o ↔ ∃ o', x.Run (L.get s) o' ∧ o = o'.mapState (L.set s) := by
  induction x generalizing s with
  | pure a => simp [zoom, run_pure, Out.mapState, L.set_get]
  | get k ih => simp only [zoom, run_get]; exact ih _ s
  | set t k ih =>
    simp only [zoom, run_get, run_set]
    rw [ih, L.get_set]
    have : L.set (L.set s t) = L.set s := funext (L.set_set s t)
    rw [this]
  | fail e => simp [zoom, run_fail, Out.mapState, L.set_get]
  | choose xs k ih =>
    simp only [zoom, run_choose]
    constructor
    · rintro ⟨x, hx, ho⟩
      obtain ⟨o', h1, h2⟩ := (ih x s).1 ho
      exact ⟨o', ⟨x, hx, h1⟩, h2⟩
    · rintro ⟨o', ⟨x, hx, h1⟩, h2⟩
      exact ⟨x, hx, (ih x s).2 ⟨o', h1, h2⟩⟩

/-- The weakest precondition of a zoomed program is the part's, with the whole state rebuilt. -/
theorem wp_zoom (L : Lens σ τ) (x : Act τ ε α) (Q : α → σ → Prop) (Er : ε → σ → Prop) (s : σ) :
    (zoom L x).wp Q Er s ↔
      x.wp (fun a t => Q a (L.set s t)) (fun e t => Er e (L.set s t)) (L.get s) := by
  constructor
  · intro h o' ho'
    have := h (o'.mapState (L.set s)) ((run_zoom L x s _).2 ⟨o', ho', rfl⟩)
    cases o' <;> exact this
  · intro h o ho
    obtain ⟨o', ho', rfl⟩ := (run_zoom L x s o).1 ho
    have := h o' ho'
    cases o' <;> exact this

/-- **The frame rule.** A zoomed program preserves anything its lens cannot change. -/
theorem zoom_frame {ρ : Type} (L : Lens σ τ) (f : σ → ρ) (hf : ∀ s t, f (L.set s t) = f s)
    (x : Act τ ε α) (r : ρ) :
    Triple (fun s => f s = r) (zoom L x) (fun _ s => f s = r) (fun _ s => f s = r) := by
  intro s hs o ho
  obtain ⟨o', _, rfl⟩ := (run_zoom L x s o).1 ho
  cases o' <;> simpa [Out.mapState, Out.post, hf] using hs

end Act

/-- A handler written over its own state `τ`, run inside the model's state through `L`. -/
def Handler.at {E : Type → Type} {σ τ ε : Type} (L : Lens σ τ) (h : Handler E τ ε) :
    Handler E σ ε := fun c => Act.zoom L (h c)

/-- One operation of a handler over its own state leaves everything outside its part alone. -/
theorem Handler.at_frame {E : Type → Type} {σ τ ε ρ β : Type} (L : Lens σ τ) (h : Handler E τ ε)
    (f : σ → ρ) (hf : ∀ s t, f (L.set s t) = f s) (c : E β) (r : ρ) :
    Act.Triple (fun s => f s = r) (Handler.at L h c) (fun _ s => f s = r) (fun _ s => f s = r) :=
  Act.zoom_frame L f hf (h c) r

/-- Outcome inclusion survives moving both handlers into the model's state. -/
theorem Handler.within_at {E : Type → Type} {σ τ ε : Type} (L : Lens σ τ) {h₁ h₂ : Handler E τ ε}
    (hw : Prog.Within h₁ h₂) : Prog.Within (Handler.at L h₁) (Handler.at L h₂) := by
  intro β c s o ho
  obtain ⟨o', ho', rfl⟩ := (Act.run_zoom L (h₁ c) s o).1 ho
  exact (Act.run_zoom L (h₂ c) s _).2 ⟨o', hw c _ o' ho', rfl⟩

/-- Coverage survives it too. -/
theorem Handler.covers_at {E : Type → Type} {σ τ ε : Type} (L : Lens σ τ) {h₁ h₂ : Handler E τ ε}
    (hc : Prog.Covers h₁ h₂) : Prog.Covers (Handler.at L h₁) (Handler.at L h₂) := by
  intro β c s b s' ho
  obtain ⟨o', ho', he⟩ := (Act.run_zoom L (h₂ c) s _).1 ho
  cases o' with
  | ok b' t =>
    simp only [Out.mapState, Out.ok.injEq] at he
    obtain ⟨h1, h2⟩ := he
    subst h1 h2
    exact (Act.run_zoom L (h₁ c) s _).2 ⟨.ok _ t, hc c _ _ t ho', rfl⟩
  | err e t => simp [Out.mapState] at he

/-! ## A validator run, end to end -/

namespace Prog

/-- Coin events compare by their results. -/
def coinEq : Event Coin → Event Coin → Bool
  | ⟨.flip, x⟩, ⟨.flip, y⟩ => x == y

theorem coinEq_iff : ∀ a b, coinEq a b = true ↔ a = b
  | ⟨.flip, x⟩, ⟨.flip, y⟩ => by
    simp only [coinEq, beq_iff_eq]
    constructor
    · rintro rfl; rfl
    · intro h; cases h; rfl

/-- Two flips of a fair coin, counted in the state. -/
def countHeads : Prog Coin Nat Empty Unit :=
  .op .flip fun b => .base (Act.modify fun n => if b then n + 1 else n) .ret

def fairCoin : Handler Coin Nat Empty := fun | .flip => Act.oneOf [true, false]

/-- The validator accepts a two-line log and computes its end state... -/
example : checkSteps fairCoin coinEq countHeads [0] [[⟨Coin.flip, true⟩], [⟨Coin.flip, false⟩]] = [1] := by
  decide +kernel

/-- ...and by `mem_checkSteps` that is the only state the logged behaviour reaches. -/
theorem countHeads_log (s' : Nat) :
    Steps (LStep fairCoin countHeads) 0 [[⟨Coin.flip, true⟩], [⟨Coin.flip, false⟩]] s' ↔ s' = 1 := by
  have := mem_checkSteps fairCoin coinEq_iff countHeads [0]
    [[⟨Coin.flip, true⟩], [⟨Coin.flip, false⟩]] s'
  rw [show checkSteps fairCoin coinEq countHeads [0] [[⟨Coin.flip, true⟩], [⟨Coin.flip, false⟩]]
    = [1] by decide +kernel] at this
  simp only [List.mem_singleton, exists_eq_left] at this
  exact this.symm

end Prog

end Composed
