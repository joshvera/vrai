import Composed.Effects

/-!
# User effects: the angelic side, logs, invariants, enabledness and frames

The theorems `docs/user-effects.md` lists as missing after rev 2:

* **Angelic reading.** `Prog.wpA` with a per-operation angelic specification, exact for
  handler-defined specifications (`wpA_specAOf`), and the angelic precondition of a handled
  program read through its logs (`wpA_handle`).
* **Log enumeration.** `enumL` lists every (log, outcome) pair of a program under a handler
  (`mem_enumL`); `checkLog` decides whether a log is explained (`checkLog_iff`). This is what a
  trace validator runs.
* **Composition of logs.** `runL_bind` splits a log at a `bind`; `Steps` chains logged steps,
  one log segment per step (one RFD0008 line), and `steps_iff` ties them to the handled
  transition relation; `steps_mono` carries `runL_mono` to whole behaviours.
* **Invariant-relative refinement.** `RefinesOn I h sp` asks the obligation only where `I`
  holds; it is `Refines` of a restricted specification (`refinesOn_iff`), so `soundness` applies
  unchanged. For handler-defined specifications it is outcome inclusion on `I`
  (`refinesOn_specOf_iff`).
* **Enabledness.** `Live h₁ h₂`: where `h₂` has an outcome, so does `h₁`. It transfers
  enabledness for one operation (`enabled_perform`), but not for programs, even with `Within`
  (`live_within_not_enough`): a handler can pick an outcome whose continuation is disabled.
  What does transfer everything is equal outcomes (`runL_congr`).
* **Frames.** A handler written over its own state `τ` runs inside the model's state through a
  lens (`zoom`); `run_zoom` says a zoomed run is a run on the focus with the rest of the state
  untouched, and `zoom_frame` is the frame rule.
-/

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α β γ : Type}

/-! ## The angelic reading -/

/-- An angelic specification: `spA c Q Er s` when some run of `c` from `s` ends in `Q` or
fails in `Er`. -/
abbrev OpSpecA (E : Type → Type) (σ ε : Type) : Type 1 :=
  ∀ {β : Type}, E β → (β → σ → Prop) → (ε → σ → Prop) → σ → Prop

/-- The angelic weakest precondition of a program, reading each operation by `spA`. -/
def wpA (spA : OpSpecA E σ ε) : Prog E σ ε α → (α → σ → Prop) → (ε → σ → Prop) → σ → Prop
  | .ret a, Q, _, s => Q a s
  | .base x k, Q, Er, s => x.wpA (fun b s' => wpA spA (k b) Q Er s') Er s
  | .op c k, Q, Er, s => spA c (fun b s' => wpA spA (k b) Q Er s') Er s

/-- The angelic specification a handler defines. -/
def specAOf (h : Handler E σ ε) : OpSpecA E σ ε := fun c Q Er s => (h c).wpA Q Er s

theorem Act.wpA_mono' {x : Act σ ε β} {Q Q' : β → σ → Prop} {Er Er' : ε → σ → Prop} {s : σ}
    (hQ : ∀ b t, Q b t → Q' b t) (hE : ∀ e t, Er e t → Er' e t) :
    x.wpA Q Er s → x.wpA Q' Er' s := by
  rintro ⟨o, ho, hp⟩
  refine ⟨o, ho, ?_⟩
  cases o with
  | ok b t => exact hQ b t hp
  | err e t => exact hE e t hp

/-- **Exactness, angelic side.** A handler-defined angelic specification computes the angelic
precondition of the handled program. -/
theorem wpA_specAOf (h : Handler E σ ε) (x : Prog E σ ε α) (Q : α → σ → Prop)
    (Er : ε → σ → Prop) (s : σ) : wpA (specAOf h) x Q Er s ↔ (handle h x).wpA Q Er s := by
  induction x generalizing s with
  | ret a => simp only [wpA, handle, Act.wpA_pure]
  | base x k ih =>
    simp only [wpA, handle, Act.wpA_bind]
    exact ⟨Act.wpA_mono' (fun b t hb => (ih b t).1 hb) (fun _ _ he => he),
      Act.wpA_mono' (fun b t hb => (ih b t).2 hb) (fun _ _ he => he)⟩
  | op c k ih =>
    simp only [wpA, specAOf, handle, Act.wpA_bind]
    exact ⟨Act.wpA_mono' (fun b t hb => (ih b t).1 hb) (fun _ _ he => he),
      Act.wpA_mono' (fun b t hb => (ih b t).2 hb) (fun _ _ he => he)⟩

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

/-- Does some run of `x` from `s` perform exactly the log `tr`? Events are compared by a
decision procedure the effect supplies (operations and results of different types are never
equal, so a generic `DecidableEq` does not exist for `Event E`). -/
def checkLog (h : Handler E σ ε) (eqL : List (Event E) → List (Event E) → Bool)
    (x : Prog E σ ε α) (s : σ) (tr : List (Event E)) : Bool :=
  (enumL h x s).any fun p => eqL p.1 tr

theorem checkLog_iff (h : Handler E σ ε) {eqL : List (Event E) → List (Event E) → Bool}
    (heq : ∀ a b, eqL a b = true ↔ a = b) (x : Prog E σ ε α) (s : σ) (tr : List (Event E)) :
    checkLog h eqL x s tr = true ↔ ∃ o, RunL h x s tr o := by
  simp only [checkLog, List.any_eq_true, heq]
  constructor
  · rintro ⟨⟨tr', o⟩, hm, rfl⟩
    exact ⟨o, (mem_enumL h x s tr' o).1 hm⟩
  · rintro ⟨o, ho⟩
    exact ⟨(tr, o), (mem_enumL h x s tr o).2 ho, rfl⟩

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
inductive Steps {S L : Type 1} (r : S → L → S → Prop) : S → List L → S → Prop
  | refl (s : S) : Steps r s [] s
  | step {s s₁ s' : S} {l : L} {ls : List L} (h₁ : r s l s₁) (h₂ : Steps r s₁ ls s') :
      Steps r s (l :: ls) s'

/-- Reflexive-transitive closure, to state reachability without a library. -/
inductive Reach {S : Type} (r : S → S → Prop) : S → S → Prop
  | refl (s : S) : Reach r s s
  | step {s t u : S} (h₁ : r s t) (h₂ : Reach r t u) : Reach r s u

/-- **Logged behaviours are the handled program's reachability.** -/
theorem steps_iff (h : Handler E σ ε) (x : Prog E σ ε α) (s s' : σ) :
    (∃ trs, Steps (S := ULift σ) (fun s tr s' => LStep h x s.down tr s'.down) ⟨s⟩ trs ⟨s'⟩) ↔
      Reach (handle h x).toTransition s s' := by
  constructor
  · rintro ⟨trs, hs⟩
    generalize hu : (⟨s⟩ : ULift σ) = u at hs
    generalize hu' : (⟨s'⟩ : ULift σ) = u' at hs
    induction hs generalizing s with
    | refl u => subst hu; cases hu'; exact Reach.refl _
    | step h₁ _ ih =>
      subst hu
      obtain ⟨a, ha⟩ := h₁
      exact Reach.step ⟨a, (run_handle h x _ _).2 ⟨_, ha⟩⟩ (ih _ rfl hu')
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
    {s s' : ULift σ} {trs : List (List (Event E))}
    (hs : Steps (fun s tr s' => LStep h₁ x s.down tr s'.down) s trs s') :
    Steps (fun s tr s' => LStep h₂ x s.down tr s'.down) s trs s' := by
  induction hs with
  | refl s => exact Steps.refl s
  | step h₁ _ ih =>
    obtain ⟨a, ha⟩ := h₁
    exact Steps.step ⟨a, runL_mono hw x _ _ _ ha⟩ ih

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

/-- For a handler-defined specification, refinement on `I` is outcome inclusion on `I`: what
Spock checks on reachable states, with `I` the reachable set. -/
theorem refinesOn_specOf_iff (I : σ → Prop) (h₁ h₂ : Handler E σ ε) :
    RefinesOn I h₁ (specOf h₂) ↔ WithinOn I h₁ h₂ := by
  constructor
  · intro hr β c s o hI ho
    have := hr c (fun b s' => (h₂ c).Run s (.ok b s')) (fun e s' => (h₂ c).Run s (.err e s')) s
      hI (fun o' ho' => by cases o' <;> exact ho') o ho
    cases o <;> exact this
  · intro hw β c Q Er s hI hs o ho
    exact hs o (hw c s o hI ho)

/-! ## Enabledness -/

/-- Wherever an operation has an outcome under `h₂`, it has one under `h₁`. -/
def Live (h₁ h₂ : Handler E σ ε) : Prop :=
  ∀ {β : Type} (c : E β) (s : σ), (∃ o, (h₂ c).Run s o) → ∃ o, (h₁ c).Run s o

/-- Enabledness transfers for a single operation. -/
theorem enabled_perform {h₁ h₂ : Handler E σ ε} (hl : Live h₁ h₂) (c : E β) (s : σ) :
    (∃ o, (handle h₂ (perform c)).Run s o) → ∃ o, (handle h₁ (perform c)).Run s o := by
  intro he
  simp only [perform, handle, Act.run_bind, Act.run_pure] at he ⊢
  obtain ⟨o, (⟨a, s', hx, -⟩ | ⟨e, s', hx, -⟩)⟩ := he <;>
  · obtain ⟨o', ho'⟩ := hl c s ⟨_, hx⟩
    cases o' with
    | ok a' s'' => exact ⟨_, Or.inl ⟨a', s'', ho', rfl⟩⟩
    | err e' s'' => exact ⟨_, Or.inr ⟨e', s'', ho', rfl⟩⟩

/-- Equal outcomes give equal logged runs, so everything transfers: safety, enabledness,
deadlock freedom and every temporal property of the handled transition relation. -/
theorem runL_congr {h₁ h₂ : Handler E σ ε} (hw : Within h₁ h₂) (hw' : Within h₂ h₁)
    (x : Prog E σ ε α) (s : σ) (tr : List (Event E)) (o : Out σ ε α) :
    RunL h₁ x s tr o ↔ RunL h₂ x s tr o :=
  ⟨runL_mono hw x s tr o, runL_mono hw' x s tr o⟩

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

/-- A handler over its own state leaves everything outside its part alone, for every program
that calls it: the handled program changes what lies outside the lens only through its own
base-layer code. -/
theorem Handler.at_frame {E : Type → Type} {σ τ ε ρ β : Type} (L : Lens σ τ) (h : Handler E τ ε)
    (f : σ → ρ) (hf : ∀ s t, f (L.set s t) = f s) (c : E β) (r : ρ) :
    Act.Triple (fun s => f s = r) (Handler.at L h c) (fun _ s => f s = r) (fun _ s => f s = r) :=
  Act.zoom_frame L f hf (h c) r

end Composed
