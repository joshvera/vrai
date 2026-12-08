import Composed.EffectReplay
import TypedTLA.Trace

/-!
# Hidden steps at the effect boundary

An implementation takes steps its log does not record: internal actions, timers, background
work. The validator's frontier must be closed under them, or it rejects a correct log.

* `HSteps H r`: a behaviour of lines of `r` with any number of steps of a hidden relation `H`
  before each line and after the last. A line itself never stutters. With no hidden step it is
  `Steps` (`hsteps_none`).
* This is Typed TLA's trace calculus (`TypedTLA.stepAllowed`, `formal/TypedTLA/TypedTLA/Trace.lean`):
  there an unlabelled observation allows a step or a stutter, and a labelled one a real step of
  that label. `reach_iff_unlabelled`: the hidden closure of a frontier is exactly Typed TLA's
  frontier after some number of unlabelled, unconstrained observations.
* `hsteps_reach`: accepted logs still end in states the model checker explores, when it explores
  the hidden steps too.
* A `Hidden` packages a hidden relation with a fuelled successor function and a gave-up flag;
  `Hidden.ofActs` builds one from a list of hidden actions with `Act.eval`. `Hidden.close` is the
  bounded closure of a frontier (`close_sound`), exact when `Hidden.closed` says it is saturated
  and no search gave up (`close_exact`).
* `hverdict` closes the frontier before every line and after the last. It is sound
  (`hcheckLines_sound`), exact when it answers (`hverdict_exact`), and complete with enough fuel
  (`hcheckLines_complete`).
* `hsteps_sim`, `hverdict_accepts`, `hdriver_accepted`, **the driver theorem with hidden steps**:
  if every hidden step of the driver is matched by zero or more hidden steps of the model
  (`HiddenSim`; zero is a stutter), a simulating driver's log is never rejected, and is accepted
  with enough fuel. `hiddenSim_ofActs` discharges the condition for hidden actions that simulate.
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

/-! ## Behaviours with hidden steps -/

theorem Reach.trans {S : Type} {r : S → S → Prop} {s t u : S} (h₁ : Reach r s t)
    (h₂ : Reach r t u) : Reach r s u := by
  induction h₁ with
  | refl _ => exact h₂
  | step h _ ih => exact Reach.step h (ih h₂)

theorem Reach.mono {S : Type} {r r' : S → S → Prop} (hrr : ∀ s t, r s t → r' s t) {s t : S}
    (h : Reach r s t) : Reach r' s t := by
  induction h with
  | refl _ => exact Reach.refl _
  | step h _ ih => exact Reach.step (hrr _ _ h) ih

/-- A behaviour of lines of `r`, with any number of hidden steps (`H`) before each line and
after the last. -/
inductive HSteps.{v} {S : Type} {L : Type v} (H : S → S → Prop) (r : S → L → S → Prop) :
    S → List L → S → Prop
  | done {s s' : S} (h : Reach H s s') : HSteps H r s [] s'
  | step {s t s₁ s' : S} {l : L} {ls : List L} (h₀ : Reach H s t) (h₁ : r t l s₁)
      (h₂ : HSteps H r s₁ ls s') : HSteps H r s (l :: ls) s'

section Generic

universe v

variable {S S₁ S₂ : Type} {L : Type v}

/-- A behaviour with no hidden step is one with hidden steps. -/
theorem hsteps_of_steps {H : S → S → Prop} {r : S → L → S → Prop} {s s' : S} {ls : List L}
    (hs : Steps r s ls s') : HSteps H r s ls s' := by
  induction hs with
  | refl s => exact .done (Reach.refl s)
  | step h₁ _ ih => exact .step (Reach.refl _) h₁ ih

/-- With no hidden relation, `HSteps` is `Steps`. -/
theorem hsteps_none {r : S → L → S → Prop} {s s' : S} {ls : List L} :
    HSteps (fun _ _ => False) r s ls s' ↔ Steps r s ls s' := by
  refine ⟨fun hs => ?_, hsteps_of_steps⟩
  induction hs with
  | done h => cases h with
    | refl => exact Steps.refl _
    | step h _ => exact h.elim
  | step h₀ h₁ _ ih => cases h₀ with
    | refl => exact Steps.step h₁ ih
    | step h _ => exact h.elim

/-- Hidden steps before a behaviour are part of it. -/
theorem HSteps.reach_left {H : S → S → Prop} {r : S → L → S → Prop} {s t s' : S} {ls : List L}
    (h₀ : Reach H s t) (hs : HSteps H r t ls s') : HSteps H r s ls s' := by
  cases hs with
  | done h => exact .done (h₀.trans h)
  | step h h₁ h₂ => exact .step (h₀.trans h) h₁ h₂

/-- A behaviour with hidden steps is a path of hidden steps and line steps. -/
theorem hsteps_reach_gen {H : S → S → Prop} {r : S → L → S → Prop} {s s' : S} {ls : List L}
    (hs : HSteps H r s ls s') : Reach (fun t t' => H t t' ∨ ∃ l, r t l t') s s' := by
  induction hs with
  | done h => exact h.mono fun _ _ => Or.inl
  | step h₀ h₁ _ ih =>
    exact (h₀.mono fun _ _ => Or.inl).trans (Reach.step (Or.inr ⟨_, h₁⟩) ih)

/-- Every hidden step on the left is matched by zero or more hidden steps on the right: a
stutter (zero) is allowed. -/
def HiddenSim (R : S₁ → S₂ → Prop) (H₁ : S₁ → S₁ → Prop) (H₂ : S₂ → S₂ → Prop) : Prop :=
  ∀ s₁ s₁' s₂, R s₁ s₂ → H₁ s₁ s₁' → ∃ s₂', Reach H₂ s₂ s₂' ∧ R s₁' s₂'

theorem reach_sim {R : S₁ → S₂ → Prop} {H₁ : S₁ → S₁ → Prop} {H₂ : S₂ → S₂ → Prop}
    (hH : HiddenSim R H₁ H₂) {s₁ s₁' : S₁} (h : Reach H₁ s₁ s₁') :
    ∀ s₂, R s₁ s₂ → ∃ s₂', Reach H₂ s₂ s₂' ∧ R s₁' s₂' := by
  induction h with
  | refl s => intro s₂ hR; exact ⟨s₂, Reach.refl _, hR⟩
  | step h _ ih =>
    intro s₂ hR
    obtain ⟨t₂, ht, hR'⟩ := hH _ _ _ hR h
    obtain ⟨s₂', hs, hR''⟩ := ih t₂ hR'
    exact ⟨s₂', ht.trans hs, hR''⟩

/-- Simulation of lines and of hidden steps carries behaviours with hidden steps. -/
theorem hsteps_sim_gen {R : S₁ → S₂ → Prop} {H₁ : S₁ → S₁ → Prop} {H₂ : S₂ → S₂ → Prop}
    {r₁ : S₁ → L → S₁ → Prop} {r₂ : S₂ → L → S₂ → Prop} (hH : HiddenSim R H₁ H₂)
    (hr : ∀ s₁ l s₁' s₂, R s₁ s₂ → r₁ s₁ l s₁' → ∃ s₂', r₂ s₂ l s₂' ∧ R s₁' s₂')
    {s₁ s₁' : S₁} {ls : List L} (hs : HSteps H₁ r₁ s₁ ls s₁') :
    ∀ s₂, R s₁ s₂ → ∃ s₂', HSteps H₂ r₂ s₂ ls s₂' ∧ R s₁' s₂' := by
  induction hs with
  | done h =>
    intro s₂ hR
    obtain ⟨s₂', hs, hR'⟩ := reach_sim hH h s₂ hR
    exact ⟨s₂', .done hs, hR'⟩
  | step h₀ h₁ _ ih =>
    intro s₂ hR
    obtain ⟨t₂, ht, hR₁⟩ := reach_sim hH h₀ s₂ hR
    obtain ⟨u₂, hu, hR₂⟩ := hr _ _ _ _ hR₁ h₁
    obtain ⟨s₂', hs, hR₃⟩ := ih u₂ hR₂
    exact ⟨s₂', .step ht hu hs, hR₃⟩

/-! ## Typed TLA's trace calculus -/

/-- An observation with no label that constrains nothing: one hidden step, or a stutter. -/
def unlabelled (S L : Type) : TypedTLA.Observation S L := ⟨fun _ => True, none⟩

/-- **The hidden closure is Typed TLA's frontier under unlabelled observations.** In
`TypedTLA.stepAllowed` an unlabelled observation allows a step of the system or a stutter, and a
labelled one a real step of its label. So a state is reachable from the frontier `F` by hidden
steps exactly if it is in Typed TLA's frontier after some number of unlabelled, unconstrained
observations, for any system whose unlabelled steps are the hidden ones. -/
theorem reach_iff_unlabelled {S Lab : Type} (M : TypedTLA.LabeledSystem S Lab) (F : S → Prop)
    (s' : S) :
    (∃ s, F s ∧ Reach (M.nextLabel none) s s') ↔
      ∃ k, TypedTLA.frontierFrom M F (List.replicate k (unlabelled S Lab)) s' := by
  constructor
  · rintro ⟨s, hF, hr⟩
    induction hr generalizing F with
    | refl s => exact ⟨0, hF⟩
    | @step s t u h _ ih =>
      obtain ⟨k, hk⟩ := ih (TypedTLA.frontierStep M F (unlabelled S Lab))
        ⟨trivial, s, hF, Or.inl h⟩
      exact ⟨k + 1, hk⟩
  · rintro ⟨k, hk⟩
    induction k generalizing F with
    | zero => exact ⟨s', hk, Reach.refl _⟩
    | succ k ih =>
      obtain ⟨t, ⟨-, s, hF, hst⟩, hr⟩ := ih _ hk
      rcases hst with hst | rfl
      · exact ⟨s, hF, Reach.step hst hr⟩
      · exact ⟨t, hF, hr⟩

end Generic

/-! ## Hidden steps of a handled system -/

variable {E : Type → Type} {σ ε α : Type} {W : Type} [DecidableEq W] {Lab Ob : Type}
  [DecidableEq Ob]

/-- **Accepted logs stay in the checked state space**, when the checker explores the hidden
steps as well as the actions. -/
theorem hsteps_reach {H : σ → σ → Prop} {h : Handler E σ ε} {M : Matcher E W}
    {acts : Lab → Prog E σ ε α} {view : σ → Ob} {s s' : σ} {lines : List (Line Lab W Ob)}
    (hs : HSteps H (WStep h M acts view) s lines s') :
    Reach (fun t t' => H t t' ∨ ∃ l, (handle h (acts l)).toTransition t t') s s' := by
  refine (hsteps_reach_gen hs).mono ?_
  rintro t t' (hH | ⟨ln, hw⟩)
  · exact Or.inl hH
  · obtain ⟨tr, a, hr⟩ := wStep_lStep hw
    exact Or.inr ⟨_, a, run_of_runL hr⟩

/-- A hidden relation the validator can run: a successor function with loop fuel, and whether the
search for the successors of a state gave up. -/
structure Hidden (σ : Type) where
  /-- One hidden step. -/
  rel : σ → σ → Prop
  next : Nat → σ → List σ
  gave : Nat → σ → Bool
  sound : ∀ {n s s'}, s' ∈ next n s → rel s s'
  exact : ∀ {n s s'}, gave n s = false → rel s s' → s' ∈ next n s
  mono : ∀ {n m s s'}, n ≤ m → s' ∈ next n s → s' ∈ next m s

/-- Every hidden step is found with some fuel. -/
def Hidden.Complete (Hd : Hidden σ) : Prop := ∀ s s', Hd.rel s s' → ∃ n, s' ∈ Hd.next n s

/-- No hidden steps: the validator of `EffectReplay.lean`. -/
def Hidden.none : Hidden σ where
  rel _ _ := False
  next _ _ := []
  gave _ _ := false
  sound h := by simp at h
  exact _ h := h.elim
  mono _ h := h

/-- The state of a found outcome that ended well. -/
def okState : Option (Out σ ε α) → Option σ
  | some (.ok _ s) => some s
  | _ => Option.none

theorem okState_eq {r : Option (Out σ ε α)} {s : σ} :
    okState r = some s ↔ ∃ a, r = some (.ok a s) := by
  match r with
  | .none => simp [okState]
  | some (.err _ _) => simp [okState]
  | some (.ok a t) =>
    simp only [okState, Option.some.injEq, Out.ok.injEq]
    exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- **Hidden actions.** A hidden step is a good run of one of the listed actions `hacts l`,
`l ∈ labs`, under the handler; the operations it performs are not logged. Successors are found
by `Act.eval`. -/
def Hidden.ofActs {HLab : Type} (h : Handler E σ ε) (hacts : HLab → Prog E σ ε α)
    (labs : List HLab) : Hidden σ where
  rel s s' := ∃ l ∈ labs, (handle h (hacts l)).toTransition s s'
  next n s := labs.flatMap fun l => (Act.eval n (handle h (hacts l)) s).filterMap okState
  gave n s := labs.any fun l => (Act.eval n (handle h (hacts l)) s).any Option.isNone
  sound := by
    intro n s s' hm
    obtain ⟨l, hl, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨r, hr, he⟩ := List.mem_filterMap.1 hm
    obtain ⟨a, rfl⟩ := okState_eq.1 he
    exact ⟨l, hl, a, Act.eval_sound hr⟩
  exact := by
    rintro n s s' hg ⟨l, hl, a, ha⟩
    have hn : Option.none ∉ Act.eval n (handle h (hacts l)) s := by
      intro hn
      have h₁ := List.any_eq_false.1 hg l hl
      have h₂ := List.any_eq_false.1 (Bool.not_eq_true _ ▸ h₁) Option.none hn
      simp at h₂
    exact List.mem_flatMap.2 ⟨l, hl, List.mem_filterMap.2
      ⟨_, (Act.eval_exact hn _).2 ha, okState_eq.2 ⟨a, rfl⟩⟩⟩
  mono := by
    intro n m s s' hnm hm
    obtain ⟨l, hl, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨r, hr, he⟩ := List.mem_filterMap.1 hm
    obtain ⟨a, rfl⟩ := okState_eq.1 he
    exact List.mem_flatMap.2 ⟨l, hl, List.mem_filterMap.2
      ⟨_, Act.eval_mono hnm _ _ _ hr, okState_eq.2 ⟨a, rfl⟩⟩⟩

/-- Listed hidden actions under a listed handler are found with enough fuel. -/
theorem Hidden.complete_ofActs {HLab : Type} {h : Handler E σ ε} {hacts : HLab → Prog E σ ε α}
    {labs : List HLab} (hh : ∀ β (c : E β), (h β c).Listed) (hl : ∀ l, Listed (hacts l)) :
    (Hidden.ofActs h hacts labs).Complete := by
  rintro s s' ⟨l, hlab, a, ha⟩
  obtain ⟨n, hn⟩ := Act.eval_complete ha (listed_handle hh _ (hl l))
  exact ⟨n, List.mem_flatMap.2 ⟨l, hlab, List.mem_filterMap.2 ⟨_, hn, okState_eq.2 ⟨a, rfl⟩⟩⟩⟩

/-- **Hidden actions that simulate give the driver theorem's condition**: each hidden step of the
driver is one hidden step of the model. A driver with hidden steps the model lacks needs
`HiddenSim` with zero model steps instead, that is, `R` kept by those steps. -/
theorem hiddenSim_ofActs {σ₁ σ₂ HLab : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂) {hacts₁ : HLab → Prog E σ₁ ε α}
    {hacts₂ : HLab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (hacts₁ l) (hacts₂ l))
    (labs : List HLab) :
    HiddenSim R (Hidden.ofActs h₁ hacts₁ labs).rel (Hidden.ofActs h₂ hacts₂ labs).rel := by
  rintro s₁ s₁' s₂ hR ⟨l, hl, a, ha₁⟩
  obtain ⟨tr, htr⟩ := (run_handle h₁ _ _ _).1 ha₁
  obtain ⟨o₂, ho₂, he, hR'⟩ := runL_sim hh htr trivial _ _ (ha l) hR
  cases o₂ with
  | err _ _ => cases he
  | ok a₂ t₂ =>
    exact ⟨t₂, Reach.step ⟨l, hl, a₂, run_of_runL ho₂⟩ (Reach.refl _), hR'⟩

/-! ## The bounded closure -/

/-- The states within `k` steps of `next` from `front`. -/
def closeN (next : σ → List σ) : Nat → List σ → List σ
  | 0, front => front
  | k + 1, front => front ++ closeN next k (front.flatMap next)

theorem subset_closeN (next : σ → List σ) (k : Nat) (front : List σ) {s : σ} (hs : s ∈ front) :
    s ∈ closeN next k front := by
  cases k with
  | zero => exact hs
  | succ k => exact List.mem_append_left _ hs

theorem closeN_sound {H : σ → σ → Prop} {next : σ → List σ}
    (hn : ∀ s s', s' ∈ next s → H s s') :
    ∀ (k : Nat) (front : List σ) (s' : σ), s' ∈ closeN next k front →
      ∃ s ∈ front, Reach H s s'
  | 0, _, s', hm => ⟨s', hm, Reach.refl _⟩
  | k + 1, front, s', hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact ⟨s', hm, Reach.refl _⟩
    · obtain ⟨t, ht, hr⟩ := closeN_sound hn k _ s' hm
      obtain ⟨s, hs, hst⟩ := List.mem_flatMap.1 ht
      exact ⟨s, hs, Reach.step (hn _ _ hst) hr⟩

theorem closeN_mono {next next' : σ → List σ} (hn : ∀ s s', s' ∈ next s → s' ∈ next' s) :
    ∀ (k k' : Nat), k ≤ k' → ∀ (front front' : List σ), (∀ s ∈ front, s ∈ front') →
      ∀ s', s' ∈ closeN next k front → s' ∈ closeN next' k' front'
  | 0, k', _, _, front', hf, s', hm => subset_closeN next' k' front' (hf s' hm)
  | k + 1, 0, hk, _, _, _, _, _ => absurd hk (Nat.not_succ_le_zero k)
  | k + 1, k' + 1, hk, front, front', hf, s', hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact List.mem_append_left _ (hf s' hm)
    · refine List.mem_append_right _ (closeN_mono hn k k' (Nat.le_of_succ_le_succ hk) _ _ ?_ s' hm)
      intro t ht
      obtain ⟨s, hs, hst⟩ := List.mem_flatMap.1 ht
      exact List.mem_flatMap.2 ⟨s, hf s hs, hn _ _ hst⟩

namespace Hidden

variable (Hd : Hidden σ)

/-- The frontier with the states at most `k` hidden steps away. -/
def close (n k : Nat) (front : List σ) : List σ := closeN (Hd.next n) k front

/-- **The closure is sound.** -/
theorem close_sound {n k : Nat} {front : List σ} {s' : σ} (hm : s' ∈ Hd.close n k front) :
    ∃ s ∈ front, Reach Hd.rel s s' :=
  closeN_sound (fun _ _ => Hd.sound) k front s' hm

theorem close_mono {n n' k k' : Nat} (hn : n ≤ n') (hk : k ≤ k') {front front' : List σ}
    (hf : ∀ s ∈ front, s ∈ front') {s' : σ} (hm : s' ∈ Hd.close n k front) :
    s' ∈ Hd.close n' k' front' :=
  closeN_mono (fun _ _ => Hd.mono hn) k k' hk front front' hf s' hm

/-- With enough fuel the closure reaches every state hidden steps reach. -/
theorem close_complete (hc : Hd.Complete) {s s' : σ} (hr : Reach Hd.rel s s') :
    ∃ n k, ∀ front, s ∈ front → s' ∈ Hd.close n k front := by
  induction hr with
  | refl s => exact ⟨0, 0, fun front hf => hf⟩
  | @step s t u h _ ih =>
    obtain ⟨n₁, hn₁⟩ := hc _ _ h
    obtain ⟨n₂, k, ih⟩ := ih
    refine ⟨max n₁ n₂, k + 1, fun front hf => List.mem_append_right _ ?_⟩
    refine Hd.close_mono (Nat.le_max_right n₁ n₂) (Nat.le_refl k) ?_
      (ih [t] (List.mem_singleton_self _))
    intro t' ht'
    rw [List.mem_singleton] at ht'
    subst ht'
    exact List.mem_flatMap.2 ⟨s, hf, Hd.mono (Nat.le_max_left n₁ n₂) hn₁⟩

variable [DecidableEq σ]

/-- The closure is saturated (every listed successor of a listed state is listed) and no search
for successors gave up. Otherwise more fuel may find more. -/
def closed (n k : Nat) (front : List σ) : Bool :=
  (Hd.close n k front).all fun s =>
    !Hd.gave n s && (Hd.next n s).all fun t => decide (t ∈ Hd.close n k front)

/-- **The closure is exact** when it is closed. -/
theorem close_exact {n k : Nat} {front : List σ} (hc : Hd.closed n k front = true) (s' : σ) :
    s' ∈ Hd.close n k front ↔ ∃ s ∈ front, Reach Hd.rel s s' := by
  refine ⟨Hd.close_sound, ?_⟩
  rintro ⟨s, hs, hr⟩
  have hs' : s ∈ Hd.close n k front := subset_closeN _ k front hs
  clear hs
  induction hr with
  | refl _ => exact hs'
  | step h _ ih =>
    refine ih ?_
    have h₁ := List.all_eq_true.1 hc _ hs'
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at h₁
    exact h₁.2 _ (Hd.exact h₁.1 h)

end Hidden

/-! ## Checking a log with hidden steps -/

section Log

variable {n k : Nat} {h : Handler E σ ε} {M : Matcher E W} {acts : Lab → Prog E σ ε α}
  {view : σ → Ob} {Hd : Hidden σ}

theorem steps_single.{u, v} {S : Type u} {L : Type v} {r : S → L → S → Prop} {s s' : S} {l : L} :
    Steps r s [l] s' ↔ r s l s' := by
  constructor
  · intro hs
    cases hs with
    | step h₁ h₂ => cases h₂; exact h₁
  · intro hr
    exact Steps.step hr (Steps.refl _)

/-- The states a wire log can end in from `front`, with the frontier closed under hidden steps
before every line and after the last. Each line is checked by `checkLines`. -/
def hcheckLines (Hd : Hidden σ) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) : List σ → List (Line Lab W Ob) → List σ
  | front, [] => Hd.close n k front
  | front, ln :: lines =>
    hcheckLines Hd n k h M acts view
      (checkLines n h M acts view (Hd.close n k front) [ln]) lines

/-- Sound: every state listed ends a logged behaviour with hidden steps from the frontier. -/
theorem hcheckLines_sound :
    ∀ (lines : List (Line Lab W Ob)) (front : List σ) (s' : σ),
      s' ∈ hcheckLines Hd n k h M acts view front lines →
        ∃ s ∈ front, HSteps Hd.rel (WStep h M acts view) s lines s'
  | [], front, s', hm => by
    obtain ⟨s, hs, hr⟩ := Hd.close_sound hm
    exact ⟨s, hs, .done hr⟩
  | ln :: lines, front, s', hm => by
    obtain ⟨s₁, hs₁, hst⟩ := hcheckLines_sound lines _ s' hm
    obtain ⟨t, ht, hl⟩ := checkLines_sound [ln] _ s₁ hs₁
    obtain ⟨s, hs, hr⟩ := Hd.close_sound ht
    exact ⟨s, hs, .step hr (steps_single.1 hl) hst⟩

theorem hcheckLines_mono {n' k' : Nat} (hn : n ≤ n') (hk : k ≤ k') :
    ∀ (lines : List (Line Lab W Ob)) (front front' : List σ), (∀ s ∈ front, s ∈ front') →
      ∀ s', s' ∈ hcheckLines Hd n k h M acts view front lines →
        s' ∈ hcheckLines Hd n' k' h M acts view front' lines
  | [], _, _, hf, _, hm => Hd.close_mono hn hk hf hm
  | ln :: lines, front, front', hf, s', hm => by
    refine hcheckLines_mono hn hk lines _ _ ?_ s' hm
    exact checkLines_mono hn [ln] _ _ (fun s hs => Hd.close_mono hn hk hf hs)

/-- Complete, for listed handlers and actions and a complete `Hidden`: every logged behaviour
with hidden steps is found with enough fuel. -/
theorem hcheckLines_complete (M : Matcher E W) (hh : ∀ β (c : E β), (h β c).Listed)
    (ha : ∀ l, Listed (acts l)) (hc : Hd.Complete) {s s' : σ} {lines : List (Line Lab W Ob)}
    (hs : HSteps Hd.rel (WStep h M acts view) s lines s') :
    ∃ n k, ∀ front, s ∈ front → s' ∈ hcheckLines Hd n k h M acts view front lines := by
  induction hs with
  | done hr => exact Hd.close_complete hc hr
  | @step s t s₁ s' ln ls h₀ h₁ _ ih =>
    obtain ⟨n₀, k₀, h₀⟩ := Hd.close_complete hc h₀
    obtain ⟨n₁, h₁⟩ := checkLines_complete M hh ha (steps_single.2 h₁)
    obtain ⟨n₂, k₂, ih⟩ := ih
    refine ⟨max n₀ (max n₁ n₂), max k₀ k₂, fun front hf => ?_⟩
    have hn₀ : n₀ ≤ max n₀ (max n₁ n₂) := Nat.le_max_left ..
    have hn₁ : n₁ ≤ max n₀ (max n₁ n₂) :=
      Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
    have hn₂ : n₂ ≤ max n₀ (max n₁ n₂) :=
      Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
    refine hcheckLines_mono hn₂ (Nat.le_max_right k₀ k₂) ls [s₁] _ ?_ s'
      (ih [s₁] (List.mem_singleton_self _))
    intro u hu
    rw [List.mem_singleton] at hu
    subst hu
    have ht : t ∈ Hd.close (max n₀ (max n₁ n₂)) (max k₀ k₂) front :=
      Hd.close_mono hn₀ (Nat.le_max_left k₀ k₂) (fun _ h => h) (h₀ front hf)
    exact checkLines_mono hn₁ [ln] [t] _
      (fun u hu => by rw [List.mem_singleton] at hu; subst hu; exact ht) _
      (h₁ [t] (List.mem_singleton_self _))

variable [DecidableEq σ]

/-- Every closure is closed and no line search gave up. -/
def hexhaustive (Hd : Hidden σ) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) : List σ → List (Line Lab W Ob) → Bool
  | front, [] => Hd.closed n k front
  | front, ln :: lines =>
    Hd.closed n k front && exhaustive n h M acts view (Hd.close n k front) [ln] &&
      hexhaustive Hd n k h M acts view
        (checkLines n h M acts view (Hd.close n k front) [ln]) lines

/-- Exact, when every closure is closed and no search gave up. -/
theorem hcheckLines_exact :
    ∀ (lines : List (Line Lab W Ob)) (front : List σ),
      hexhaustive Hd n k h M acts view front lines = true → ∀ s',
        s' ∈ hcheckLines Hd n k h M acts view front lines ↔
          ∃ s ∈ front, HSteps Hd.rel (WStep h M acts view) s lines s'
  | [], front, hx, s' => by
    refine ⟨hcheckLines_sound [] front s', ?_⟩
    rintro ⟨s, hs, hst⟩
    cases hst with
    | done hr => exact (Hd.close_exact hx s').2 ⟨s, hs, hr⟩
  | ln :: lines, front, hx, s' => by
    simp only [hexhaustive, Bool.and_eq_true] at hx
    refine ⟨hcheckLines_sound _ front s', ?_⟩
    rintro ⟨s, hs, hst⟩
    cases hst with
    | step h₀ h₁ h₂ =>
      refine (hcheckLines_exact lines _ hx.2 s').2 ⟨_, ?_, h₂⟩
      exact (checkLines_exact [ln] _ hx.1.2 _).2
        ⟨_, (Hd.close_exact hx.1.1 _).2 ⟨s, hs, h₀⟩, steps_single.2 h₁⟩

/-- The validator's answer with hidden steps: `none` if a closure is not closed or a search gave
up (more fuel may help), else the end states, exactly (`hverdict_exact`). -/
def hverdict (Hd : Hidden σ) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : Option (List σ) :=
  if hexhaustive Hd n k h M acts view front lines then
    some (hcheckLines Hd n k h M acts view front lines)
  else Option.none

/-- **The verdict with hidden steps is exact**: an empty answer is a rejection. -/
theorem hverdict_exact {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : hverdict Hd n k h M acts view front lines = some ends) (s' : σ) :
    s' ∈ ends ↔ ∃ s ∈ front, HSteps Hd.rel (WStep h M acts view) s lines s' := by
  unfold hverdict at hv
  split at hv
  · cases hv
    exact hcheckLines_exact lines front (by assumption) s'
  · cases hv

end Log

/-! ## The driver theorem with hidden steps -/

section Driver

variable {σ₁ σ₂ : Type}

/-- A simulating driver whose hidden steps the model's hidden steps simulate (zero or more model
steps per driver step) writes only logs the model explains. `H₁` is any relation: it is what the
implementation does between lines, and need not be computable. -/
theorem hsteps_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {H₁ : σ₁ → σ₁ → Prop} {H₂ : σ₂ → σ₂ → Prop} (hH : HiddenSim R H₁ H₂)
    {s₁ s₁' : σ₁} {lines : List (Line Lab W Ob)}
    (hs : HSteps H₁ (WStep h₁ M acts₁ view₁) s₁ lines s₁') :
    ∀ s₂, R s₁ s₂ → ∃ s₂', HSteps H₂ (WStep h₂ M acts₂ view₂) s₂ lines s₂' ∧ R s₁' s₂' := by
  refine hsteps_sim_gen hH (fun t₁ ln t₁' t₂ hR hw => ?_) hs
  obtain ⟨t₂', hst, hR'⟩ := steps_sim hh M ha hv (steps_single.2 hw) t₂ hR
  exact ⟨t₂', steps_single.1 hst, hR'⟩

/-- **The driver theorem with hidden steps.** When the validator answers, it does not reject the
log: some end state it lists is related to the driver's. -/
theorem hverdict_accepts [DecidableEq σ₂] {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {H₁ : σ₁ → σ₁ → Prop} {Hd : Hidden σ₂} (hH : HiddenSim R H₁ Hd.rel)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps H₁ (WStep h₁ M acts₁ view₁) s₁ lines s₁') {n k : Nat} {ends : List σ₂}
    (hver : hverdict Hd n k h₂ M acts₂ view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ := hsteps_sim hh M ha hv hH hs s₂ hR
  exact ⟨s₂', (hverdict_exact hver s₂').2 ⟨s₂, List.mem_singleton_self _, hst⟩, hR'⟩

/-- **The driver's log is accepted** with enough fuel, for listed model handlers and actions and
a complete `Hidden`. -/
theorem hdriver_accepted {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {H₁ : σ₁ → σ₁ → Prop} {Hd : Hidden σ₂} (hH : HiddenSim R H₁ Hd.rel)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l)) (hc : Hd.Complete)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps H₁ (WStep h₁ M acts₁ view₁) s₁ lines s₁') :
    ∃ n k, ∃ s₂' ∈ hcheckLines Hd n k h₂ M acts₂ view₂ [s₂] lines, R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ := hsteps_sim hh M ha hv hH hs s₂ hR
  obtain ⟨n, k, hn⟩ := hcheckLines_complete M hl hla hc hst
  exact ⟨n, k, s₂', hn [s₂] (List.mem_singleton_self _), hR'⟩

end Driver

end Prog

end Composed
