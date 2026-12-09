import Composed.EffectReplay
import Composed.EffectFrame
import TypedTLA.Trace

/-!
# Hidden steps at the effect boundary

An implementation takes steps its log does not record: internal actions, timers, background
work. The validator's frontier must be closed under them, or it rejects a correct log.

* A **gap** is a relation `G` on states: what may happen where the log says nothing. `Reach H`
  is any number of steps of a hidden relation `H`; `ReachK H k` is at most `k` of them.
  `HSteps G r` is a behaviour of lines of `r` with a gap before each line and after the last.
  A line itself never stutters. With the gap `Eq` it is `Steps` (`hsteps_eq`).
* **Hidden steps inside an action.** An action at the effect boundary spans several operations,
  and the implementation runs between them, and between the last operation and the moment the
  line's observation is taken. `Handler.hid G h` is `h` with a gap before every operation, and
  `trail g x` is `x` with a gap before its end. `WStepIn G h M acts view` is a line with both:
  a logged run under `Handler.hid G h`, a gap, and then the observation. The log of an
  implementation with hidden steps is `HSteps G (WStepIn G h M acts view)`: gaps before each
  operation, before each observation, and between lines. When the gap does not change the view
  the trailing gap commutes with the observation and adds nothing (`wStepIn_view`,
  `hstepsIn_iff_of_view`).
* A `Member` is a membership test on states, sound up to a preorder `eqv` (default `Eq`):
  decidable equality is one instance (`Member.dec`), a decidable relation the model respects is
  another (`Member.ofRel`), and none is needed when hidden steps terminate (`Member.never`). A
  `Hidden` packages a hidden relation that respects `eqv` with a fuelled successor function, a
  gave-up flag and a `Member`. `Hidden.close` is a breadth-first closure. It lists only
  reachable states (`close_sound`) and, when saturated, a state that stands for each reachable
  one (`close_complete_up`). For `eqv := Eq` it is exact for `ReachK` when no search gave up
  (`closeK_exact`) and for `Reach` when it is also saturated (`close_exact`), and for a test that
  finds every member it lists each state once (`close_nodup`). For a symmetric `eqv` and
  `Member.ofRel` no two listed states are equivalent (`close_pairwise`).
* A `Closer` is a gap with a closure the validator can run, exact up to `eqv`. `gverdict` closes
  the frontier before every line and after the last; with `Closer.handler` as the model's handler
  and `Closer.acts` as its actions it also closes before every operation and before every
  observation. It is sound (`gcheckLines_sound`, `gverdict_sound_in`), complete up to `eqv` when
  it answers (`gverdict_complete`, `gverdict_complete_in`), and for `eqv := Eq` exact
  (`gverdict_exact`, `gverdict_exact_in`). `hverdict` is the instance for `Reach`: it answers
  only when the hidden reach of every frontier is finite up to `eqv`. `hverdictK` is the
  instance for `ReachK`: it answers whenever no search gave up, and is exact for at most `k`
  hidden steps per gap. `hverdictIn`, `hverdictKIn` are the two with hidden steps inside actions.
* `gverdict_accepts`, `gverdict_accepts_in`, `gverdict_accepts_up`, **the driver theorem with
  hidden steps**: if the model's gap simulates the driver's (`GapSim`; from `HiddenSim` for
  `Reach`, from `HiddenSim1` for `ReachK`, from a simulation by at most `m` steps for `ReachK`
  with `m * k`: `reachK_sim_mul`), a simulating driver's log is never rejected, with hidden
  steps between lines and inside actions. `hdriver_accepted`, `hdriverIn_accepted`,
  `hdriverKIn_accepted`: it is accepted with enough fuel, for a `Hidden` with `eqv := Eq`.
* `hsteps_iff_frontier`, `hsteps_iff_witness`, `hsteps_iff_conforms`: **the correspondence with
  Typed TLA's trace calculus** (`formal/TypedTLA/TypedTLA/Trace.lean`). For the labelled system
  `lineSystem` whose unlabelled steps are the hidden relation and whose labelled steps are the
  lines, a log with hidden steps between lines is accepted from an initial state exactly if
  Typed TLA has a witness path for one unlabelled observation followed by the log's lines with
  some number of unlabelled observations before each and after the last.
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

/-! ## Gaps -/

/-- A run of `r` steps as a finite chain of states. -/
theorem reach_chain {S : Type} {r : S → S → Prop} {s t : S} (h : Reach r s t) :
    ∃ (n : Nat) (c : Nat → S), c 0 = s ∧ c n = t ∧ ∀ j, j < n → r (c j) (c (j + 1)) := by
  induction h with
  | refl s => exact ⟨0, fun _ => s, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | @step s t u h₁ _ ih =>
    obtain ⟨n, c, h0, hn, hc⟩ := ih
    refine ⟨n + 1, fun j => match j with | 0 => s | j + 1 => c j, rfl, hn, fun j hj => ?_⟩
    cases j with
    | zero => simpa [h0] using h₁
    | succ j => exact hc j (by omega)

/-- Every state of a chain of `r` steps is reached from its first. -/
theorem chain_reach {S : Type} {r : S → S → Prop} {n : Nat} (c : Nat → S)
    (hc : ∀ j, j < n → r (c j) (c (j + 1))) : ∀ j, j ≤ n → Reach r (c 0) (c j)
  | 0, _ => .refl _
  | j + 1, hj => (chain_reach c hc j (by omega)).trans (.step (hc j (by omega)) (.refl _))

/-- At most `k` steps of `r`. -/
inductive ReachK {S : Type} (r : S → S → Prop) : Nat → S → S → Prop
  | refl (k : Nat) (s : S) : ReachK r k s s
  | step {k : Nat} {s t u : S} (h₁ : r s t) (h₂ : ReachK r k t u) : ReachK r (k + 1) s u

theorem ReachK.reach {S : Type} {r : S → S → Prop} {k : Nat} {s t : S} (h : ReachK r k s t) :
    Reach r s t := by
  induction h with
  | refl _ _ => exact Reach.refl _
  | step h _ ih => exact Reach.step h ih

theorem ReachK.mono {S : Type} {r r' : S → S → Prop} (hrr : ∀ s t, r s t → r' s t) {k : Nat}
    {s t : S} (h : ReachK r k s t) : ∀ {k' : Nat}, k ≤ k' → ReachK r' k' s t := by
  induction h with
  | refl _ _ => intro k' _; exact ReachK.refl _ _
  | @step k _ _ _ h _ ih =>
    intro k' hk
    cases k' with
    | zero => exact absurd hk (Nat.not_succ_le_zero k)
    | succ k' => exact ReachK.step (hrr _ _ h) (ih (Nat.le_of_succ_le_succ hk))

theorem reach_iff_reachK {S : Type} {r : S → S → Prop} {s t : S} :
    Reach r s t ↔ ∃ k, ReachK r k s t := by
  constructor
  · intro h
    induction h with
    | refl s => exact ⟨0, ReachK.refl _ _⟩
    | step h _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, ReachK.step h hk⟩
  · rintro ⟨k, hk⟩
    exact hk.reach

/-- At most `k` hidden steps of the handler's state are as many hidden steps of the world. -/
theorem reachK_world {ρ τ : Type} {H : τ → τ → Prop} {k : Nat} {t t' : τ}
    (hr : ReachK H k t t') (r : ρ) : ReachK (World (ρ := ρ) H) k (r, t) (r, t') := by
  induction hr with
  | refl k t => exact ReachK.refl _ _
  | @step _ _ t _ h _ ih => exact ReachK.step (t := (r, t)) ⟨rfl, h⟩ ih

/-- Hidden steps of the handler's state are hidden steps of the world: `reachK_world` at some
bound. -/
theorem reach_world {ρ τ : Type} {H : τ → τ → Prop} {t t' : τ} (hr : Reach H t t') (r : ρ) :
    Reach (World (ρ := ρ) H) (r, t) (r, t') :=
  let ⟨_, hk⟩ := reach_iff_reachK.1 hr
  (reachK_world hk r).reach

/-- A behaviour of lines of `r`, with a gap (`G`) before each line and after the last. -/
inductive HSteps.{v} {S : Type} {L : Type v} (G : S → S → Prop) (r : S → L → S → Prop) :
    S → List L → S → Prop
  | done {s s' : S} (h : G s s') : HSteps G r s [] s'
  | step {s t s₁ s' : S} {l : L} {ls : List L} (h₀ : G s t) (h₁ : r t l s₁)
      (h₂ : HSteps G r s₁ ls s') : HSteps G r s (l :: ls) s'

section Generic

universe v

variable {S S₁ S₂ : Type} {L : Type v}

/-- A behaviour with no hidden step is one with hidden steps, for a reflexive gap. -/
theorem hsteps_of_steps {G : S → S → Prop} (hG : ∀ s, G s s) {r : S → L → S → Prop} {s s' : S}
    {ls : List L} (hs : Steps r s ls s') : HSteps G r s ls s' := by
  induction hs with
  | refl s => exact .done (hG s)
  | step h₁ _ ih => exact .step (hG _) h₁ ih

/-- With the empty gap, `HSteps` is `Steps`. -/
theorem hsteps_eq {r : S → L → S → Prop} {s s' : S} {ls : List L} :
    HSteps Eq r s ls s' ↔ Steps r s ls s' := by
  refine ⟨fun hs => ?_, hsteps_of_steps fun _ => rfl⟩
  induction hs with
  | done h => cases h; exact Steps.refl _
  | step h₀ h₁ _ ih => cases h₀; exact Steps.step h₁ ih

/-- With no hidden relation, `HSteps` is `Steps`. -/
theorem hsteps_none {r : S → L → S → Prop} {s s' : S} {ls : List L} :
    HSteps (Reach fun _ _ => False) r s ls s' ↔ Steps r s ls s' := by
  refine ⟨fun hs => ?_, hsteps_of_steps Reach.refl⟩
  induction hs with
  | done h => cases h with
    | refl => exact Steps.refl _
    | step h _ => exact h.elim
  | step h₀ h₁ _ ih => cases h₀ with
    | refl => exact Steps.step h₁ ih
    | step h _ => exact h.elim

theorem HSteps.mono {G G' : S → S → Prop} {r r' : S → L → S → Prop}
    (hG : ∀ s t, G s t → G' s t) (hr : ∀ s l t, r s l t → r' s l t) {s s' : S} {ls : List L}
    (hs : HSteps G r s ls s') : HSteps G' r' s ls s' := by
  induction hs with
  | done h => exact .done (hG _ _ h)
  | step h₀ h₁ _ ih => exact .step (hG _ _ h₀) (hr _ _ _ h₁) ih

/-- A behaviour with hidden steps is a path of hidden steps and line steps. -/
theorem hsteps_reach_gen {H : S → S → Prop} {r : S → L → S → Prop} {s s' : S} {ls : List L}
    (hs : HSteps (Reach H) r s ls s') : Reach (fun t t' => H t t' ∨ ∃ l, r t l t') s s' := by
  induction hs with
  | done h => exact h.mono fun _ _ => Or.inl
  | step h₀ h₁ _ ih =>
    exact (h₀.mono fun _ _ => Or.inl).trans (Reach.step (Or.inr ⟨_, h₁⟩) ih)

/-- Every gap on the left is matched by a gap on the right, from related states. -/
def GapSim (R : S₁ → S₂ → Prop) (G₁ : S₁ → S₁ → Prop) (G₂ : S₂ → S₂ → Prop) : Prop :=
  ∀ s₁ s₁' s₂, R s₁ s₂ → G₁ s₁ s₁' → ∃ s₂', G₂ s₂ s₂' ∧ R s₁' s₂'

/-- Every hidden step on the left is matched by zero or more hidden steps on the right: a
stutter (zero) is allowed. -/
def HiddenSim (R : S₁ → S₂ → Prop) (H₁ : S₁ → S₁ → Prop) (H₂ : S₂ → S₂ → Prop) : Prop :=
  GapSim R H₁ (Reach H₂)

/-- Every hidden step on the left is matched by at most one hidden step on the right. -/
def HiddenSim1 (R : S₁ → S₂ → Prop) (H₁ : S₁ → S₁ → Prop) (H₂ : S₂ → S₂ → Prop) : Prop :=
  ∀ s₁ s₁' s₂, R s₁ s₂ → H₁ s₁ s₁' → ∃ s₂', (H₂ s₂ s₂' ∨ s₂' = s₂) ∧ R s₁' s₂'

theorem HiddenSim1.sim {R : S₁ → S₂ → Prop} {H₁ : S₁ → S₁ → Prop} {H₂ : S₂ → S₂ → Prop}
    (hH : HiddenSim1 R H₁ H₂) : HiddenSim R H₁ H₂ := by
  intro s₁ s₁' s₂ hR h
  obtain ⟨s₂', hs, hR'⟩ := hH _ _ _ hR h
  rcases hs with hs | rfl
  · exact ⟨s₂', Reach.step hs (Reach.refl _), hR'⟩
  · exact ⟨s₂', Reach.refl _, hR'⟩

/-- A reflexive, transitive gap that matches every step matches every path. -/
theorem gapSim_reach {R : S₁ → S₂ → Prop} {H₁ : S₁ → S₁ → Prop} {G₂ : S₂ → S₂ → Prop}
    (hrefl : ∀ s, G₂ s s) (htrans : ∀ s t u, G₂ s t → G₂ t u → G₂ s u) (hG : GapSim R H₁ G₂) :
    GapSim R (Reach H₁) G₂ := by
  intro s₁ s₁' s₂ hR h
  induction h generalizing s₂ with
  | refl s => exact ⟨s₂, hrefl _, hR⟩
  | step h _ ih =>
    obtain ⟨t₂, ht, hR'⟩ := hG _ _ _ hR h
    obtain ⟨s₂', hs, hR''⟩ := ih t₂ hR'
    exact ⟨s₂', htrans _ _ _ ht hs, hR''⟩

/-- `gapSim_reach` for hidden steps of the model: the gap is `Reach H₂`. -/
theorem reach_sim {R : S₁ → S₂ → Prop} {H₁ : S₁ → S₁ → Prop} {H₂ : S₂ → S₂ → Prop}
    (hH : HiddenSim R H₁ H₂) : GapSim R (Reach H₁) (Reach H₂) :=
  gapSim_reach Reach.refl (fun _ _ _ => Reach.trans) hH

/-- Bounded gaps simulate when each hidden step is matched by at most one. -/
theorem reachK_sim {R : S₁ → S₂ → Prop} {H₁ : S₁ → S₁ → Prop} {H₂ : S₂ → S₂ → Prop}
    (hH : HiddenSim1 R H₁ H₂) (k : Nat) : GapSim R (ReachK H₁ k) (ReachK H₂ k) := by
  intro s₁ s₁' s₂ hR h
  induction h generalizing s₂ with
  | refl k s => exact ⟨s₂, ReachK.refl _ _, hR⟩
  | step h _ ih =>
    obtain ⟨t₂, ht, hR'⟩ := hH _ _ _ hR h
    obtain ⟨s₂', hs, hR''⟩ := ih t₂ hR'
    rcases ht with ht | rfl
    · exact ⟨s₂', ReachK.step ht hs, hR''⟩
    · exact ⟨s₂', hs.mono (fun _ _ h => h) (Nat.le_succ _), hR''⟩

theorem ReachK.trans {r : S → S → Prop} {a b : Nat} {s t u : S} (h₁ : ReachK r a s t)
    (h₂ : ReachK r b t u) : ReachK r (a + b) s u := by
  induction h₁ with
  | refl _ _ => exact h₂.mono (fun _ _ h => h) (Nat.le_add_left ..)
  | @step k _ _ _ h _ ih =>
    rw [Nat.add_right_comm]
    exact ReachK.step h (ih h₂)

/-- **Bounded gaps simulate with a multiplier.** If each hidden step on the left is matched by
at most `m` on the right, then at most `k` on the left are matched by at most `m * k` on the
right. `reachK_sim` is the case `m = 1`; a driver whose one background step is a batch of at
most `m` model steps is the general case. -/
theorem reachK_sim_mul {R : S₁ → S₂ → Prop} {H₁ : S₁ → S₁ → Prop} {H₂ : S₂ → S₂ → Prop}
    {m : Nat} (hH : GapSim R H₁ (ReachK H₂ m)) (k : Nat) :
    GapSim R (ReachK H₁ k) (ReachK H₂ (m * k)) := by
  intro s₁ s₁' s₂ hR h
  induction h generalizing s₂ with
  | refl k s => exact ⟨s₂, ReachK.refl _ _, hR⟩
  | @step k _ _ _ h _ ih =>
    obtain ⟨t₂, ht, hR'⟩ := hH _ _ _ hR h
    obtain ⟨s₂', hs, hR''⟩ := ih t₂ hR'
    refine ⟨s₂', ?_, hR''⟩
    rw [Nat.mul_succ, Nat.add_comm]
    exact ht.trans hs

/-- A gap that is transitive absorbs a gap before a behaviour. -/
theorem HSteps.gap_trans {G : S → S → Prop} (ht : ∀ s t u, G s t → G t u → G s u)
    {r : S → L → S → Prop} {u s s' : S} {ls : List L} (hg : G u s) (hs : HSteps G r s ls s') :
    HSteps G r u ls s' := by
  cases hs with
  | done h => exact .done (ht _ _ _ hg h)
  | step h₀ h₁ h₂ => exact .step (ht _ _ _ hg h₀) h₁ h₂

theorem gapSim_refl (G : S → S → Prop) : GapSim Eq G G :=
  fun _ s₁' _ hR hg => ⟨s₁', hR ▸ hg, rfl⟩

/-- Simulation of lines and of gaps carries behaviours with hidden steps. -/
theorem hsteps_sim_gen {R : S₁ → S₂ → Prop} {G₁ : S₁ → S₁ → Prop} {G₂ : S₂ → S₂ → Prop}
    {r₁ : S₁ → L → S₁ → Prop} {r₂ : S₂ → L → S₂ → Prop} (hG : GapSim R G₁ G₂)
    (hr : ∀ s₁ l s₁' s₂, R s₁ s₂ → r₁ s₁ l s₁' → ∃ s₂', r₂ s₂ l s₂' ∧ R s₁' s₂')
    {s₁ s₁' : S₁} {ls : List L} (hs : HSteps G₁ r₁ s₁ ls s₁') :
    ∀ s₂, R s₁ s₂ → ∃ s₂', HSteps G₂ r₂ s₂ ls s₂' ∧ R s₁' s₂' := by
  induction hs with
  | done h =>
    intro s₂ hR
    obtain ⟨s₂', hs, hR'⟩ := hG _ _ s₂ hR h
    exact ⟨s₂', .done hs, hR'⟩
  | step h₀ h₁ _ ih =>
    intro s₂ hR
    obtain ⟨t₂, ht, hR₁⟩ := hG _ _ s₂ hR h₀
    obtain ⟨u₂, hu, hR₂⟩ := hr _ _ _ _ hR₁ h₁
    obtain ⟨s₂', hs, hR₃⟩ := ih u₂ hR₂
    exact ⟨s₂', .step ht hu hs, hR₃⟩

/-! ## Typed TLA's trace calculus: unlabelled observations -/

/-- An observation with no label that constrains nothing: one hidden step, or a stutter. -/
def unlabelled (S L : Type) : TypedTLA.Observation S L := ⟨fun _ => True, none⟩

/-- The hidden closure of a frontier `F` is Typed TLA's frontier after some number of
unlabelled, unconstrained observations, in a system whose unlabelled steps are the hidden
ones. -/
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

theorem frontierFrom_append {S Lab : Type} (M : TypedTLA.LabeledSystem S Lab) (F : S → Prop)
    (xs ys : List (TypedTLA.Observation S Lab)) :
    TypedTLA.frontierFrom M F (xs ++ ys) =
      TypedTLA.frontierFrom M (TypedTLA.frontierFrom M F xs) ys := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, TypedTLA.frontierFrom, ih]

end Generic

/-! ## Hidden steps of a handled system -/

variable {E : Type → Type} {σ ε α : Type} {W : Type} [DecidableEq W] {Lab Ob : Type}
  [DecidableEq Ob]

/-- **Accepted logs stay in the checked state space**, when the checker explores the hidden
steps as well as the actions. -/
theorem hsteps_reach {H : σ → σ → Prop} {h : Handler E σ ε} {M : Matcher E W}
    {acts : Lab → Prog E σ ε α} {view : σ → Ob} {s s' : σ} {lines : List (Line Lab W Ob)}
    (hs : HSteps (Reach H) (WStep h M acts view) s lines s') :
    Reach (fun t t' => H t t' ∨ ∃ l, (handle h (acts l)).toTransition t t') s s' := by
  refine (hsteps_reach_gen hs).mono ?_
  rintro t t' (hH | ⟨ln, hw⟩)
  · exact Or.inl hH
  · obtain ⟨tr, a, hr⟩ := wStep_lStep hw
    exact Or.inr ⟨_, a, run_of_runL hr⟩

/-! ## The correspondence with Typed TLA's trace calculus -/

/-- The labelled system of a log with hidden steps. Its unlabelled steps are the hidden relation
`H` only, not every step of the system: an unlabelled observation must not let a logged action
happen unlogged. Its steps labelled `(lab, ops)` are the good runs of action `lab` that perform
`ops`. -/
def lineSystem (init : σ → Prop) (H : σ → σ → Prop) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) : TypedTLA.LabeledSystem σ (Lab × List W) where
  init := init
  nextLabel
    | none => H
    | some l => fun s s' => ∃ tr a, l.2 = tr.map M.enc ∧ RunL h (acts l.1) s tr (.ok a s')

/-- A line as a Typed TLA observation: its label is the action and its operations, and it
matches the states the line's observation accepts. -/
def lineObs (view : σ → Ob) (ln : Line Lab W Ob) : TypedTLA.Observation σ (Lab × List W) :=
  ⟨fun s' => ln.accepts view s' = true, some (ln.lab, ln.ops)⟩

/-- The observation lists of a log of lines: each line's observation, with any number of
unlabelled observations before each and after the last. Hidden steps leave no entry in the log;
in Typed TLA's calculus each is an unlabelled observation, so a log stands for all its
paddings. -/
inductive Padded (view : σ → Ob) :
    List (Line Lab W Ob) → List (TypedTLA.Observation σ (Lab × List W)) → Prop
  | nil (k : Nat) : Padded view [] (List.replicate k (unlabelled σ (Lab × List W)))
  | cons (k : Nat) {ln : Line Lab W Ob} {lines : List (Line Lab W Ob)}
      {obs : List (TypedTLA.Observation σ (Lab × List W))} (hp : Padded view lines obs) :
      Padded view (ln :: lines)
        (List.replicate k (unlabelled σ (Lab × List W)) ++ lineObs view ln :: obs)

/-- **Logs with hidden steps are Typed TLA frontiers.** From a frontier `F`, the states a log
with hidden steps can end in are exactly the states of `TypedTLA.frontierFrom` (the frontier
simulation of `Trace.lean`, Definition 5.2, started from `F`) for `lineSystem` over some padding
of the log's lines with unlabelled observations. This is a statement about `frontierFrom` from
an arbitrary frontier, and does not mention `init`; `hsteps_iff_witness` is the form from the
initial states, which is Theorem 5.1's `WitnessPath`. -/
theorem hsteps_iff_frontier (init : σ → Prop) (H : σ → σ → Prop) (h : Handler E σ ε)
    (M : Matcher E W) (acts : Lab → Prog E σ ε α) (view : σ → Ob)
    (lines : List (Line Lab W Ob)) (F : σ → Prop) (s' : σ) :
    (∃ s, F s ∧ HSteps (Reach H) (WStep h M acts view) s lines s') ↔
      ∃ obs, Padded view lines obs ∧
        TypedTLA.frontierFrom (lineSystem init H h M acts) F obs s' := by
  induction lines generalizing F with
  | nil =>
    constructor
    · rintro ⟨s, hF, hs⟩
      cases hs with
      | done hr =>
        obtain ⟨k, hk⟩ := (reach_iff_unlabelled (lineSystem init H h M acts) F s').1 ⟨s, hF, hr⟩
        exact ⟨_, .nil k, hk⟩
    · rintro ⟨obs, hp, hf⟩
      cases hp with
      | nil k =>
        obtain ⟨s, hF, hr⟩ :=
          (reach_iff_unlabelled (lineSystem init H h M acts) F s').2 ⟨k, hf⟩
        exact ⟨s, hF, .done hr⟩
  | cons ln lines ih =>
    constructor
    · rintro ⟨s, hF, hs⟩
      cases hs with
      | @step _ t s₁ _ _ _ h₀ h₁ h₂ =>
        obtain ⟨k, hk⟩ := (reach_iff_unlabelled (lineSystem init H h M acts) F t).1 ⟨s, hF, h₀⟩
        obtain ⟨tr, a, hw, hr, hacc⟩ := h₁
        obtain ⟨obs, hp, hf⟩ := (ih (TypedTLA.frontierStep (lineSystem init H h M acts)
          (TypedTLA.frontierFrom (lineSystem init H h M acts) F
            (List.replicate k (unlabelled σ (Lab × List W)))) (lineObs view ln))).1
          ⟨s₁, ⟨hacc, t, hk, tr, a, hw, hr⟩, h₂⟩
        refine ⟨_, .cons k hp, ?_⟩
        rw [frontierFrom_append]
        exact hf
    · rintro ⟨obs, hp, hf⟩
      cases hp with
      | @cons k _ _ obs' hp =>
        rw [frontierFrom_append] at hf
        obtain ⟨s₁, ⟨hacc, t, hk, tr, a, hw, hr⟩, h₂⟩ := (ih _).2 ⟨obs', hp, hf⟩
        obtain ⟨s, hF, h₀⟩ :=
          (reach_iff_unlabelled (lineSystem init H h M acts) F t).2 ⟨k, hk⟩
        exact ⟨s, hF, .step h₀ ⟨tr, a, hw, hr, hacc⟩ h₂⟩

/-- **Logs with hidden steps are Typed TLA witness paths** (Theorem 5.1 of `Trace.lean`). A
log with hidden steps is accepted from an initial state, ending in `s'`, exactly if some padding
of its lines, after one unlabelled observation of the initial state, has a `WitnessPath` of
`lineSystem` that ends in `s'`. -/
theorem hsteps_iff_witness (init : σ → Prop) (H : σ → σ → Prop) (h : Handler E σ ε)
    (M : Matcher E W) (acts : Lab → Prog E σ ε α) (view : σ → Ob)
    (lines : List (Line Lab W Ob)) (s' : σ) :
    (∃ s, init s ∧ HSteps (Reach H) (WStep h M acts view) s lines s') ↔
      ∃ obs, Padded view lines obs ∧
        TypedTLA.WitnessPath (lineSystem init H h M acts)
          (unlabelled σ (Lab × List W) :: obs) s' := by
  have hF : ∀ obs, TypedTLA.frontier (lineSystem init H h M acts)
      (unlabelled σ (Lab × List W) :: obs) s' ↔
        TypedTLA.frontierFrom (lineSystem init H h M acts) init obs s' := by
    intro obs
    have : (fun s => (lineSystem init H h M acts).init s ∧
        (unlabelled σ (Lab × List W)).matchesState s) = init := by
      funext s
      exact propext ⟨fun hs => hs.1, fun hs => ⟨hs, trivial⟩⟩
    show TypedTLA.frontierFrom _ _ obs s' ↔ _
    rw [this]
  rw [hsteps_iff_frontier init H h M acts view lines init s']
  constructor
  · rintro ⟨obs, hp, hf⟩
    exact ⟨obs, hp, (TypedTLA.frontier_mem_iff_witness _ _ _).1 ((hF obs).2 hf)⟩
  · rintro ⟨obs, hp, hw⟩
    exact ⟨obs, hp, (hF obs).1 ((TypedTLA.frontier_mem_iff_witness _ _ _).2 hw)⟩

/-- **A log with hidden steps is accepted from an initial state exactly if a padding of it
conforms** (`TypedTLA.Conforms`). -/
theorem hsteps_iff_conforms (init : σ → Prop) (H : σ → σ → Prop) (h : Handler E σ ε)
    (M : Matcher E W) (acts : Lab → Prog E σ ε α) (view : σ → Ob)
    (lines : List (Line Lab W Ob)) :
    (∃ s s', init s ∧ HSteps (Reach H) (WStep h M acts view) s lines s') ↔
      ∃ obs, Padded view lines obs ∧
        TypedTLA.Conforms (lineSystem init H h M acts) (unlabelled σ (Lab × List W) :: obs) := by
  constructor
  · rintro ⟨s, s', hi, hs⟩
    obtain ⟨obs, hp, hw⟩ := (hsteps_iff_witness init H h M acts view lines s').1 ⟨s, hi, hs⟩
    exact ⟨obs, hp, s', hw⟩
  · rintro ⟨obs, hp, s', hw⟩
    obtain ⟨s, hi, hs⟩ := (hsteps_iff_witness init H h M acts view lines s').2 ⟨obs, hp, hw⟩
    exact ⟨s, s', hi, hs⟩

/-! ## Logged runs of binds and returns -/

section RunLemmas

variable {h : Handler E σ ε}

-- `runL_act_iff` lives in `EffectFrame`.

theorem runL_ret {α : Type} {a : α} {s : σ} : RunL h (.act (Act.pure a)) s [] (.ok a s) :=
  .act (Act.run_pure.2 rfl)

theorem runL_ret_iff {α : Type} {a : α} {s : σ} {tr : List (Event E)} {o : Out σ ε α} :
    RunL h (.act (Act.pure a)) s tr o ↔ tr = [] ∧ o = .ok a s := by
  rw [runL_act_iff, Act.run_pure]

/-- A run that ends well, then a return. -/
theorem runL_then_ret {α β : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s s' : σ}
    {tr : List (Event E)} {a : α} {b : β} (hx : RunL h x s tr (.ok a s'))
    (hf : f a = .act (Act.pure b)) : RunL h (.bind x f) s tr (.ok b s') := by
  have := RunL.bindOk (f := f) hx (hf ▸ runL_ret (h := h))
  rwa [List.append_nil] at this

/-- A run that ends well, then a return: the only way such a bind ends well. -/
theorem runL_then_ret_iff {α β : Type} {x : Prog E σ ε α} {g : α → β} {s s' : σ}
    {tr : List (Event E)} {b : β} :
    RunL h (.bind x fun a => .act (Act.pure (g a))) s tr (.ok b s') ↔
      ∃ a, g a = b ∧ RunL h x s tr (.ok a s') := by
  rw [runL_bind_iff]
  constructor
  · rintro (⟨a, s₁, tr₁, tr₂, hx, hf, rfl⟩ | ⟨e, s₁, -, he⟩)
    · obtain ⟨rfl, he⟩ := runL_ret_iff.1 hf
      cases he
      rw [List.append_nil]
      exact ⟨a, rfl, hx⟩
    · cases he
  · rintro ⟨a, rfl, hx⟩
    exact Or.inl ⟨a, s', tr, [], hx, runL_ret, (List.append_nil _).symm⟩

end RunLemmas

theorem psim_ret {σ₁ σ₂ : Type} {R : σ₁ → σ₂ → Prop} {β : Type} (b : β) :
    PSim (E := E) (ε := ε) R (.act (Act.pure b)) (.act (Act.pure b)) := by
  refine PSim.act fun s₁ s₂ o₁ hR ho => ?_
  rw [Act.run_pure] at ho; subst ho
  exact ⟨.ok b s₂, Act.run_pure.2 rfl, rfl, hR⟩

/-- Logged runs move along outcome inclusion, good or failed. -/
theorem runL_within {h₁ h₂ : Handler E σ ε} (hw : Within h₁ h₂) {α : Type} {x : Prog E σ ε α}
    {s : σ} {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h₁ x s tr o) : RunL h₂ x s tr o := by
  induction hr with
  | act hx => exact .act hx
  | op hc => exact .op (hw _ _ _ _ hc)
  | bindOk _ _ ih₁ ih₂ => exact .bindOk ih₁ ih₂
  | bindErr _ ih => exact .bindErr ih
  | loop _ ih => exact .loop ih

theorem wStep_within {h₁ h₂ : Handler E σ ε} (hw : Within h₁ h₂) {M : Matcher E W}
    {acts : Lab → Prog E σ ε α} {view : σ → Ob} {s s' : σ} {ln : Line Lab W Ob}
    (hs : WStep h₁ M acts view s ln s') : WStep h₂ M acts view s ln s' :=
  let ⟨tr, a, hw', hr, hacc⟩ := hs
  ⟨tr, a, hw', runL_within hw hr, hacc⟩

theorem steps_single.{u, v} {S : Type u} {L : Type v} {r : S → L → S → Prop} {s s' : S} {l : L} :
    Steps r s [l] s' ↔ r s l s' := by
  constructor
  · intro hs
    cases hs with
    | step h₁ h₂ => cases h₂; exact h₁
  · intro hr
    exact Steps.step hr (Steps.refl _)

/-- One line of a simulating driver is a line of the model, from related states. -/
theorem wStep_sim {σ₁ σ₂ : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {s₁ s₁' : σ₁} {ln : Line Lab W Ob} (hw : WStep h₁ M acts₁ view₁ s₁ ln s₁') {s₂ : σ₂}
    (hR : R s₁ s₂) : ∃ s₂', WStep h₂ M acts₂ view₂ s₂ ln s₂' ∧ R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ := steps_sim hh M ha hv (steps_single.2 hw) s₂ hR
  exact ⟨s₂', steps_single.1 hst, hR'⟩

/-! ## Hidden steps inside an action -/

/-- A gap as a step of the step layer. It moves to a state of `list s`, which the evaluator
enumerates; where `ok s` does not hold it may also move to any state the gap `G` allows, a
choice over a predicate, on which the evaluator gives up. So the evaluator always finds the
listed states, and it gives up exactly where the list is not known to be all of `G`. -/
def gapAct (G : σ → σ → Prop) (ok : σ → Bool) (list : σ → List σ) : Act σ ε Unit :=
  Act.bind (Act.pick (.list [true, false])) fun b => .step fun s =>
    if b then .list ((list s).map (Out.ok ()))
    else if ok s then .list [] else .pred fun o => ∃ s', o = .ok () s' ∧ G s s'

theorem run_gapAct {G : σ → σ → Prop} {ok : σ → Bool} {list : σ → List σ} {s : σ}
    {o : Out σ ε Unit} :
    (gapAct G ok list).Run s o ↔
      (∃ s', s' ∈ list s ∧ o = .ok () s') ∨ (ok s = false ∧ ∃ s', o = .ok () s' ∧ G s s') := by
  unfold gapAct
  rw [Act.run_pick_bind]
  constructor
  · rintro ⟨b, -, hr⟩
    rw [Act.run_step] at hr
    cases b with
    | true =>
      simp only [ite_true, Dom.mem_list, List.mem_map] at hr
      obtain ⟨s', hm, rfl⟩ := hr
      exact Or.inl ⟨s', hm, rfl⟩
    | false =>
      by_cases hok : ok s = true
      · simp [hok] at hr
      · simp only [Bool.false_eq_true, ite_false, hok, Dom.mem_pred] at hr
        exact Or.inr ⟨by simpa using hok, hr⟩
  · rintro (⟨s', hm, rfl⟩ | ⟨hok, hg⟩)
    · refine ⟨true, by simp, Act.run_step.2 ?_⟩
      simp only [ite_true, Dom.mem_list, List.mem_map]
      exact ⟨s', hm, rfl⟩
    · refine ⟨false, by simp, Act.run_step.2 ?_⟩
      simp only [Bool.false_eq_true, ite_false, hok, Dom.mem_pred]
      exact hg

/-- Every run of `g` is a step of the gap `G`. -/
def GapSound (g : Act σ ε Unit) (G : σ → σ → Prop) : Prop :=
  ∀ s o, g.Run s o → ∃ s', o = .ok () s' ∧ G s s'

/-- The runs of `g` are the gap `G`. -/
def IsGap (g : Act σ ε Unit) (G : σ → σ → Prop) : Prop :=
  ∀ s o, g.Run s o ↔ ∃ s', o = .ok () s' ∧ G s s'

theorem IsGap.sound {g : Act σ ε Unit} {G : σ → σ → Prop} (hg : IsGap g G) : GapSound g G :=
  fun s o ho => (hg s o).1 ho

theorem gapSound_gapAct {G : σ → σ → Prop} {ok : σ → Bool} {list : σ → List σ}
    (hs : ∀ s s', s' ∈ list s → G s s') : GapSound (ε := ε) (gapAct G ok list) G := by
  intro s o ho
  rcases run_gapAct.1 ho with ⟨s', hm, rfl⟩ | ⟨-, hg⟩
  · exact ⟨s', rfl, hs s s' hm⟩
  · exact hg

theorem isGap_gapAct {G : σ → σ → Prop} {ok : σ → Bool} {list : σ → List σ}
    (hs : ∀ s s', s' ∈ list s → G s s')
    (he : ∀ s s', ok s = true → G s s' → s' ∈ list s) : IsGap (ε := ε) (gapAct G ok list) G := by
  intro s o
  refine ⟨gapSound_gapAct hs s o, ?_⟩
  rintro ⟨s', rfl, hg⟩
  by_cases hok : ok s = true
  · exact run_gapAct.2 (Or.inl ⟨s', he s s' hok hg, rfl⟩)
  · exact run_gapAct.2 (Or.inr ⟨by simpa using hok, s', rfl, hg⟩)

/-- The gap `G` as a step, as a specification: nothing is listed. -/
def gapS (G : σ → σ → Prop) : Act σ ε Unit := gapAct G (fun _ => false) fun _ => []

theorem isGap_gapS (G : σ → σ → Prop) : IsGap (ε := ε) (gapS G) G :=
  isGap_gapAct (fun _ _ h => by cases h) (fun _ _ h => by cases h)

/-- `h` with the step `g` before every operation. -/
def _root_.Composed.Handler.hidden (g : Act σ ε Unit) (h : Handler E σ ε) : Handler E σ ε :=
  fun β c => Act.bind g fun _ => h β c

theorem run_hidden_sound {g : Act σ ε Unit} {G : σ → σ → Prop} (hg : GapSound g G)
    {h : Handler E σ ε} {β : Type} {c : E β} {s : σ} {o : Out σ ε β}
    (ho : (Handler.hidden g h β c).Run s o) : ∃ t, G s t ∧ (h β c).Run t o := by
  unfold Handler.hidden at ho
  rcases Act.run_bind.1 ho with ⟨u, t, hx, hf⟩ | ⟨e, t, hx, -⟩
  · obtain ⟨t', he, hG⟩ := hg _ _ hx
    cases he
    exact ⟨t, hG, hf⟩
  · obtain ⟨t', he, -⟩ := hg _ _ hx
    cases he

theorem run_hidden {g : Act σ ε Unit} {G : σ → σ → Prop} (hg : IsGap g G) {h : Handler E σ ε}
    {β : Type} {c : E β} {s : σ} {o : Out σ ε β} :
    (Handler.hidden g h β c).Run s o ↔ ∃ t, G s t ∧ (h β c).Run t o := by
  refine ⟨run_hidden_sound hg.sound, ?_⟩
  rintro ⟨t, hG, hf⟩
  exact Act.run_bind.2 (Or.inl ⟨(), t, (hg _ _).2 ⟨t, rfl, hG⟩, hf⟩)

/-- **Hidden steps inside an action**: `h` with the gap `G` before every operation. A logged run
under it has hidden steps between the operations of one line. This is the meaning; a validator
runs `Closer.handler`, which has the same runs. -/
def _root_.Composed.Handler.hid (G : σ → σ → Prop) (h : Handler E σ ε) : Handler E σ ε :=
  Handler.hidden (gapS G) h

theorem run_hid {G : σ → σ → Prop} {h : Handler E σ ε} {β : Type} {c : E β} {s : σ}
    {o : Out σ ε β} : (Handler.hid G h β c).Run s o ↔ ∃ t, G s t ∧ (h β c).Run t o :=
  run_hidden (isGap_gapS G)

/-- With a reflexive gap, hidden steps inside an action lose no run. -/
theorem within_hid {G : σ → σ → Prop} (hG : ∀ s, G s s) (h : Handler E σ ε) :
    Within h (Handler.hid G h) :=
  fun _ _ s _ ho => run_hid.2 ⟨s, hG s, ho⟩

/-- A larger gap inside actions keeps every run. -/
theorem within_hid_mono {G G' : σ → σ → Prop} (hG : ∀ s t, G s t → G' s t) (h : Handler E σ ε) :
    Within (Handler.hid G h) (Handler.hid G' h) := by
  intro _ _ s _ ho
  obtain ⟨t, hg, ho⟩ := run_hid.1 ho
  exact run_hid.2 ⟨t, hG _ _ hg, ho⟩

/-- **Simulation with hidden steps inside actions**: handlers that simulate, with gaps that
simulate, simulate with the gaps before every operation. -/
theorem hsim_hid {σ₁ σ₂ : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂) :
    HSim R (Handler.hid G₁ h₁) (Handler.hid G₂ h₂) := by
  intro β c s₁ s₂ b s₁' hR ho
  obtain ⟨t₁, hg, ho⟩ := run_hid.1 ho
  obtain ⟨t₂, hg₂, hR'⟩ := hG _ _ _ hR hg
  obtain ⟨s₂', ho₂, hR''⟩ := hh β c _ _ _ _ hR' ho
  exact ⟨s₂', run_hid.2 ⟨t₂, hg₂, ho₂⟩, hR''⟩

/-! ### The gap before the observation

`Handler.hid` puts a gap before every operation. A harness reads the state for the line's
observation after the action returns, and a hidden step may fall between the last operation and
that read. `trail g x` is `x` followed by the gap `g`; the line of an implementation with
hidden steps is `WStepIn`, whose observation is taken after that last gap. -/

/-- The action `x`, then the step `g`: a gap after the last operation, before the action's
end. -/
def trail (g : Act σ ε Unit) {α : Type} (x : Prog E σ ε α) : Prog E σ ε α :=
  .bind x fun a => .bind (.act g) fun _ => .act (Act.pure a)

section Trail

variable {h : Handler E σ ε} {g : Act σ ε Unit} {G : σ → σ → Prop} {x : Prog E σ ε α} {s s' : σ}
  {tr : List (Event E)}

theorem runL_trail_of {a : α} {t : σ} (hx : RunL h x s tr (.ok a t))
    (hg : g.Run t (.ok () s')) : RunL h (trail g x) s tr (.ok a s') := by
  have h₁ : RunL h (.bind (.act g) fun _ => (.act (Act.pure a) : Prog E σ ε α)) t []
      (.ok a s') := RunL.bindOk (tr₁ := []) (.act hg) runL_ret
  have := RunL.bindOk (f := fun a => .bind (.act g) fun _ => .act (Act.pure a)) hx h₁
  rwa [List.append_nil] at this

theorem runL_trail_sound (hg : GapSound g G) {a : α}
    (hr : RunL h (trail g x) s tr (.ok a s')) : ∃ t, RunL h x s tr (.ok a t) ∧ G t s' := by
  rcases runL_bind_iff.1 hr with ⟨a₀, s₁, tr₁, tr₂, hx, hf, rfl⟩ | ⟨e, s₁, -, he⟩
  · rcases runL_bind_iff.1 hf with ⟨u, s₂, tr₃, tr₄, h₃, h₄, rfl⟩ | ⟨e, s₂, -, he⟩
    · obtain ⟨rfl, hrun⟩ := runL_act_iff.1 h₃
      obtain ⟨rfl, hret⟩ := runL_ret_iff.1 h₄
      cases hret
      obtain ⟨t', he, hG⟩ := hg _ _ hrun
      cases he
      simp only [List.append_nil]
      exact ⟨s₁, hx, hG⟩
    · cases he
  · cases he

/-- A good run of `trail g x` is a good run of `x`, then the gap. -/
theorem runL_trail_ok (hg : IsGap g G) {a : α} :
    RunL h (trail g x) s tr (.ok a s') ↔ ∃ t, RunL h x s tr (.ok a t) ∧ G t s' :=
  ⟨runL_trail_sound hg.sound, fun ⟨_, hx, hG⟩ => runL_trail_of hx ((hg _ _).2 ⟨_, rfl, hG⟩)⟩

/-- A gap does not fail: a failed run of `trail g x` is a failed run of `x`. -/
theorem runL_trail_err (hg : GapSound g G) {e : ε} :
    RunL h (trail g x) s tr (.err e s') ↔ RunL h x s tr (.err e s') := by
  constructor
  · intro hr
    rcases runL_bind_iff.1 hr with ⟨a₀, s₁, tr₁, tr₂, hx, hf, rfl⟩ | ⟨e', s₁, hx, he⟩
    · rcases runL_bind_iff.1 hf with ⟨u, s₂, tr₃, tr₄, h₃, h₄, rfl⟩ | ⟨e', s₂, h₃, he⟩
      · obtain ⟨-, hret⟩ := runL_ret_iff.1 h₄
        cases hret
      · obtain ⟨-, hrun⟩ := runL_act_iff.1 h₃
        obtain ⟨t', he', -⟩ := hg _ _ hrun
        cases he'
    · cases he
      exact hx
  · intro hx
    exact .bindErr hx

end Trail

/-- **A line of an implementation with hidden steps.** Action `ln.lab` ran from `s` with a gap
before every operation, performed operations whose encoding is `ln.ops`, and ended well in `t`;
after one more gap the state is `s'`, and `s'` looks as `ln.obs` says. The observation is taken
after any hidden step that follows the last operation. -/
def WStepIn (G : σ → σ → Prop) (h : Handler E σ ε) (M : Matcher E W) (acts : Lab → Prog E σ ε α)
    (view : σ → Ob) (s : σ) (ln : Line Lab W Ob) (s' : σ) : Prop :=
  ∃ tr a t, ln.ops = tr.map M.enc ∧ RunL (Handler.hid G h) (acts ln.lab) s tr (.ok a t) ∧
    G t s' ∧ ln.accepts view s' = true

section StepIn

variable {G : σ → σ → Prop} {h : Handler E σ ε} {M : Matcher E W} {acts : Lab → Prog E σ ε α}
  {view : σ → Ob} {s s' : σ} {ln : Line Lab W Ob}

/-- `WStepIn` is a line of the action followed by the gap, under the handler with gaps. -/
theorem wStepIn_iff : WStepIn G h M acts view s ln s' ↔
    WStep (Handler.hid G h) M (fun l => trail (gapS G) (acts l)) view s ln s' := by
  constructor
  · rintro ⟨tr, a, t, hw, hr, hg, hacc⟩
    exact ⟨tr, a, hw, (runL_trail_ok (isGap_gapS G)).2 ⟨t, hr, hg⟩, hacc⟩
  · rintro ⟨tr, a, hw, hr, hacc⟩
    obtain ⟨t, hr, hg⟩ := (runL_trail_ok (isGap_gapS G)).1 hr
    exact ⟨tr, a, t, hw, hr, hg, hacc⟩

/-- With a reflexive gap, a line observed right after its last step is a line of `WStepIn`. -/
theorem wStepIn_of_wStep (hG : ∀ s, G s s)
    (hw : WStep (Handler.hid G h) M acts view s ln s') : WStepIn G h M acts view s ln s' :=
  let ⟨tr, a, hw', hr, hacc⟩ := hw
  ⟨tr, a, s', hw', hr, hG s', hacc⟩

/-- **The gap before the observation commutes to after the line, when hidden steps do not change
the view.** Then the line holds with the observation taken before the gap, and the gap
follows. Without the condition this fails (`obs_after_hidden_rejected` in `NetEffect.lean`). -/
theorem wStepIn_view (hv : ∀ s t, G s t → view s = view t)
    (hw : WStepIn G h M acts view s ln s') :
    ∃ t, WStep (Handler.hid G h) M acts view s ln t ∧ G t s' := by
  obtain ⟨tr, a, t, hw', hr, hg, hacc⟩ := hw
  exact ⟨t, ⟨tr, a, hw', hr, by rw [accepts_congr ln (hv t s' hg)]; exact hacc⟩, hg⟩

/-- **When hidden steps do not change the view, the gap before the observation is not needed**:
for a reflexive, transitive gap (any number of hidden steps), logs with it are the logs without
it. -/
theorem hstepsIn_iff_of_view (hG : ∀ s, G s s) (ht : ∀ s t u, G s t → G t u → G s u)
    (hv : ∀ s t, G s t → view s = view t) {lines : List (Line Lab W Ob)} :
    HSteps G (WStepIn G h M acts view) s lines s' ↔
      HSteps G (WStep (Handler.hid G h) M acts view) s lines s' := by
  constructor
  · intro hs
    induction hs with
    | done hg => exact .done hg
    | step h₀ h₁ _ ih =>
      obtain ⟨t, hw, hg⟩ := wStepIn_view hv h₁
      exact .step h₀ hw (ih.gap_trans ht hg)
  · intro hs
    exact hs.mono (fun _ _ hg => hg) fun _ _ _ hw => wStepIn_of_wStep hG hw

theorem WStepIn.mono {G' : σ → σ → Prop} (hG : ∀ s t, G s t → G' s t)
    (hw : WStepIn G h M acts view s ln s') : WStepIn G' h M acts view s ln s' :=
  let ⟨tr, a, t, hw', hr, hg, hacc⟩ := hw
  ⟨tr, a, t, hw', runL_within (within_hid_mono hG h) hr, hG _ _ hg, hacc⟩

end StepIn

/-- **Lines with hidden steps simulate**: handlers that simulate, gaps that simulate, actions
that simulate and views that agree. -/
theorem wStepIn_sim {σ₁ σ₂ : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂) (M : Matcher E W)
    {acts₁ : Lab → Prog E σ₁ ε α} {acts₂ : Lab → Prog E σ₂ ε α}
    (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob}
    (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂) {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop}
    (hG : GapSim R G₁ G₂) {s₁ s₁' : σ₁} {ln : Line Lab W Ob}
    (hw : WStepIn G₁ h₁ M acts₁ view₁ s₁ ln s₁') {s₂ : σ₂} (hR : R s₁ s₂) :
    ∃ s₂', WStepIn G₂ h₂ M acts₂ view₂ s₂ ln s₂' ∧ R s₁' s₂' := by
  obtain ⟨tr, a, t₁, hw', hr, hg, hacc⟩ := hw
  obtain ⟨o₂, ho₂, he, hR'⟩ := runL_sim (hsim_hid hh hG) hr trivial _ _ (ha _) hR
  cases o₂ with
  | err _ _ => cases he
  | ok a₂ t₂ =>
    cases he
    obtain ⟨s₂', hg₂, hR''⟩ := hG _ _ _ hR' hg
    refine ⟨s₂', ⟨tr, a, t₂, hw', ho₂, hg₂, ?_⟩, hR''⟩
    rw [← accepts_congr ln (hv _ _ hR'')]
    exact hacc

/-! ### Found outcomes move along sub-programs

`x.Sub x'`: `x'` has the shape of `x`, and each of its atomic steps lists at least what the step
of `x` lists. Then the evaluator finds under `x'` every outcome it finds under `x`, with the
same fuel. This carries completeness from a listed program to one that is not `Listed`. -/

/-- `x'` has the shape of `x` and lists at least its outcomes, step by step. -/
inductive _root_.Composed.Act.Sub {σ ε : Type} : {α : Type} → Act σ ε α → Act σ ε α → Prop
  | step {α : Type} {f f' : σ → Dom (Out σ ε α)}
      (h : ∀ s o, some o ∈ (f s).enum → some o ∈ (f' s).enum) : Act.Sub (.step f) (.step f')
  | bind {α β : Type} {x x' : Act σ ε α} {f f' : α → Act σ ε β} (hx : Act.Sub x x')
      (hf : ∀ a, Act.Sub (f a) (f' a)) : Act.Sub (.bind x f) (.bind x' f')
  | loop {α β : Type} {k k' : α → Act σ ε (α ⊕ β)} (hk : ∀ a, Act.Sub (k a) (k' a)) (a : α) :
      Act.Sub (.loop k a) (.loop k' a)

theorem _root_.Composed.Act.Sub.refl {σ ε : Type} : ∀ {α : Type} (x : Act σ ε α), Act.Sub x x
  | _, .step _ => .step fun _ _ h => h
  | _, .bind x f => .bind (Act.Sub.refl x) fun a => Act.Sub.refl (f a)
  | _, .loop k a => .loop (fun a => Act.Sub.refl (k a)) a

/-- **The evaluator finds at least as much under a larger program.** -/
theorem _root_.Composed.Act.eval_sub {σ ε : Type} {n : Nat} {α : Type} {x x' : Act σ ε α}
    (hs : Act.Sub x x') :
    ∀ (s : σ) (o : Out σ ε α), some o ∈ Act.eval n x s → some o ∈ Act.eval n x' s := by
  induction hs with
  | step h => exact fun s o ho => h s o ho
  | @bind _ _ x x' f f' _ _ ihx ihf =>
    intro s o ho
    have h1 : some o ∈ (Act.eval n x s).flatMap
        (Act.evalK fun a s' => Act.eval n (f a) s') := ho
    show some o ∈ (Act.eval n x' s).flatMap (Act.evalK fun a s' => Act.eval n (f' a) s')
    rcases Act.mem_flatMap_evalK.1 h1 with ⟨a, s', hr, ho⟩ | ⟨e, s', hr, ho⟩
    · exact Act.mem_flatMap_evalK.2 (Or.inl ⟨a, s', ihx s _ hr, ihf a s' o ho⟩)
    · exact Act.mem_flatMap_evalK.2 (Or.inr ⟨e, s', ihx s _ hr, ho⟩)
  | @loop _ _ k k' _ a ih =>
    intro s o ho
    have h1 : some o ∈ Act.evalLoop (fun a s => Act.eval n (k a) s) n a s := ho
    show some o ∈ Act.evalLoop (fun a s => Act.eval n (k' a) s) n a s
    exact Act.evalLoop_mono (fun a s r hr => ih a s r hr) n n (Nat.le_refl n) a s o h1

theorem _root_.Composed.Act.Sub.zoom {σ τ ε : Type} (L : Lens σ τ) {α : Type}
    {x x' : Act τ ε α} (hs : Act.Sub x x') : Act.Sub (Act.zoom L x) (Act.zoom L x') := by
  induction hs with
  | @step _ f f' h =>
    refine .step fun r o ho => ?_
    have hf := h (L.get r)
    cases hfr : f (L.get r) with
    | pred p => rw [hfr] at ho; simp [Dom.map, Dom.enum] at ho
    | list xs =>
      rw [hfr] at ho hf
      simp only [Dom.map, Dom.enum, List.mem_map, Option.some.injEq] at ho
      obtain ⟨_, ⟨o₀, ho₀, rfl⟩, rfl⟩ := ho
      have := hf o₀ (List.mem_map.2 ⟨o₀, ho₀, rfl⟩)
      cases hfr' : f' (L.get r) with
      | pred p => rw [hfr'] at this; simp [Dom.enum] at this
      | list ys =>
        rw [hfr'] at this
        simp only [Dom.enum, List.mem_map, Option.some.injEq] at this
        obtain ⟨o₁, ho₁, rfl⟩ := this
        simp only [Dom.map, Dom.enum, List.mem_map, Option.some.injEq]
        exact ⟨_, ⟨o₁, ho₁, rfl⟩, rfl⟩
  | bind _ _ ihx ihf => exact .bind ihx ihf
  | loop _ a ih => exact .loop ih a

/-- A handled program is a sub-program when the handlers are, operation by operation. -/
theorem handle_sub {h h' : Handler E σ ε} (hh : ∀ β (c : E β), Act.Sub (h β c) (h' β c)) :
    ∀ {α : Type} (x : Prog E σ ε α), Act.Sub (handle h x) (handle h' x)
  | _, .act x => Act.Sub.refl x
  | _, .op c => hh _ c
  | _, .bind x f => .bind (handle_sub hh x) fun a => handle_sub hh (f a)
  | _, .loop k a => .loop (fun a => handle_sub hh (k a)) a

theorem gapAct_sub {G G' : σ → σ → Prop} {ok ok' : σ → Bool} {list list' : σ → List σ}
    (hl : ∀ s s', s' ∈ list s → s' ∈ list' s) :
    Act.Sub (ε := ε) (gapAct G ok list) (gapAct G' ok' list') := by
  refine .bind (Act.Sub.refl _) fun b => .step fun s o ho => ?_
  cases b with
  | true =>
    simp only [ite_true, Dom.enum, List.mem_map, Option.some.injEq] at ho ⊢
    obtain ⟨_, ⟨s', hm, rfl⟩, rfl⟩ := ho
    exact ⟨_, ⟨s', hl s s' hm, rfl⟩, rfl⟩
  | false =>
    by_cases hok : ok s = true <;> simp [hok, Dom.enum] at ho

/-- The replay of an action with a trailing gap finds at least as much under handlers and a gap
that list more. -/
theorem replay_trail_sub {h h' : Handler E σ ε} {g g' : Act σ ε Unit} (M : Matcher E W)
    (hh : ∀ β (c : E β), Act.Sub (h β c) (h' β c)) (hg : Act.Sub g g') (x : Prog E σ ε α) :
    Act.Sub (replay h M (trail g x)) (replay h' M (trail g' x)) := by
  have hr : ∀ β (c : E β), Act.Sub (repH h M β c) (repH h' M β c) := fun β c =>
    .bind (Act.Sub.zoom _ (hh β c)) fun _ => Act.Sub.refl _
  exact .bind (handle_sub hr _) fun a =>
    .bind (Act.Sub.zoom _ hg) fun _ => Act.Sub.refl _

theorem lineEnds_trail_sub {h h' : Handler E σ ε} {g g' : Act σ ε Unit} {M : Matcher E W}
    (hh : ∀ β (c : E β), Act.Sub (h β c) (h' β c)) (hg : Act.Sub g g') {x : Prog E σ ε α}
    {n n' : Nat} (hn : n ≤ n') {acc : σ → Bool} {s s' : σ} {w : List W}
    (hm : s' ∈ lineEnds n h M (trail g x) acc s w) :
    s' ∈ lineEnds n' h' M (trail g' x) acc s w := by
  obtain ⟨a, ho, ha⟩ := mem_lineEnds.1 hm
  exact mem_lineEnds.2 ⟨a, Act.eval_sub (replay_trail_sub M hh hg x) _ _
    (Act.eval_mono hn _ _ _ ho), ha⟩

theorem hidden_sub {g g' : Act σ ε Unit} (hg : Act.Sub g g') (h : Handler E σ ε) :
    ∀ β (c : E β), Act.Sub (Handler.hidden g h β c) (Handler.hidden g' h β c) :=
  fun _ _ => .bind hg fun _ => Act.Sub.refl _

/-- `x'` has the shape of `x`, with the same operations, and each of its step-layer parts lists
at least what the part of `x` lists. -/
inductive PSub : {α : Type} → Prog E σ ε α → Prog E σ ε α → Prop
  | act {α : Type} {x x' : Act σ ε α} (h : Act.Sub x x') : PSub (.act x) (.act x')
  | op {α : Type} (c : E α) : PSub (.op c) (.op c)
  | bind {α β : Type} {x x' : Prog E σ ε α} {f f' : α → Prog E σ ε β} (hx : PSub x x')
      (hf : ∀ a, PSub (f a) (f' a)) : PSub (.bind x f) (.bind x' f')
  | loop {α β : Type} {k k' : α → Prog E σ ε (α ⊕ β)} (hk : ∀ a, PSub (k a) (k' a)) (a : α) :
      PSub (.loop k a) (.loop k' a)

theorem PSub.refl : ∀ {α : Type} (x : Prog E σ ε α), PSub x x
  | _, .act x => .act (Act.Sub.refl x)
  | _, .op c => .op c
  | _, .bind x f => .bind (PSub.refl x) fun a => PSub.refl (f a)
  | _, .loop k a => .loop (fun a => PSub.refl (k a)) a

/-- A trailing gap that lists more. -/
theorem psub_trail {g g' : Act σ ε Unit} (hg : Act.Sub g g') (x : Prog E σ ε α) :
    PSub (trail g x) (trail g' x) :=
  .bind (PSub.refl x) fun _ => .bind (.act hg) fun _ => PSub.refl _

theorem psub_lift {ρ : Type} (L : Lens ρ σ) {α : Type} {x x' : Prog E σ ε α} (hs : PSub x x') :
    PSub (lift L x) (lift L x') := by
  induction hs with
  | act h => exact .act (Act.Sub.zoom L h)
  | op c => exact .op c
  | bind _ _ ihx ihf => exact .bind ihx ihf
  | loop _ a ih => exact .loop ih a

theorem handle_psub {h h' : Handler E σ ε} (hh : ∀ β (c : E β), Act.Sub (h β c) (h' β c))
    {α : Type} {x x' : Prog E σ ε α} (hs : PSub x x') : Act.Sub (handle h x) (handle h' x') := by
  induction hs with
  | act h => exact h
  | op c => exact hh _ c
  | bind _ _ ihx ihf => exact .bind ihx ihf
  | loop _ a ih => exact .loop ih a

/-- **The replay finds at least as much** under handlers that list more, of a program that
lists more. -/
theorem replay_sub {h h' : Handler E σ ε} (M : Matcher E W)
    (hh : ∀ β (c : E β), Act.Sub (h β c) (h' β c)) {x x' : Prog E σ ε α} (hx : PSub x x') :
    Act.Sub (replay h M x) (replay h' M x') :=
  handle_psub (fun β c => .bind (Act.Sub.zoom _ (hh β c)) fun _ => Act.Sub.refl _)
    (psub_lift _ hx)

theorem lineEnds_sub {h h' : Handler E σ ε} {M : Matcher E W}
    (hh : ∀ β (c : E β), Act.Sub (h β c) (h' β c)) {x x' : Prog E σ ε α} (hx : PSub x x')
    {n n' : Nat} (hn : n ≤ n') {acc : σ → Bool} {s s' : σ} {w : List W}
    (hm : s' ∈ lineEnds n h M x acc s w) : s' ∈ lineEnds n' h' M x' acc s w := by
  obtain ⟨a, ho, ha⟩ := mem_lineEnds.1 hm
  exact mem_lineEnds.2 ⟨a, Act.eval_sub (replay_sub M hh hx) _ _ (Act.eval_mono hn _ _ _ ho), ha⟩

/-! ## Membership tests and the breadth-first closure -/

/-- A reflexive, transitive relation: `le s t` reads "`t` stands for `s`". -/
structure Pre {σ : Type} (le : σ → σ → Prop) : Prop where
  refl : ∀ s, le s s
  trans : ∀ {s t u}, le s t → le t u → le s u

theorem Pre.eq : Pre (@Eq σ) := ⟨fun _ => rfl, Eq.trans⟩

/-- A membership test on states that is sound up to `eqv`: `test t l = true` only if some member
of `l` stands for `t`. With `eqv := Eq` (the default) it is list membership. With an equivalence
that the model respects (`Hidden.cong`, and the hypotheses of `gverdict_complete`), the closure
keeps one state per class, which is what makes it finite, or small, on states that have no
decidable equality. The test need not be complete; a test that misses a member costs a repeated
state, or a closure that is not seen to be saturated, never a wrong answer. -/
structure Member (σ : Type) (eqv : σ → σ → Prop := Eq) where
  test : σ → List σ → Bool
  pre : Pre eqv
  sound : ∀ {t : σ} {l : List σ}, test t l = true → ∃ u ∈ l, eqv t u

namespace Member

theorem sound' (m : Member σ) {t : σ} {l : List σ} (h : m.test t l = true) : t ∈ l := by
  obtain ⟨u, hu, rfl⟩ := m.sound h
  exact hu

/-- Decidable equality. -/
def dec [DecidableEq σ] : Member σ :=
  ⟨fun t l => decide (t ∈ l), Pre.eq, fun h => ⟨_, of_decide_eq_true h, rfl⟩⟩

/-- The test that finds nothing. It needs no equality on states; a closure is then seen to be
saturated only when the hidden steps terminate. -/
def never : Member σ := ⟨fun _ _ => false, Pre.eq, fun h => Bool.noConfusion h⟩

/-- Equality through an injective key, for states without decidable equality (a function from
finitely many keys, compared at each key). -/
def ofKey {κ : Type} [DecidableEq κ] (key : σ → κ) (inj : ∀ s t, key s = key t → s = t) :
    Member σ :=
  ⟨fun t l => decide (key t ∈ l.map key), Pre.eq, fun h => by
    obtain ⟨u, hu, he⟩ := List.mem_map.1 (of_decide_eq_true h)
    exact ⟨u, hu, (inj _ _ he).symm⟩⟩

/-- Membership up to a decidable preorder: `t` is found when a member stands for it. For states
that agree on the keys in use and differ elsewhere, where no injective key exists. -/
def ofRel (eqv : σ → σ → Prop) [DecidableRel eqv] (pre : Pre eqv) : Member σ eqv :=
  ⟨fun t l => l.any fun u => decide (eqv t u), pre, fun h => by
    obtain ⟨u, hu, he⟩ := List.any_eq_true.1 h
    exact ⟨u, hu, of_decide_eq_true he⟩⟩

/-- The test finds every member. -/
def Complete (m : Member σ) : Prop := ∀ {t : σ} {l : List σ}, t ∈ l → m.test t l = true

theorem dec_complete [DecidableEq σ] : (dec : Member σ).Complete := fun h => decide_eq_true h

variable {eqv : σ → σ → Prop}

/-- The members of `l` the test does not find in `seen`, each kept once. -/
def fresh (m : Member σ eqv) (seen : List σ) : List σ → List σ
  | [] => []
  | t :: l => if m.test t (seen ++ m.fresh seen l) then m.fresh seen l else t :: m.fresh seen l

theorem fresh_sub (m : Member σ eqv) (seen : List σ) :
    ∀ (l : List σ) {t : σ}, t ∈ m.fresh seen l → t ∈ l
  | [], _, h => h
  | u :: l, t, h => by
    simp only [fresh] at h
    split at h
    · exact List.mem_cons_of_mem _ (fresh_sub m seen l h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (fresh_sub m seen l h)

/-- Every member of `l` has a state that stands for it, already seen or kept. -/
theorem mem_fresh (m : Member σ eqv) (seen : List σ) :
    ∀ (l : List σ) {t : σ}, t ∈ l → ∃ u ∈ seen ++ m.fresh seen l, eqv t u
  | [], _, h => absurd h List.not_mem_nil
  | u :: l, t, h => by
    simp only [fresh]
    rcases List.mem_cons.1 h with rfl | h
    · split
      · rename_i ht; exact m.sound ht
      · exact ⟨t, List.mem_append_right _ (List.mem_cons_self ..), m.pre.refl t⟩
    · obtain ⟨v, hv, he⟩ := mem_fresh m seen l h
      split
      · exact ⟨v, hv, he⟩
      · refine ⟨v, ?_, he⟩
        rcases List.mem_append.1 hv with hv | hv
        · exact List.mem_append_left _ hv
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)

/-- With a complete test, the kept states are distinct, and none was seen. -/
theorem fresh_nodup (m : Member σ) (hc : m.Complete) (seen : List σ) :
    ∀ (l : List σ), (m.fresh seen l).Nodup ∧ ∀ t ∈ m.fresh seen l, t ∉ seen
  | [] => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | u :: l => by
    obtain ⟨hn, hd⟩ := fresh_nodup m hc seen l
    simp only [fresh]
    split
    · exact ⟨hn, hd⟩
    · rename_i ht
      refine ⟨List.nodup_cons.2 ⟨fun hu => ht (hc (List.mem_append_right _ hu)), hn⟩, ?_⟩
      intro t htm
      rcases List.mem_cons.1 htm with rfl | htm
      · exact fun hs => ht (hc (List.mem_append_left _ hs))
      · exact hd t htm

/-- The test finds every state that a member stands for. -/
def CompleteUp (m : Member σ eqv) : Prop :=
  ∀ {t u : σ} {l : List σ}, u ∈ l → eqv t u → m.test t l = true

theorem ofRel_completeUp [DecidableRel eqv] (pre : Pre eqv) : (ofRel eqv pre).CompleteUp :=
  fun hu he => List.any_eq_true.2 ⟨_, hu, decide_eq_true he⟩

/-- With a test that finds every state a member stands for, no kept state stands for, or is
stood for by, another kept state or a seen one, when `eqv` is symmetric. -/
theorem fresh_pairwise (m : Member σ eqv) (hc : m.CompleteUp) (seen : List σ) :
    ∀ (l : List σ), (m.fresh seen l).Pairwise (fun t u => ¬ eqv t u) ∧
      ∀ t ∈ m.fresh seen l, ∀ u ∈ seen, ¬ eqv t u
  | [] => ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  | u :: l => by
    obtain ⟨hn, hd⟩ := fresh_pairwise m hc seen l
    simp only [fresh]
    split
    · exact ⟨hn, hd⟩
    · rename_i ht
      refine ⟨List.pairwise_cons.2 ⟨fun v hv he => ht (hc (List.mem_append_right _ hv) he), hn⟩,
        ?_⟩
      intro t htm v hv
      rcases List.mem_cons.1 htm with rfl | htm
      · exact fun he => ht (hc (List.mem_append_left _ hv) he)
      · exact hd t htm v hv

end Member

/-- Breadth-first search, `k` rounds: the states already expanded, and the frontier still to
expand. A round moves the frontier to the expanded states and takes as the new frontier the
successors the test does not find among them. -/
def bfs {eqv : σ → σ → Prop} (m : Member σ eqv) (next : σ → List σ) :
    Nat → List σ → List σ → List σ × List σ
  | 0, seen, front => (seen, front)
  | k + 1, seen, front =>
    bfs m next k (seen ++ front) (m.fresh (seen ++ front) (front.flatMap next))

section Bfs

variable {eqv : σ → σ → Prop} (m : Member σ eqv) (next : σ → List σ)

theorem bfs_sub : ∀ (k : Nat) (seen front : List σ) {t : σ}, t ∈ seen ++ front →
    t ∈ (bfs m next k seen front).1 ++ (bfs m next k seen front).2
  | 0, _, _, _, h => h
  | k + 1, _, _, _, h => bfs_sub k _ _ (List.mem_append_left _ h)

theorem bfs_sound : ∀ (k : Nat) (seen front : List σ) {t : σ},
    t ∈ (bfs m next k seen front).1 ++ (bfs m next k seen front).2 →
      t ∈ seen ∨ ∃ s ∈ front, ReachK (fun s t => t ∈ next s) k s t
  | 0, _, _, t, h => (List.mem_append.1 h).imp id fun h => ⟨t, h, .refl _ _⟩
  | k + 1, seen, front, t, h => by
    rcases bfs_sound k _ _ h with h | ⟨s, hs, hr⟩
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨t, h, .refl _ _⟩
    · obtain ⟨u, hu, hus⟩ := List.mem_flatMap.1 (m.fresh_sub _ _ hs)
      exact Or.inr ⟨u, hu, .step hus hr⟩

/-- Every successor of an expanded state has a state that stands for it, expanded or in the
frontier. -/
def BInv (seen front : List σ) : Prop :=
  ∀ s ∈ seen, ∀ t ∈ next s, ∃ u ∈ seen ++ front, eqv t u

theorem binv_step {seen front : List σ} (hi : BInv (eqv := eqv) next seen front) :
    BInv (eqv := eqv) next (seen ++ front) (m.fresh (seen ++ front) (front.flatMap next)) := by
  intro s hs t ht
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨u, hu, he⟩ := hi s hs t ht
    exact ⟨u, List.mem_append_left _ hu, he⟩
  · exact m.mem_fresh _ _ (List.mem_flatMap.2 ⟨s, hs, ht⟩)

theorem bfs_inv : ∀ (k : Nat) (seen front : List σ), BInv (eqv := eqv) next seen front →
    BInv (eqv := eqv) next (bfs m next k seen front).1 (bfs m next k seen front).2
  | 0, _, _, hi => hi
  | k + 1, _, _, hi => bfs_inv k _ _ (binv_step m next hi)

/-- **The search is complete up to `eqv`**, for a relation `R` each of whose steps, from a state
a listed state stands for, is matched by a listed successor of that state (`hstep`). -/
theorem bfs_complete {R : σ → σ → Prop} : ∀ (k : Nat) (seen front : List σ),
    (∀ u ∈ (bfs m next k seen front).1 ++ (bfs m next k seen front).2, ∀ u₀ v₀,
      eqv u₀ u → R u₀ v₀ → ∃ v ∈ next u, eqv v₀ v) →
    BInv (eqv := eqv) next seen front →
    ∀ {u₀ u t : σ}, u ∈ seen ++ front → eqv u₀ u → ReachK R k u₀ t →
      ∃ t' ∈ (bfs m next k seen front).1 ++ (bfs m next k seen front).2, eqv t t'
  | 0, _, _, _, _, _, u, _, hu, he, hr => by cases hr; exact ⟨u, hu, he⟩
  | k + 1, seen, front, hstep, hi, u₀, u, t, hu, he, hr => by
    cases hr with
    | refl => exact ⟨u, bfs_sub m next (k + 1) seen front hu, he⟩
    | @step _ _ v₀ _ h₁ h₂ =>
      obtain ⟨v, hv, hev⟩ := hstep u (bfs_sub m next (k + 1) seen front hu) u₀ v₀ he h₁
      have hw : ∃ w ∈ (seen ++ front) ++ m.fresh (seen ++ front) (front.flatMap next),
          eqv v w := by
        rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨w, hw, hew⟩ := hi u hu v hv
          exact ⟨w, List.mem_append_left _ hw, hew⟩
        · exact m.mem_fresh _ _ (List.mem_flatMap.2 ⟨u, hu, hv⟩)
      obtain ⟨w, hw, hew⟩ := hw
      exact bfs_complete k _ _ hstep (binv_step m next hi) hw (m.pre.trans hev hew) h₂

/-- The states within `k` steps of `next` from `front`, each kept once as far as the test
tells. -/
def closeB (k : Nat) (front : List σ) : List σ :=
  (bfs m next k [] (m.fresh [] front)).1 ++ (bfs m next k [] (m.fresh [] front)).2

/-- The states of the closure whose successors were not expanded. -/
def lastB (k : Nat) (front : List σ) : List σ := (bfs m next k [] (m.fresh [] front)).2

/-- Every listed state is at most `k` steps from the frontier. -/
theorem closeB_sound {k : Nat} {front : List σ} {t : σ} (h : t ∈ closeB m next k front) :
    ∃ s ∈ front, ReachK (fun s t => t ∈ next s) k s t := by
  rcases bfs_sound m next k _ _ h with h | ⟨s, hs, hr⟩
  · exact absurd h List.not_mem_nil
  · exact ⟨s, m.fresh_sub _ _ hs, hr⟩

/-- Every state at most `k` steps of `R` from the frontier has a listed state that stands for
it. -/
theorem closeB_complete {R : σ → σ → Prop} {k : Nat} {front : List σ}
    (hstep : ∀ u ∈ closeB m next k front, ∀ u₀ v₀, eqv u₀ u → R u₀ v₀ → ∃ v ∈ next u, eqv v₀ v)
    {s t : σ} (hs : s ∈ front) (hr : ReachK R k s t) : ∃ t' ∈ closeB m next k front, eqv t t' := by
  obtain ⟨u, hu, he⟩ := m.mem_fresh [] _ hs
  exact bfs_complete m next k [] _ hstep (fun _ h => absurd h List.not_mem_nil) hu he hr

/-- **What the closure lists**, for a test sound for equality: the states at most `k` steps from
the frontier. -/
theorem mem_closeB (m : Member σ) {k : Nat} {front : List σ} {t : σ} :
    t ∈ closeB m next k front ↔ ∃ s ∈ front, ReachK (fun s t => t ∈ next s) k s t := by
  refine ⟨closeB_sound m next, ?_⟩
  rintro ⟨s, hs, hr⟩
  obtain ⟨t', ht', rfl⟩ := closeB_complete m next
    (fun u _ u₀ v₀ he hv => ⟨v₀, he ▸ hv, rfl⟩) hs hr
  exact ht'

/-- If the successors of the unexpanded states are listed, so are those of every state. -/
theorem closeB_closed {k : Nat} {front : List σ}
    (hl : ∀ s ∈ lastB m next k front, ∀ t ∈ next s, ∃ u ∈ closeB m next k front, eqv t u) :
    ∀ s ∈ closeB m next k front, ∀ t ∈ next s, ∃ u ∈ closeB m next k front, eqv t u := by
  intro s hs t ht
  rcases List.mem_append.1 hs with hs | hs
  · exact bfs_inv m next k [] _ (fun _ h => absurd h List.not_mem_nil) s hs t ht
  · exact hl s hs t ht

theorem bfs_nodup (m : Member σ) (hc : m.Complete) : ∀ (k : Nat) (seen front : List σ),
    (seen ++ front).Nodup →
      ((bfs m next k seen front).1 ++ (bfs m next k seen front).2).Nodup
  | 0, _, _, h => h
  | k + 1, seen, front, h => by
    obtain ⟨hn, hd⟩ := m.fresh_nodup hc (seen ++ front) (front.flatMap next)
    refine bfs_nodup m hc k _ _ (List.nodup_append.2 ⟨h, hn, ?_⟩)
    rintro a ha b hb rfl
    exact hd a hb ha

/-- **The closure keeps each state once**, when the test is complete (`Member.dec`). -/
theorem closeB_nodup (m : Member σ) (hc : m.Complete) (k : Nat) (front : List σ) :
    (closeB m next k front).Nodup :=
  bfs_nodup next m hc k [] _ (by simpa using (m.fresh_nodup hc [] front).1)

theorem bfs_pairwise (hc : m.CompleteUp) (hsym : ∀ s t, eqv s t → eqv t s) :
    ∀ (k : Nat) (seen front : List σ), (seen ++ front).Pairwise (fun t u => ¬ eqv t u) →
      ((bfs m next k seen front).1 ++ (bfs m next k seen front).2).Pairwise
        (fun t u => ¬ eqv t u)
  | 0, _, _, h => h
  | k + 1, seen, front, h => by
    obtain ⟨hn, hd⟩ := m.fresh_pairwise hc (seen ++ front) (front.flatMap next)
    refine bfs_pairwise hc hsym k _ _ (List.pairwise_append.2 ⟨h, hn, ?_⟩)
    intro a ha b hb he
    exact hd b hb a ha (hsym _ _ he)

/-- **The closure keeps one state per class**: with a test that finds every state a member
stands for (`Member.ofRel`), and a symmetric `eqv`, no two listed states are equivalent. -/
theorem closeB_pairwise (hc : m.CompleteUp) (hsym : ∀ s t, eqv s t → eqv t s) (k : Nat)
    (front : List σ) : (closeB m next k front).Pairwise (fun t u => ¬ eqv t u) :=
  bfs_pairwise m next hc hsym k [] _ (by simpa using (m.fresh_pairwise hc [] front).1)

end Bfs

/-! ## Hidden relations the validator can run -/

/-- A hidden relation the validator can run: a successor function with loop fuel, whether the
search for the successors of a state gave up, and a membership test on states, sound up to
`eqv` (`Eq` by default). `cong`: a state that stands for another has its hidden steps. -/
structure Hidden (σ : Type) (eqv : σ → σ → Prop := Eq) where
  /-- One hidden step. -/
  rel : σ → σ → Prop
  next : Nat → σ → List σ
  gave : Nat → σ → Bool
  mem : Member σ eqv
  sound : ∀ {n s s'}, s' ∈ next n s → rel s s'
  exact : ∀ {n s s'}, gave n s = false → rel s s' → s' ∈ next n s
  mono : ∀ {n m s s'}, n ≤ m → s' ∈ next n s → s' ∈ next m s
  cong : ∀ {s s' t}, eqv s s' → rel s t → ∃ t', rel s' t' ∧ eqv t t'

/-- Every hidden step is found with some fuel. -/
def Hidden.Complete {eqv : σ → σ → Prop} (Hd : Hidden σ eqv) : Prop :=
  ∀ s s', Hd.rel s s' → ∃ n, s' ∈ Hd.next n s

/-- No hidden steps: the validator of `EffectReplay.lean`. -/
def Hidden.none : Hidden σ where
  rel _ _ := False
  next _ _ := []
  gave _ _ := false
  mem := Member.never
  sound h := by simp at h
  exact _ h := h.elim
  mono _ h := h
  cong _ h := h.elim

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

/-- The hidden steps of a list of hidden actions: a good run of one of them. -/
def actsRel {HLab : Type} (h : Handler E σ ε) (hacts : HLab → Prog E σ ε α) (labs : List HLab)
    (s s' : σ) : Prop :=
  ∃ l ∈ labs, (handle h (hacts l)).toTransition s s'

/-- **Hidden actions, with a membership test up to `eqv`.** A hidden step is a good run of one
of the listed actions `hacts l`, `l ∈ labs`, under the handler; the operations it performs are
not logged. Successors are found by `Act.eval`. `hc` says the hidden actions respect `eqv`
(`cong_actsRel`). A hidden action that fails after an operation is not modelled. -/
def Hidden.ofActsUp {HLab : Type} {eqv : σ → σ → Prop} (mem : Member σ eqv) (h : Handler E σ ε)
    (hacts : HLab → Prog E σ ε α) (labs : List HLab)
    (hc : ∀ {s s' t}, eqv s s' → actsRel h hacts labs s t →
      ∃ t', actsRel h hacts labs s' t' ∧ eqv t t') : Hidden σ eqv where
  rel := actsRel h hacts labs
  next n s := labs.flatMap fun l => (Act.eval n (handle h (hacts l)) s).filterMap okState
  gave n s := labs.any fun l => (Act.eval n (handle h (hacts l)) s).any Option.isNone
  mem := mem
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
  cong := hc

/-- **Hidden actions**, with a membership test sound for equality. -/
def Hidden.ofActs {HLab : Type} (mem : Member σ) (h : Handler E σ ε)
    (hacts : HLab → Prog E σ ε α) (labs : List HLab) : Hidden σ :=
  Hidden.ofActsUp mem h hacts labs fun he hr => he ▸ ⟨_, hr, rfl⟩

/-- Listed hidden actions under a listed handler are found with enough fuel. -/
theorem Hidden.complete_ofActs {HLab : Type} {mem : Member σ} {h : Handler E σ ε}
    {hacts : HLab → Prog E σ ε α} {labs : List HLab} (hh : ∀ β (c : E β), (h β c).Listed)
    (hl : ∀ l, Listed (hacts l)) : (Hidden.ofActs mem h hacts labs).Complete := by
  rintro s s' ⟨l, hlab, a, ha⟩
  obtain ⟨n, hn⟩ := Act.eval_complete ha (listed_handle hh _ (hl l))
  exact ⟨n, List.mem_flatMap.2 ⟨l, hlab, List.mem_filterMap.2 ⟨_, hn, okState_eq.2 ⟨a, rfl⟩⟩⟩⟩

/-- **Hidden actions that simulate give the driver theorem's condition**: each hidden step of the
driver is one hidden step of the model. A driver with hidden steps the model lacks needs
`HiddenSim1` with no model step instead, that is, `R` kept by those steps. -/
theorem hiddenSim1_actsRel {σ₁ σ₂ HLab : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂) {hacts₁ : HLab → Prog E σ₁ ε α}
    {hacts₂ : HLab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (hacts₁ l) (hacts₂ l))
    (labs : List HLab) {s₁ s₁' : σ₁} {s₂ : σ₂} (hR : R s₁ s₂)
    (hr : actsRel h₁ hacts₁ labs s₁ s₁') :
    ∃ s₂', actsRel h₂ hacts₂ labs s₂ s₂' ∧ R s₁' s₂' := by
  obtain ⟨l, hl, a, ha₁⟩ := hr
  obtain ⟨tr, htr⟩ := (run_handle h₁ _ _ _).1 ha₁
  obtain ⟨o₂, ho₂, he, hR'⟩ := runL_sim hh htr trivial _ _ (ha l) hR
  cases o₂ with
  | err _ _ => cases he
  | ok a₂ t₂ => exact ⟨t₂, ⟨l, hl, a₂, run_of_runL ho₂⟩, hR'⟩

theorem hiddenSim1_ofActs {σ₁ σ₂ HLab : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂) {hacts₁ : HLab → Prog E σ₁ ε α}
    {hacts₂ : HLab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (hacts₁ l) (hacts₂ l))
    (m₁ : Member σ₁) (m₂ : Member σ₂) (labs : List HLab) :
    HiddenSim1 R (Hidden.ofActs m₁ h₁ hacts₁ labs).rel (Hidden.ofActs m₂ h₂ hacts₂ labs).rel := by
  intro s₁ s₁' s₂ hR hr
  obtain ⟨s₂', hr₂, hR'⟩ := hiddenSim1_actsRel hh ha labs hR hr
  exact ⟨s₂', Or.inl hr₂, hR'⟩

theorem hiddenSim_ofActs {σ₁ σ₂ HLab : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂) {hacts₁ : HLab → Prog E σ₁ ε α}
    {hacts₂ : HLab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (hacts₁ l) (hacts₂ l))
    (m₁ : Member σ₁) (m₂ : Member σ₂) (labs : List HLab) :
    HiddenSim R (Hidden.ofActs m₁ h₁ hacts₁ labs).rel (Hidden.ofActs m₂ h₂ hacts₂ labs).rel :=
  (hiddenSim1_ofActs hh ha m₁ m₂ labs).sim

namespace Hidden

variable {eqv : σ → σ → Prop} (Hd : Hidden σ eqv)

/-- The frontier with the states at most `k` hidden steps away, each kept once as far as
`Hd.mem` tells. -/
def close (n k : Nat) (front : List σ) : List σ := closeB Hd.mem (Hd.next n) k front

/-- No search for the successors of a listed state gave up. -/
def sure (n k : Nat) (front : List σ) : Bool := (Hd.close n k front).all fun s => !Hd.gave n s

/-- The closure is saturated (every successor of a listed state is listed, as far as `Hd.mem`
tells) and no search for successors gave up. Otherwise more fuel may find more. For a hidden
relation with unbounded reach, no fuel saturates it. -/
def closed (n k : Nat) (front : List σ) : Bool :=
  Hd.sure n k front && (lastB Hd.mem (Hd.next n) k front).all fun s =>
    (Hd.next n s).all fun t => Hd.mem.test t (Hd.close n k front)

variable {Hd}

/-- **The closure is sound**, and within its bound. -/
theorem close_soundK {n k : Nat} {front : List σ} {s' : σ} (hm : s' ∈ Hd.close n k front) :
    ∃ s ∈ front, ReachK Hd.rel k s s' :=
  let ⟨s, hs, hr⟩ := closeB_sound _ _ hm
  ⟨s, hs, hr.mono (fun _ _ => Hd.sound) (Nat.le_refl k)⟩

theorem close_sound {n k : Nat} {front : List σ} {s' : σ} (hm : s' ∈ Hd.close n k front) :
    ∃ s ∈ front, Reach Hd.rel s s' :=
  let ⟨s, hs, hr⟩ := close_soundK hm
  ⟨s, hs, hr.reach⟩

theorem gave_of_sure {n k : Nat} {front : List σ} (hs : Hd.sure n k front = true) {s : σ}
    (hm : s ∈ Hd.close n k front) : Hd.gave n s = false := by
  have := List.all_eq_true.1 hs s hm
  simpa using this

theorem step_of_sure {n k : Nat} {front : List σ} (hs : Hd.sure n k front = true) :
    ∀ u ∈ Hd.close n k front, ∀ u₀ v₀, eqv u₀ u → Hd.rel u₀ v₀ →
      ∃ v ∈ Hd.next n u, eqv v₀ v := by
  intro u hu u₀ v₀ he hr
  obtain ⟨v, hv, hev⟩ := Hd.cong he hr
  exact ⟨v, Hd.exact (gave_of_sure hs hu) hv, hev⟩

/-- **The closure is complete for at most `k` hidden steps, up to `eqv`**, when no search gave
up: every state within `k` hidden steps of the frontier has a listed state that stands for
it. -/
theorem closeK_complete {n k : Nat} {front : List σ} (hs : Hd.sure n k front = true) {s s' : σ}
    (hf : s ∈ front) (hr : ReachK Hd.rel k s s') : ∃ u ∈ Hd.close n k front, eqv s' u :=
  closeB_complete _ _ (step_of_sure hs) hf hr

theorem closed_sure {n k : Nat} {front : List σ} (hc : Hd.closed n k front = true) :
    Hd.sure n k front = true := by
  simp only [closed, Bool.and_eq_true] at hc
  exact hc.1

/-- **The closure is complete for any number of hidden steps, up to `eqv`**, when it is
closed. -/
theorem close_complete_up {n k : Nat} {front : List σ} (hc : Hd.closed n k front = true)
    {s s' : σ} (hf : s ∈ front) (hr : Reach Hd.rel s s') :
    ∃ u ∈ Hd.close n k front, eqv s' u := by
  have hsure := closed_sure hc
  simp only [closed, Bool.and_eq_true, List.all_eq_true] at hc
  have hstep := closeB_closed Hd.mem (Hd.next n) (k := k) (front := front)
    fun u hu t ht => Hd.mem.sound (hc.2 u hu t ht)
  obtain ⟨s₀, hs₀, he⟩ := closeK_complete hsure hf (ReachK.refl k s)
  clear hf
  induction hr generalizing s₀ with
  | refl _ => exact ⟨s₀, hs₀, he⟩
  | step h _ ih =>
    obtain ⟨v, hv, hev⟩ := step_of_sure hsure s₀ hs₀ _ _ he h
    obtain ⟨u, hu, heu⟩ := hstep s₀ hs₀ v hv
    exact ih u hu (Hd.mem.pre.trans hev heu)

/-- **The closure keeps each state once**, when the test is complete (`Member.dec`). -/
theorem close_nodup (Hd : Hidden σ) (hc : Hd.mem.Complete) (n k : Nat) (front : List σ) :
    (Hd.close n k front).Nodup :=
  closeB_nodup _ _ hc k front

/-- **The closure up to an equivalence keeps one state per class**: no two listed states are
equivalent, for a symmetric `eqv` and a test that finds every state a member stands for
(`Member.ofRel`, by `Member.ofRel_completeUp`). -/
theorem close_pairwise {eqv : σ → σ → Prop} (Hd : Hidden σ eqv) (hc : Hd.mem.CompleteUp)
    (hsym : ∀ s t, eqv s t → eqv t s) (n k : Nat) (front : List σ) :
    (Hd.close n k front).Pairwise (fun t u => ¬ eqv t u) :=
  closeB_pairwise _ _ hc hsym k front

end Hidden

/-! ### Tests sound for equality: the closure, exactly -/

namespace Hidden

variable {Hd : Hidden σ}

theorem mem_close {n k : Nat} {front : List σ} {s' : σ} :
    s' ∈ Hd.close n k front ↔ ∃ s ∈ front, ReachK (fun s t => t ∈ Hd.next n s) k s s' :=
  mem_closeB _ _

theorem close_mono {n n' k k' : Nat} (hn : n ≤ n') (hk : k ≤ k') {front front' : List σ}
    (hf : ∀ s ∈ front, s ∈ front') {s' : σ} (hm : s' ∈ Hd.close n k front) :
    s' ∈ Hd.close n' k' front' := by
  obtain ⟨s, hs, hr⟩ := mem_close.1 hm
  exact mem_close.2 ⟨s, hf s hs, hr.mono (fun _ _ => Hd.mono hn) hk⟩

/-- With enough fuel the closure reaches every state at most `k` hidden steps away. -/
theorem close_completeK (hc : Hd.Complete) {k : Nat} {s s' : σ} (hr : ReachK Hd.rel k s s') :
    ∃ n, ∀ front, s ∈ front → s' ∈ Hd.close n k front := by
  have : ∃ n, ReachK (fun s t => t ∈ Hd.next n s) k s s' := by
    induction hr with
    | refl k s => exact ⟨0, .refl _ _⟩
    | @step k _ _ _ h _ ih =>
      obtain ⟨n₁, hn₁⟩ := hc _ _ h
      obtain ⟨n₂, ih⟩ := ih
      exact ⟨max n₁ n₂, .step (Hd.mono (Nat.le_max_left ..) hn₁)
        (ih.mono (fun _ _ => Hd.mono (Nat.le_max_right ..)) (Nat.le_refl k))⟩
  obtain ⟨n, hr⟩ := this
  exact ⟨n, fun front hf => mem_close.2 ⟨s, hf, hr⟩⟩

/-- With enough fuel the closure reaches every state hidden steps reach. -/
theorem close_complete (hc : Hd.Complete) {s s' : σ} (hr : Reach Hd.rel s s') :
    ∃ n k, ∀ front, s ∈ front → s' ∈ Hd.close n k front := by
  obtain ⟨k, hk⟩ := reach_iff_reachK.1 hr
  obtain ⟨n, hn⟩ := close_completeK hc hk
  exact ⟨n, k, hn⟩

/-- **The closure is exact for at most `k` hidden steps** when no search gave up. -/
theorem closeK_exact {n k : Nat} {front : List σ} (hs : Hd.sure n k front = true) (s' : σ) :
    s' ∈ Hd.close n k front ↔ ∃ s ∈ front, ReachK Hd.rel k s s' := by
  refine ⟨close_soundK, ?_⟩
  rintro ⟨s, hf, hr⟩
  obtain ⟨u, hu, rfl⟩ := closeK_complete hs hf hr
  exact hu

/-- **The closure is exact for any number of hidden steps** when it is closed. -/
theorem close_exact {n k : Nat} {front : List σ} (hc : Hd.closed n k front = true) (s' : σ) :
    s' ∈ Hd.close n k front ↔ ∃ s ∈ front, Reach Hd.rel s s' := by
  refine ⟨close_sound, ?_⟩
  rintro ⟨s, hs, hr⟩
  obtain ⟨u, hu, rfl⟩ := close_complete_up hc hs hr
  exact hu

end Hidden

/-! ## Closers: gaps the validator can run -/

/-- A gap `G` with a closure the validator can run: `list front` holds states `G` reaches from
`front`, and when `ok front`, every state `G` reaches from `front` has a listed state that
stands for it (`eqv`; with `Eq`, the default, it is listed). -/
structure Closer (σ : Type) (G : σ → σ → Prop) (eqv : σ → σ → Prop := Eq) where
  list : List σ → List σ
  ok : List σ → Bool
  pre : Pre eqv
  sound : ∀ {front : List σ} {s' : σ}, s' ∈ list front → ∃ s ∈ front, G s s'
  exact : ∀ {front : List σ} {s s' : σ}, ok front = true → s ∈ front → G s s' →
    ∃ u ∈ list front, eqv s' u

theorem Closer.exact' {G : σ → σ → Prop} (C : Closer σ G) {front : List σ} {s s' : σ}
    (hok : C.ok front = true) (hs : s ∈ front) (hg : G s s') : s' ∈ C.list front := by
  obtain ⟨u, hu, rfl⟩ := C.exact hok hs hg
  exact hu

/-- No gap: the validator of `EffectReplay.lean`. -/
def Closer.id : Closer σ Eq where
  list front := front
  ok _ := true
  pre := Pre.eq
  sound h := ⟨_, h, rfl⟩
  exact _ hs he := ⟨_, he ▸ hs, rfl⟩

/-- Any number of hidden steps. It answers only where the hidden reach is finite up to `eqv`. -/
def Hidden.closer {eqv : σ → σ → Prop} (Hd : Hidden σ eqv) (n k : Nat) :
    Closer σ (Reach Hd.rel) eqv where
  list := Hd.close n k
  ok := Hd.closed n k
  pre := Hd.mem.pre
  sound := Hidden.close_sound
  exact hc hs hr := Hidden.close_complete_up hc hs hr

/-- At most `k` hidden steps. It answers whenever no search for successors gave up. -/
def Hidden.closerK {eqv : σ → σ → Prop} (Hd : Hidden σ eqv) (n k : Nat) :
    Closer σ (ReachK Hd.rel k) eqv where
  list := Hd.close n k
  ok := Hd.sure n k
  pre := Hd.mem.pre
  sound := Hidden.close_soundK
  exact hc hs hr := Hidden.closeK_complete hc hs hr

section Closer

variable {G : σ → σ → Prop} {eqv : σ → σ → Prop} (C : Closer σ G eqv)

/-- The gap as a step the evaluator can run: the closure of one state, and where that is not
known to be all of the gap, a choice the evaluator gives up on. -/
def Closer.act : Act σ ε Unit := gapAct G (fun s => C.ok [s]) fun s => C.list [s]

theorem Closer.list_single {s s' : σ} (hm : s' ∈ C.list [s]) : G s s' := by
  obtain ⟨t, ht, hg⟩ := C.sound hm
  rw [List.mem_singleton] at ht
  exact ht ▸ hg

theorem Closer.gapSound : GapSound (ε := ε) C.act G :=
  gapSound_gapAct fun _ _ => C.list_single

/-- The model's handler with the closure before every operation: `Handler.hid G h`, in a form
the evaluator can run. -/
def Closer.handler (h : Handler E σ ε) : Handler E σ ε := Handler.hidden C.act h

/-- The model's actions with the closure before the end of each: the gap before the line's
observation. -/
def Closer.acts (acts : Lab → Prog E σ ε α) : Lab → Prog E σ ε α := fun l => trail C.act (acts l)

/-- Every gap, from a state another stands for, is matched by a run of the closure's step. -/
theorem Closer.act_sim (hG : GapSim eqv G G) {s₁ s₁' s₂ : σ} (he : eqv s₁ s₂) (hg : G s₁ s₁') :
    ∃ s₂', (C.act (ε := ε)).Run s₂ (.ok () s₂') ∧ eqv s₁' s₂' := by
  obtain ⟨t₂, hg₂, he₂⟩ := hG _ _ _ he hg
  by_cases hok : C.ok [s₂] = true
  · obtain ⟨u, hu, heu⟩ := C.exact hok (List.mem_singleton_self _) hg₂
    exact ⟨u, run_gapAct.2 (Or.inl ⟨u, hu, rfl⟩), C.pre.trans he₂ heu⟩
  · exact ⟨t₂, run_gapAct.2 (Or.inr ⟨by simpa using hok, t₂, rfl, hg₂⟩), he₂⟩

end Closer

theorem Closer.isGap {G : σ → σ → Prop} (C : Closer σ G) : IsGap (ε := ε) C.act G :=
  isGap_gapAct (fun _ _ => C.list_single)
    (fun _ _ hok hg => C.exact' hok (List.mem_singleton_self _) hg)

theorem Closer.run_handler {G : σ → σ → Prop} (C : Closer σ G) {h : Handler E σ ε} {β : Type}
    {c : E β} {s : σ} {o : Out σ ε β} :
    (C.handler h β c).Run s o ↔ (Handler.hid G h β c).Run s o :=
  (run_hidden C.isGap).trans run_hid.symm

/-! ## Checking a log with hidden steps -/

section Log

variable {G : σ → σ → Prop} {eqv : σ → σ → Prop} {C : Closer σ G eqv} {n : Nat}
  {h : Handler E σ ε} {M : Matcher E W} {acts : Lab → Prog E σ ε α} {view : σ → Ob}

/-- The states a wire log can end in from `front`, with the frontier closed under the gap
before every line and after the last. Each line is checked by `checkLines`. -/
def gcheckLines (C : Closer σ G eqv) (n : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) : List σ → List (Line Lab W Ob) → List σ
  | front, [] => C.list front
  | front, ln :: lines =>
    gcheckLines C n h M acts view (checkLines n h M acts view (C.list front) [ln]) lines

/-- Sound: every state listed ends a logged behaviour with hidden steps from the frontier. -/
theorem gcheckLines_sound :
    ∀ (lines : List (Line Lab W Ob)) (front : List σ) (s' : σ),
      s' ∈ gcheckLines C n h M acts view front lines →
        ∃ s ∈ front, HSteps G (WStep h M acts view) s lines s'
  | [], front, s', hm => by
    obtain ⟨s, hs, hr⟩ := C.sound hm
    exact ⟨s, hs, .done hr⟩
  | ln :: lines, front, s', hm => by
    obtain ⟨s₁, hs₁, hst⟩ := gcheckLines_sound lines _ s' hm
    obtain ⟨t, ht, hl⟩ := checkLines_sound [ln] _ s₁ hs₁
    obtain ⟨s, hs, hr⟩ := C.sound ht
    exact ⟨s, hs, .step hr (steps_single.1 hl) hst⟩

/-- Every closure is exact and no line search gave up. -/
def gexhaustive (C : Closer σ G eqv) (n : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) : List σ → List (Line Lab W Ob) → Bool
  | front, [] => C.ok front
  | front, ln :: lines =>
    C.ok front && exhaustive n h M acts view (C.list front) [ln] &&
      gexhaustive C n h M acts view (checkLines n h M acts view (C.list front) [ln]) lines

/-- **Complete up to `eqv`**, when every closure is exact and no search gave up. The behaviour
is one of any line relation `r` whose lines the checked lines match from states that stand for
its own (`hr`), with a gap that respects `eqv` (`hG`): its end state has a listed state that
stands for it. -/
theorem gcheckLines_complete {r : σ → Line Lab W Ob → σ → Prop} (hG : GapSim eqv G G)
    (hr : ∀ s ln s' t, eqv s t → r s ln s' → ∃ t', WStep h M acts view t ln t' ∧ eqv s' t') :
    ∀ (lines : List (Line Lab W Ob)) (front : List σ),
      gexhaustive C n h M acts view front lines = true → ∀ (s s₀ s' : σ), s₀ ∈ front →
        eqv s s₀ → HSteps G r s lines s' →
          ∃ u ∈ gcheckLines C n h M acts view front lines, eqv s' u
  | [], front, hx, s, s₀, s', hs₀, he, hst => by
    cases hst with
    | done hg =>
      obtain ⟨t, hg₀, het⟩ := hG _ _ _ he hg
      obtain ⟨u, hu, heu⟩ := C.exact hx hs₀ hg₀
      exact ⟨u, hu, C.pre.trans het heu⟩
  | ln :: lines, front, hx, s, s₀, s', hs₀, he, hst => by
    simp only [gexhaustive, Bool.and_eq_true] at hx
    cases hst with
    | step h₀ h₁ h₂ =>
      obtain ⟨t₀, hg₀, het⟩ := hG _ _ _ he h₀
      obtain ⟨u, hu, heu⟩ := C.exact hx.1.1 hs₀ hg₀
      obtain ⟨s₁', hw, he₁⟩ := hr _ _ _ u (C.pre.trans het heu) h₁
      exact gcheckLines_complete hG hr lines _ hx.2 _ s₁' s'
        ((checkLines_exact [ln] _ hx.1.2 _).2 ⟨u, hu, steps_single.2 hw⟩) he₁ h₂

/-- The validator's answer with hidden steps: `none` if a closure is not exact or a search gave
up, else the end states, exactly (`gverdict_exact`). -/
def gverdict (C : Closer σ G eqv) (n : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : Option (List σ) :=
  if gexhaustive C n h M acts view front lines then
    some (gcheckLines C n h M acts view front lines)
  else Option.none

theorem gverdict_some {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : gverdict C n h M acts view front lines = some ends) :
    gexhaustive C n h M acts view front lines = true ∧
      ends = gcheckLines C n h M acts view front lines := by
  unfold gverdict at hv
  split at hv
  · cases hv
    exact ⟨by assumption, rfl⟩
  · cases hv

/-- **Every listed end state is real**: it ends a behaviour with hidden steps between lines. -/
theorem gverdict_sound {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : gverdict C n h M acts view front lines = some ends) {s' : σ} (hm : s' ∈ ends) :
    ∃ s ∈ front, HSteps G (WStep h M acts view) s lines s' := by
  obtain ⟨-, rfl⟩ := gverdict_some hv
  exact gcheckLines_sound lines front s' hm

/-- **The verdict up to an equivalence.** With a closure that keeps one state per class of
`eqv`, when the model's handler, actions, view and gap respect `eqv`, every behaviour with
hidden steps between lines ends in a state that a listed state stands for. So an empty answer
is a rejection, as with the exact closure. -/
theorem gverdict_complete (hh : HSim eqv h h) (ha : ∀ l, PSim eqv (acts l) (acts l))
    (hview : ∀ s t, eqv s t → view s = view t) (hG : GapSim eqv G G) {front : List σ}
    {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : gverdict C n h M acts view front lines = some ends) {s s' : σ} (hs : s ∈ front)
    (hst : HSteps G (WStep h M acts view) s lines s') : ∃ u ∈ ends, eqv s' u := by
  obtain ⟨hx, rfl⟩ := gverdict_some hv
  exact gcheckLines_complete hG (fun _ _ _ _ he hw => wStep_sim hh M ha hview hw he) lines front
    hx s s s' hs (C.pre.refl s) hst

/-- A line the checker's handler and actions run, with the closure before every operation and
before the end, is a line with hidden steps. -/
theorem wStepIn_of_closer {s s' : σ} {ln : Line Lab W Ob}
    (hw : WStep (C.handler h) M (C.acts acts) view s ln s') : WStepIn G h M acts view s ln s' := by
  obtain ⟨tr, a, hw', hr, hacc⟩ := hw
  obtain ⟨t, hr, hg⟩ := runL_trail_sound C.gapSound hr
  exact ⟨tr, a, t, hw', runL_within
    (fun _ _ _ _ ho => run_hid.2 (run_hidden_sound C.gapSound ho)) hr, hg, hacc⟩

/-- A line with hidden steps, from a state another stands for, is a line the checker runs from
that other state. -/
theorem closer_of_wStepIn (hh : HSim eqv h h) (ha : ∀ l, PSim eqv (acts l) (acts l))
    (hview : ∀ s t, eqv s t → view s = view t) (hG : GapSim eqv G G) {s s' t : σ}
    {ln : Line Lab W Ob} (he : eqv s t) (hw : WStepIn G h M acts view s ln s') :
    ∃ t', WStep (C.handler h) M (C.acts acts) view t ln t' ∧ eqv s' t' := by
  obtain ⟨tr, a, t₁, hw', hr, hg, hacc⟩ := hw
  have hsim : HSim eqv (Handler.hid G h) (C.handler h) := by
    intro β c s₁ s₂ b s₁' hR ho
    obtain ⟨u₁, hg₁, ho⟩ := run_hid.1 ho
    obtain ⟨u₂, hrun, he₂⟩ := C.act_sim (ε := ε) hG hR hg₁
    obtain ⟨s₂', ho₂, he₂'⟩ := hh β c _ _ _ _ he₂ ho
    exact ⟨s₂', Act.run_bind.2 (Or.inl ⟨(), u₂, hrun, ho₂⟩), he₂'⟩
  obtain ⟨o₂, ho₂, hex, he'⟩ := runL_sim hsim hr trivial _ _ (ha _) he
  cases o₂ with
  | err _ _ => cases hex
  | ok a₂ t₂ =>
    cases hex
    obtain ⟨u, hrun, heu⟩ := C.act_sim (ε := ε) hG he' hg
    refine ⟨u, ⟨tr, a, hw', runL_trail_of ho₂ hrun, ?_⟩, heu⟩
    rw [← accepts_congr ln (hview _ _ heu)]
    exact hacc

/-- **Every listed end state is real, with hidden steps inside actions**: with `C.handler h` and
`C.acts acts` the frontier is also closed before every operation and before each line's
observation. -/
theorem gverdict_sound_in {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : gverdict C n (C.handler h) M (C.acts acts) view front lines = some ends) {s' : σ}
    (hm : s' ∈ ends) : ∃ s ∈ front, HSteps G (WStepIn G h M acts view) s lines s' := by
  obtain ⟨s, hs, hst⟩ := gverdict_sound hv hm
  exact ⟨s, hs, hst.mono (fun _ _ hg => hg) fun _ _ _ => wStepIn_of_closer⟩

/-- **The verdict up to an equivalence, with hidden steps inside actions.** -/
theorem gverdict_complete_in (hh : HSim eqv h h) (ha : ∀ l, PSim eqv (acts l) (acts l))
    (hview : ∀ s t, eqv s t → view s = view t) (hG : GapSim eqv G G) {front : List σ}
    {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : gverdict C n (C.handler h) M (C.acts acts) view front lines = some ends) {s s' : σ}
    (hs : s ∈ front) (hst : HSteps G (WStepIn G h M acts view) s lines s') :
    ∃ u ∈ ends, eqv s' u := by
  obtain ⟨hx, rfl⟩ := gverdict_some hv
  exact gcheckLines_complete hG (fun _ _ _ _ he hw => closer_of_wStepIn hh ha hview hG he hw)
    lines front hx s s s' hs (C.pre.refl s) hst

end Log

/-! ### Closures sound for equality: exact verdicts -/

section LogEq

variable {G : σ → σ → Prop} {C : Closer σ G} {n : Nat} {h : Handler E σ ε} {M : Matcher E W}
  {acts : Lab → Prog E σ ε α} {view : σ → Ob}

theorem hsim_self (h : Handler E σ ε) : HSim Eq h h := hsim_of_within fun _ _ _ _ ho => ho

/-- Exact, when every closure is exact and no search gave up. -/
theorem gcheckLines_exact (lines : List (Line Lab W Ob)) (front : List σ)
    (hx : gexhaustive C n h M acts view front lines = true) (s' : σ) :
    s' ∈ gcheckLines C n h M acts view front lines ↔
      ∃ s ∈ front, HSteps G (WStep h M acts view) s lines s' := by
  refine ⟨gcheckLines_sound lines front s', ?_⟩
  rintro ⟨s, hs, hst⟩
  obtain ⟨u, hu, rfl⟩ := gcheckLines_complete (gapSim_refl G)
    (fun s ln s' t he hw => ⟨s', he ▸ hw, rfl⟩) lines front hx s s s' hs rfl hst
  exact hu

/-- **The verdict with hidden steps is exact**: an empty answer is a rejection. -/
theorem gverdict_exact {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : gverdict C n h M acts view front lines = some ends) (s' : σ) :
    s' ∈ ends ↔ ∃ s ∈ front, HSteps G (WStep h M acts view) s lines s' := by
  obtain ⟨hx, rfl⟩ := gverdict_some hv
  exact gcheckLines_exact lines front hx s'

/-- **The verdict with hidden steps inside actions is exact.** With `C.handler h` and
`C.acts acts` the frontier is also closed before every operation and before each line's
observation, and the answer is exact for behaviours with a gap in each of those places, before
each line and after the last. -/
theorem gverdict_exact_in {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : gverdict C n (C.handler h) M (C.acts acts) view front lines = some ends) (s' : σ) :
    s' ∈ ends ↔ ∃ s ∈ front, HSteps G (WStepIn G h M acts view) s lines s' := by
  refine ⟨gverdict_sound_in hv, ?_⟩
  rintro ⟨s, hs, hst⟩
  obtain ⟨u, hu, rfl⟩ := gverdict_complete_in (hsim_self h) (fun l => psim_refl (acts l))
    (fun _ _ he => he ▸ rfl) (gapSim_refl G) hv hs hst
  exact hu

end LogEq

/-! ## The two gaps: any number of hidden steps, and at most `k` -/

section Verdicts

variable {eqv : σ → σ → Prop}

/-- The end states of a log with any number of hidden steps between lines, found with loop fuel
`n` and closure bound `k`. -/
abbrev hcheckLines (Hd : Hidden σ eqv) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : List σ :=
  gcheckLines (Hd.closer n k) n h M acts view front lines

/-- The verdict for any number of hidden steps between lines. It is `none` unless every closure
saturates within `k`, so it answers only where the hidden reach is finite: for a hidden clock,
counter or retransmission it never answers, and `hverdictK` is the verdict to use. -/
abbrev hverdict (Hd : Hidden σ eqv) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : Option (List σ) :=
  gverdict (Hd.closer n k) n h M acts view front lines

/-- The verdict for at most `k` hidden steps per gap. It answers whenever no search gave up, and
an empty answer rejects every behaviour with at most `k` hidden steps per gap. -/
abbrev hverdictK (Hd : Hidden σ eqv) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : Option (List σ) :=
  gverdict (Hd.closerK n k) n h M acts view front lines

/-- The end states with hidden steps inside actions as well, at most `k` per gap. -/
abbrev hcheckLinesKIn (Hd : Hidden σ eqv) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : List σ :=
  gcheckLines (Hd.closerK n k) n ((Hd.closerK n k).handler h) M ((Hd.closerK n k).acts acts) view
    front lines

/-- `hverdict` with hidden steps inside actions as well: before every operation and before each
line's observation. -/
abbrev hverdictIn (Hd : Hidden σ eqv) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : Option (List σ) :=
  gverdict (Hd.closer n k) n ((Hd.closer n k).handler h) M ((Hd.closer n k).acts acts) view front
    lines

/-- `hverdictK` with hidden steps inside actions as well. -/
abbrev hverdictKIn (Hd : Hidden σ eqv) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : Option (List σ) :=
  gverdict (Hd.closerK n k) n ((Hd.closerK n k).handler h) M ((Hd.closerK n k).acts acts) view
    front lines

end Verdicts

section VerdictsEq

variable {n k : Nat} {h : Handler E σ ε} {M : Matcher E W} {acts : Lab → Prog E σ ε α}
  {view : σ → Ob} {Hd : Hidden σ}

theorem hcheckLines_sound (lines : List (Line Lab W Ob)) (front : List σ) (s' : σ)
    (hm : s' ∈ hcheckLines Hd n k h M acts view front lines) :
    ∃ s ∈ front, HSteps (Reach Hd.rel) (WStep h M acts view) s lines s' :=
  gcheckLines_sound lines front s' hm

/-- **The verdict with hidden steps is exact**: an empty answer is a rejection. -/
theorem hverdict_exact {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : hverdict Hd n k h M acts view front lines = some ends) (s' : σ) :
    s' ∈ ends ↔ ∃ s ∈ front, HSteps (Reach Hd.rel) (WStep h M acts view) s lines s' :=
  gverdict_exact hv s'

/-- **The bounded verdict is exact relative to `k`**: an empty answer rejects every behaviour
with at most `k` hidden steps before each line and after the last. -/
theorem hverdictK_exact {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : hverdictK Hd n k h M acts view front lines = some ends) (s' : σ) :
    s' ∈ ends ↔ ∃ s ∈ front, HSteps (ReachK Hd.rel k) (WStep h M acts view) s lines s' :=
  gverdict_exact hv s'

/-- **Exact with hidden steps inside actions.** -/
theorem hverdictIn_exact {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : hverdictIn Hd n k h M acts view front lines = some ends) (s' : σ) :
    s' ∈ ends ↔ ∃ s ∈ front,
      HSteps (Reach Hd.rel) (WStepIn (Reach Hd.rel) h M acts view) s lines s' :=
  gverdict_exact_in hv s'

theorem hverdictKIn_exact {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : hverdictKIn Hd n k h M acts view front lines = some ends) (s' : σ) :
    s' ∈ ends ↔ ∃ s ∈ front,
      HSteps (ReachK Hd.rel k) (WStepIn (ReachK Hd.rel k) h M acts view) s lines s' :=
  gverdict_exact_in hv s'

/-- A rejection by the unbounded verdict is a rejection by the bounded one, for any bound. -/
theorem hverdictK_of_reject {front : List σ} {lines : List (Line Lab W Ob)}
    (hv : hverdict Hd n k h M acts view front lines = some []) {k' : Nat} {ends : List σ}
    (hv' : hverdictK Hd n k' h M acts view front lines = some ends) : ends = [] := by
  cases ends with
  | nil => rfl
  | cons s' _ =>
    obtain ⟨s, hs, hst⟩ := (hverdictK_exact hv' s').1 (List.mem_cons_self ..)
    have := (hverdict_exact hv s').2 ⟨s, hs, hst.mono (fun _ _ h => h.reach) fun _ _ _ h => h⟩
    exact absurd this List.not_mem_nil

theorem hcheckLines_mono {n' k' : Nat} (hn : n ≤ n') (hk : k ≤ k') :
    ∀ (lines : List (Line Lab W Ob)) (front front' : List σ), (∀ s ∈ front, s ∈ front') →
      ∀ s', s' ∈ hcheckLines Hd n k h M acts view front lines →
        s' ∈ hcheckLines Hd n' k' h M acts view front' lines
  | [], _, _, hf, _, hm => Hidden.close_mono hn hk hf hm
  | ln :: lines, front, front', hf, s', hm => by
    refine hcheckLines_mono hn hk lines _ _ ?_ s' hm
    exact checkLines_mono hn [ln] _ _ (fun s hs => Hidden.close_mono hn hk hf hs)

/-- Complete, for listed handlers and actions and a complete `Hidden`: every logged behaviour
with hidden steps between lines is found with enough fuel. -/
theorem hcheckLines_complete (M : Matcher E W) (hh : ∀ β (c : E β), (h β c).Listed)
    (ha : ∀ l, Listed (acts l)) (hc : Hd.Complete) {s s' : σ} {lines : List (Line Lab W Ob)}
    (hs : HSteps (Reach Hd.rel) (WStep h M acts view) s lines s') :
    ∃ n k, ∀ front, s ∈ front → s' ∈ hcheckLines Hd n k h M acts view front lines := by
  induction hs with
  | done hr => exact Hidden.close_complete hc hr
  | @step s t s₁ s' ln ls h₀ h₁ _ ih =>
    obtain ⟨n₀, k₀, h₀⟩ := Hidden.close_complete hc h₀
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
      Hidden.close_mono hn₀ (Nat.le_max_left k₀ k₂) (fun _ h => h) (h₀ front hf)
    exact checkLines_mono hn₁ [ln] [t] _
      (fun u hu => by rw [List.mem_singleton] at hu; subst hu; exact ht) _
      (h₁ [t] (List.mem_singleton_self _))

end VerdictsEq

/-! ## Enough fuel, with hidden steps inside actions

The handler the validator runs inside actions (`Closer.handler`) is not `Listed`: where a
closure is not known to be exact its step is a choice over a predicate. Its listed part is
found all the same (`gapAct`), and that is enough: a behaviour takes finitely many hidden
steps, the closure of each is found with some fuel, and what the evaluator finds under the
listed part it finds under the whole (`Act.eval_sub`). -/

section Fuel

variable {h : Handler E σ ε} {M : Matcher E W} {acts : Lab → Prog E σ ε α} {view : σ → Ob}

/-- The validator finds at least as much, inside actions as between lines, with more fuel and a
closure that lists more. -/
theorem gcheckLinesIn_sub {G G' : σ → σ → Prop} {eqv eqv' : σ → σ → Prop} {C : Closer σ G eqv}
    {C' : Closer σ G' eqv'} {n n' : Nat} (hn : n ≤ n')
    (hl : ∀ front front', (∀ s ∈ front, s ∈ front') → ∀ s ∈ C.list front, s ∈ C'.list front') :
    ∀ (lines : List (Line Lab W Ob)) (front front' : List σ), (∀ s ∈ front, s ∈ front') →
      ∀ s', s' ∈ gcheckLines C n (C.handler h) M (C.acts acts) view front lines →
        s' ∈ gcheckLines C' n' (C'.handler h) M (C'.acts acts) view front' lines
  | [], front, front', hf, s', hm => hl front front' hf s' hm
  | ln :: lines, front, front', hf, s', hm => by
    refine gcheckLinesIn_sub hn hl lines _ _ ?_ s' hm
    intro s₁ hs₁
    have hsub : Act.Sub (ε := ε) C.act C'.act :=
      gapAct_sub fun t t' hm => hl [t] [t] (fun _ h => h) t' hm
    simp only [checkLines, List.mem_flatMap] at hs₁ ⊢
    obtain ⟨t, ht, hm₁⟩ := hs₁
    exact ⟨t, hl front front' hf t ht, lineEnds_trail_sub (hidden_sub hsub h) hsub hn hm₁⟩

variable {Hd : Hidden σ}

/-- The closure of one state as a listed step: the listed part of the validator's gap. -/
def Hidden.listAct (Hd : Hidden σ) (n k : Nat) : Act σ ε Unit :=
  gapAct (ReachK Hd.rel k) (fun _ => true) fun s => Hd.close n k [s]

theorem Hidden.listed_listAct (n k : Nat) : (Hd.listAct (ε := ε) n k).Listed := by
  refine ⟨Act.listed_pick, fun b s => ?_⟩
  cases b
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem Hidden.run_listAct {n k : Nat} {s : σ} {o : Out σ ε Unit} :
    (Hd.listAct n k).Run s o ↔ ∃ s', s' ∈ Hd.close n k [s] ∧ o = .ok () s' := by
  unfold Hidden.listAct
  rw [run_gapAct]
  simp

theorem Hidden.listAct_mono {n n' k : Nat} (hn : n ≤ n') {s : σ} {o : Out σ ε Unit}
    (ho : (Hd.listAct n k).Run s o) : (Hd.listAct n' k).Run s o := by
  obtain ⟨s', hm, rfl⟩ := Hidden.run_listAct.1 ho
  exact Hidden.run_listAct.2
    ⟨s', Hidden.close_mono hn (Nat.le_refl k) (fun _ h => h) hm, rfl⟩

theorem Hidden.within_listed {n n' k : Nat} (hn : n ≤ n') (h : Handler E σ ε) :
    Within (Handler.hidden (Hd.listAct n k) h) (Handler.hidden (Hd.listAct n' k) h) := by
  intro β c s o ho
  rcases Act.run_bind.1 ho with ⟨u, t, hx, hf⟩ | ⟨e, t, hx, he⟩
  · exact Act.run_bind.2 (Or.inl ⟨u, t, Hidden.listAct_mono hn hx, hf⟩)
  · exact Act.run_bind.2 (Or.inr ⟨e, t, Hidden.listAct_mono hn hx, he⟩)

/-- A run with at most `k` hidden steps before each operation is a run under the listed
closure, with enough fuel. -/
theorem runL_listed_of_hid (hc : Hd.Complete) {k : Nat} {β : Type} {x : Prog E σ ε β} {s : σ}
    {tr : List (Event E)} {o : Out σ ε β}
    (hr : RunL (Handler.hid (ReachK Hd.rel k) h) x s tr o) :
    ∃ n, RunL (Handler.hidden (Hd.listAct n k) h) x s tr o := by
  induction hr with
  | act hx => exact ⟨0, .act hx⟩
  | @op _ c s o ho =>
    obtain ⟨t, hg, ho⟩ := run_hid.1 ho
    obtain ⟨n, hn⟩ := Hidden.close_completeK hc hg
    exact ⟨n, .op (Act.run_bind.2 (Or.inl ⟨(), t,
      Hidden.run_listAct.2 ⟨t, hn [s] (List.mem_singleton_self _), rfl⟩, ho⟩))⟩
  | bindOk _ _ ih₁ ih₂ =>
    obtain ⟨n₁, h₁⟩ := ih₁
    obtain ⟨n₂, h₂⟩ := ih₂
    exact ⟨max n₁ n₂, .bindOk
      (runL_within (Hidden.within_listed (Nat.le_max_left ..) h) h₁)
      (runL_within (Hidden.within_listed (Nat.le_max_right ..) h) h₂)⟩
  | bindErr _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, .bindErr hn⟩
  | loop _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, .loop hn⟩

/-- **One line with hidden steps inside it is found**, with enough fuel, and with any more. -/
theorem lineIn_complete (hh : ∀ β (c : E β), (h β c).Listed) (ha : ∀ l, Listed (acts l))
    (hc : Hd.Complete) {k : Nat} {s s' : σ} {ln : Line Lab W Ob}
    (hw : WStepIn (ReachK Hd.rel k) h M acts view s ln s') :
    ∃ n, ∀ n', n ≤ n' → s' ∈ lineEnds n' ((Hd.closerK n' k).handler h) M
      ((Hd.closerK n' k).acts acts ln.lab) (ln.accepts view) s ln.ops := by
  obtain ⟨tr, a, t, hw', hr, hg, hacc⟩ := hw
  obtain ⟨n₁, h₁⟩ := runL_listed_of_hid hc hr
  obtain ⟨n₂, h₂⟩ := Hidden.close_completeK hc hg
  have hrun : RunL (Handler.hidden (Hd.listAct (max n₁ n₂) k) h)
      (trail (Hd.listAct (max n₁ n₂) k) (acts ln.lab)) s tr (.ok a s') :=
    runL_trail_of (runL_within (Hidden.within_listed (Nat.le_max_left ..) h) h₁)
      (Hidden.listAct_mono (Nat.le_max_right n₁ n₂)
        (Hidden.run_listAct.2 ⟨s', h₂ [t] (List.mem_singleton_self _), rfl⟩))
  obtain ⟨m, hm⟩ := lineEnds_complete M
    (h := Handler.hidden (Hd.listAct (max n₁ n₂) k) h)
    (fun β c => show Act.Listed (Act.bind _ _) from ⟨Hidden.listed_listAct _ _, fun _ => hh β c⟩)
    (x := trail (Hd.listAct (max n₁ n₂) k) (acts ln.lab))
    ⟨ha ln.lab, fun _ => ⟨Hidden.listed_listAct _ _, fun _ => Act.listed_det⟩⟩ hrun hacc
  rw [← hw'] at hm
  refine ⟨max (max n₁ n₂) m, fun n' hn' => ?_⟩
  have hsub : Act.Sub (ε := ε) (Hd.listAct (max n₁ n₂) k) (Hd.closerK n' k).act :=
    gapAct_sub fun _ _ hm => Hidden.close_mono
      (Nat.le_trans (Nat.le_max_left ..) hn') (Nat.le_refl k) (fun _ h => h) hm
  exact lineEnds_trail_sub (hidden_sub hsub h) hsub (Nat.le_trans (Nat.le_max_right ..) hn') hm

theorem hcheckLinesKIn_mono {n n' k : Nat} (hn : n ≤ n') (lines : List (Line Lab W Ob))
    (front front' : List σ) (hf : ∀ s ∈ front, s ∈ front') (s' : σ)
    (hm : s' ∈ hcheckLinesKIn Hd n k h M acts view front lines) :
    s' ∈ hcheckLinesKIn Hd n' k h M acts view front' lines :=
  gcheckLinesIn_sub hn
    (fun _ _ hf _ hs => Hidden.close_mono hn (Nat.le_refl k) hf hs) lines front front' hf s' hm

/-- **Complete with hidden steps inside actions, at most `k` per gap**: for listed handlers and
actions and a complete `Hidden`, every behaviour with at most `k` hidden steps before each
operation, before each observation, before each line and after the last is found with enough
fuel. -/
theorem hcheckLinesKIn_complete (M : Matcher E W) (hh : ∀ β (c : E β), (h β c).Listed)
    (ha : ∀ l, Listed (acts l)) (hc : Hd.Complete) {k : Nat} {s s' : σ}
    {lines : List (Line Lab W Ob)}
    (hs : HSteps (ReachK Hd.rel k) (WStepIn (ReachK Hd.rel k) h M acts view) s lines s') :
    ∃ n, ∀ front, s ∈ front → s' ∈ hcheckLinesKIn Hd n k h M acts view front lines := by
  induction hs with
  | done hr => exact Hidden.close_completeK hc hr
  | @step s t s₁ s' ln ls h₀ h₁ _ ih =>
    obtain ⟨n₀, h₀⟩ := Hidden.close_completeK hc h₀
    obtain ⟨n₁, h₁⟩ := lineIn_complete hh ha hc h₁
    obtain ⟨n₂, ih⟩ := ih
    refine ⟨max n₀ (max n₁ n₂), fun front hf => ?_⟩
    have hn₀ : n₀ ≤ max n₀ (max n₁ n₂) := Nat.le_max_left ..
    have hn₁ : n₁ ≤ max n₀ (max n₁ n₂) :=
      Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
    have hn₂ : n₂ ≤ max n₀ (max n₁ n₂) :=
      Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
    refine hcheckLinesKIn_mono hn₂ ls [s₁] _ ?_ s' (ih [s₁] (List.mem_singleton_self _))
    intro u hu
    rw [List.mem_singleton] at hu
    subst hu
    have ht : t ∈ Hd.close (max n₀ (max n₁ n₂)) k front :=
      Hidden.close_mono hn₀ (Nat.le_refl k) (fun _ h => h) (h₀ front hf)
    simp only [checkLines, List.mem_flatMap]
    exact ⟨t, ht, h₁ _ hn₁⟩

/-- A run with any number of hidden steps before each operation takes at most some `k`. -/
theorem runL_hidK_of_hid {H : σ → σ → Prop} {β : Type} {x : Prog E σ ε β} {s : σ}
    {tr : List (Event E)} {o : Out σ ε β} (hr : RunL (Handler.hid (Reach H) h) x s tr o) :
    ∃ k, RunL (Handler.hid (ReachK H k) h) x s tr o := by
  have hmono : ∀ {k k' : Nat}, k ≤ k' →
      Within (Handler.hid (ReachK H k) h) (Handler.hid (ReachK H k') h) :=
    fun hk => within_hid_mono (fun _ _ hg => hg.mono (fun _ _ h => h) hk) h
  induction hr with
  | act hx => exact ⟨0, .act hx⟩
  | op ho =>
    obtain ⟨t, hg, ho⟩ := run_hid.1 ho
    obtain ⟨k, hk⟩ := reach_iff_reachK.1 hg
    exact ⟨k, .op (run_hid.2 ⟨t, hk, ho⟩)⟩
  | bindOk _ _ ih₁ ih₂ =>
    obtain ⟨k₁, h₁⟩ := ih₁
    obtain ⟨k₂, h₂⟩ := ih₂
    exact ⟨max k₁ k₂, .bindOk (runL_within (hmono (Nat.le_max_left ..)) h₁)
      (runL_within (hmono (Nat.le_max_right ..)) h₂)⟩
  | bindErr _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k, .bindErr hk⟩
  | loop _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k, .loop hk⟩

/-- A behaviour with any number of hidden steps per gap has at most some `k` per gap. -/
theorem hstepsIn_bounded {H : σ → σ → Prop} {s s' : σ} {lines : List (Line Lab W Ob)}
    (hs : HSteps (Reach H) (WStepIn (Reach H) h M acts view) s lines s') :
    ∃ k, HSteps (ReachK H k) (WStepIn (ReachK H k) h M acts view) s lines s' := by
  have hmono : ∀ {k k' : Nat}, k ≤ k' → ∀ s t, ReachK H k s t → ReachK H k' s t :=
    fun hk _ _ hg => hg.mono (fun _ _ h => h) hk
  induction hs with
  | done hr =>
    obtain ⟨k, hk⟩ := reach_iff_reachK.1 hr
    exact ⟨k, .done hk⟩
  | @step _ u _ _ _ _ h₀ h₁ _ ih =>
    obtain ⟨k₀, h₀⟩ := reach_iff_reachK.1 h₀
    obtain ⟨tr, a, t, hw, hr, hg, hacc⟩ := h₁
    obtain ⟨k₁, h₁⟩ := runL_hidK_of_hid hr
    obtain ⟨k₂, h₂⟩ := reach_iff_reachK.1 hg
    obtain ⟨k₃, h₃⟩ := ih
    refine ⟨max (max k₀ k₁) (max k₂ k₃), .step (t := u) ?_ ⟨tr, a, t, hw, ?_, ?_, hacc⟩ ?_⟩
    · exact hmono (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)) _ _ h₀
    · exact runL_within (within_hid_mono
        (hmono (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..))) h) h₁
    · exact hmono (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) _ _ h₂
    · exact h₃.mono (hmono (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))
        fun _ _ _ hw => hw.mono (hmono (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))

/-- **Complete with hidden steps inside actions**: every behaviour with hidden steps before
operations, before observations and between lines is found by the validator of `hverdictIn`
with enough fuel and closure bound. -/
theorem hcheckLinesIn_complete (M : Matcher E W) (hh : ∀ β (c : E β), (h β c).Listed)
    (ha : ∀ l, Listed (acts l)) (hc : Hd.Complete) {s s' : σ} {lines : List (Line Lab W Ob)}
    (hs : HSteps (Reach Hd.rel) (WStepIn (Reach Hd.rel) h M acts view) s lines s') :
    ∃ n k, ∀ front, s ∈ front →
      s' ∈ gcheckLines (Hd.closer n k) n ((Hd.closer n k).handler h) M
        ((Hd.closer n k).acts acts) view front lines := by
  obtain ⟨k, hk⟩ := hstepsIn_bounded hs
  obtain ⟨n, hn⟩ := hcheckLinesKIn_complete M hh ha hc hk
  exact ⟨n, k, fun front hf => gcheckLinesIn_sub (C := Hd.closerK n k) (C' := Hd.closer n k)
    (Nat.le_refl n) (fun _ _ hf s hs => Hidden.close_mono (Nat.le_refl n) (Nat.le_refl k) hf hs)
    lines front front (fun _ h => h) s' (hn front hf)⟩

/-- The same, for every larger fuel and closure bound. -/
theorem hcheckLinesIn_complete_mono (M : Matcher E W) (hh : ∀ β (c : E β), (h β c).Listed)
    (ha : ∀ l, Listed (acts l)) (hc : Hd.Complete) {s s' : σ} {lines : List (Line Lab W Ob)}
    (hs : HSteps (Reach Hd.rel) (WStepIn (Reach Hd.rel) h M acts view) s lines s') :
    ∃ n k, ∀ n' k', n ≤ n' → k ≤ k' → ∀ front, s ∈ front →
      s' ∈ gcheckLines (Hd.closer n' k') n' ((Hd.closer n' k').handler h) M
        ((Hd.closer n' k').acts acts) view front lines := by
  obtain ⟨n, k, hn⟩ := hcheckLinesIn_complete M hh ha hc hs
  exact ⟨n, k, fun n' k' hn' hk' front hf =>
    gcheckLinesIn_sub (C := Hd.closer n k) (C' := Hd.closer n' k') hn'
      (fun _ _ hf s hs => Hidden.close_mono hn' hk' hf hs) lines front front (fun _ h => h) s'
      (hn front hf)⟩

end Fuel

/-! ## The driver theorem with hidden steps -/

section Driver

variable {σ₁ σ₂ : Type}

/-- A simulating driver whose gaps the model's gaps simulate writes only logs the model
explains. `G₁` is any relation: it is what the implementation does where the log says nothing,
and need not be computable. -/
theorem hsteps_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂)
    {s₁ s₁' : σ₁} {lines : List (Line Lab W Ob)}
    (hs : HSteps G₁ (WStep h₁ M acts₁ view₁) s₁ lines s₁') :
    ∀ s₂, R s₁ s₂ → ∃ s₂', HSteps G₂ (WStep h₂ M acts₂ view₂) s₂ lines s₂' ∧ R s₁' s₂' := by
  refine hsteps_sim_gen hG (fun t₁ ln t₁' t₂ hR hw => ?_) hs
  exact wStep_sim hh M ha hv hw hR

/-- The same with hidden steps inside actions: before every operation and before each line's
observation. -/
theorem hstepsIn_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂)
    {s₁ s₁' : σ₁} {lines : List (Line Lab W Ob)}
    (hs : HSteps G₁ (WStepIn G₁ h₁ M acts₁ view₁) s₁ lines s₁') :
    ∀ s₂, R s₁ s₂ →
      ∃ s₂', HSteps G₂ (WStepIn G₂ h₂ M acts₂ view₂) s₂ lines s₂' ∧ R s₁' s₂' := by
  refine hsteps_sim_gen hG (fun t₁ ln t₁' t₂ hR hw => ?_) hs
  exact wStepIn_sim hh M ha hv hG hw hR

/-- **The driver theorem with hidden steps between lines.** When the validator answers, it does
not reject the log: some end state it lists is related to the driver's. -/
theorem gverdict_accepts {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂) (C : Closer σ₂ G₂)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStep h₁ M acts₁ view₁) s₁ lines s₁') {n : Nat} {ends : List σ₂}
    (hver : gverdict C n h₂ M acts₂ view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ := hsteps_sim hh M ha hv hG hs s₂ hR
  exact ⟨s₂', (gverdict_exact hver s₂').2 ⟨s₂, List.mem_singleton_self _, hst⟩, hR'⟩

/-- **The driver theorem with hidden steps inside actions.** The driver's log has gaps before
each operation, before each line's observation, before each line and after the last. The
obligations are those of the theorem between lines: `HSim` for the handlers and `GapSim` for the
gaps. -/
theorem gverdict_accepts_in {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂) (C : Closer σ₂ G₂)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStepIn G₁ h₁ M acts₁ view₁) s₁ lines s₁') {n : Nat}
    {ends : List σ₂}
    (hver : gverdict C n (C.handler h₂) M (C.acts acts₂) view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ := hstepsIn_sim hh M ha hv hG hs s₂ hR
  exact ⟨s₂', (gverdict_exact_in hver s₂').2 ⟨s₂, List.mem_singleton_self _, hst⟩, hR'⟩

/-- **The driver theorem with a closure up to an equivalence**, between lines and inside
actions. The model respects `eqv` (`hh₂`, `ha₂`, `hv₂`, `hG₂`); then the driver's end state is
related to a state that a listed end state stands for. -/
theorem gverdict_accepts_up {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂) {eqv : σ₂ → σ₂ → Prop}
    (C : Closer σ₂ G₂ eqv) (hh₂ : HSim eqv h₂ h₂) (ha₂ : ∀ l, PSim eqv (acts₂ l) (acts₂ l))
    (hv₂ : ∀ s t, eqv s t → view₂ s = view₂ t) (hG₂ : GapSim eqv G₂ G₂)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStepIn G₁ h₁ M acts₁ view₁) s₁ lines s₁') {n : Nat}
    {ends : List σ₂}
    (hver : gverdict C n (C.handler h₂) M (C.acts acts₂) view₂ [s₂] lines = some ends) :
    ∃ u ∈ ends, ∃ s₂', R s₁' s₂' ∧ eqv s₂' u := by
  obtain ⟨s₂', hst, hR'⟩ := hstepsIn_sim hh M ha hv hG hs s₂ hR
  obtain ⟨u, hu, he⟩ := gverdict_complete_in hh₂ ha₂ hv₂ hG₂ hver (List.mem_singleton_self _) hst
  exact ⟨u, hu, s₂', hR', he⟩

/-- The driver theorem for any number of hidden steps between lines: each hidden step of the
driver is matched by zero or more of the model's. -/
theorem hverdict_accepts {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {H₁ : σ₁ → σ₁ → Prop} {Hd : Hidden σ₂} (hH : HiddenSim R H₁ Hd.rel)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps (Reach H₁) (WStep h₁ M acts₁ view₁) s₁ lines s₁') {n k : Nat} {ends : List σ₂}
    (hver : hverdict Hd n k h₂ M acts₂ view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' :=
  gverdict_accepts hh M ha hv (reach_sim hH) (Hd.closer n k) hR hs hver

/-- The same with hidden steps inside actions. -/
theorem hverdictIn_accepts {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {H₁ : σ₁ → σ₁ → Prop} {Hd : Hidden σ₂} (hH : HiddenSim R H₁ Hd.rel)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps (Reach H₁) (WStepIn (Reach H₁) h₁ M acts₁ view₁) s₁ lines s₁')
    {n k : Nat} {ends : List σ₂}
    (hver : hverdictIn Hd n k h₂ M acts₂ view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' :=
  gverdict_accepts_in hh M ha hv (reach_sim hH) (Hd.closer n k) hR hs hver

/-- A hidden relation that respects `eqv` has a reach that respects it. -/
theorem Hidden.reach_cong {σ : Type} {eqv : σ → σ → Prop} (Hd : Hidden σ eqv) :
    GapSim eqv (Reach Hd.rel) (Reach Hd.rel) :=
  reach_sim fun _ _ _ he hr => by
    obtain ⟨t', hr', he'⟩ := Hd.cong he hr
    exact ⟨t', Reach.step hr' (Reach.refl _), he'⟩

/-- **The driver theorem with a closure that keeps one state per class of `eqv`**, for any
number of hidden steps between lines and inside actions. The model's handler, actions and view
respect `eqv`; the driver's end state is related to a state that a listed end state stands
for. -/
theorem hverdictIn_accepts_up {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {H₁ : σ₁ → σ₁ → Prop} {eqv : σ₂ → σ₂ → Prop} {Hd : Hidden σ₂ eqv}
    (hH : HiddenSim R H₁ Hd.rel) (hh₂ : HSim eqv h₂ h₂)
    (ha₂ : ∀ l, PSim eqv (acts₂ l) (acts₂ l)) (hv₂ : ∀ s t, eqv s t → view₂ s = view₂ t)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps (Reach H₁) (WStepIn (Reach H₁) h₁ M acts₁ view₁) s₁ lines s₁')
    {n k : Nat} {ends : List σ₂}
    (hver : hverdictIn Hd n k h₂ M acts₂ view₂ [s₂] lines = some ends) :
    ∃ u ∈ ends, ∃ s₂', R s₁' s₂' ∧ eqv s₂' u :=
  gverdict_accepts_up hh M ha hv (reach_sim hH) (Hd.closer n k) hh₂ ha₂ hv₂ Hd.reach_cong hR hs
    hver

/-- **The driver theorem relative to `k`, with a multiplier**: a driver that takes at most `k`
hidden steps per gap, each matched by at most `m` of the model's, is never rejected by the
verdict bounded by `m * k`. A driver whose background step is a batch of model steps is
covered. -/
theorem hverdictK_accepts_mul {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {H₁ : σ₁ → σ₁ → Prop} {Hd : Hidden σ₂} {m : Nat} (hH : GapSim R H₁ (ReachK Hd.rel m))
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂) {n k : Nat}
    (hs : HSteps (ReachK H₁ k) (WStep h₁ M acts₁ view₁) s₁ lines s₁') {ends : List σ₂}
    (hver : hverdictK Hd n (m * k) h₂ M acts₂ view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' :=
  gverdict_accepts hh M ha hv (reachK_sim_mul hH k) (Hd.closerK n (m * k)) hR hs hver

/-- The same with hidden steps inside actions. -/
theorem hverdictKIn_accepts_mul {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂) (M : Matcher E W)
    {acts₁ : Lab → Prog E σ₁ ε α} {acts₂ : Lab → Prog E σ₂ ε α}
    (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob}
    (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂) {H₁ : σ₁ → σ₁ → Prop} {Hd : Hidden σ₂}
    {m : Nat} (hH : GapSim R H₁ (ReachK Hd.rel m)) {s₁ s₁' : σ₁} {s₂ : σ₂}
    {lines : List (Line Lab W Ob)} (hR : R s₁ s₂) {n k : Nat}
    (hs : HSteps (ReachK H₁ k) (WStepIn (ReachK H₁ k) h₁ M acts₁ view₁) s₁ lines s₁')
    {ends : List σ₂}
    (hver : hverdictKIn Hd n (m * k) h₂ M acts₂ view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' :=
  gverdict_accepts_in hh M ha hv (reachK_sim_mul hH k) (Hd.closerK n (m * k)) hR hs hver

/-- The driver theorem relative to `k`: a driver that takes at most `k` hidden steps per gap,
each matched by at most one of the model's, is never rejected by the bounded verdict. -/
theorem hverdictK_accepts {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {H₁ : σ₁ → σ₁ → Prop} {Hd : Hidden σ₂} (hH : HiddenSim1 R H₁ Hd.rel)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂) {n k : Nat}
    (hs : HSteps (ReachK H₁ k) (WStep h₁ M acts₁ view₁) s₁ lines s₁') {ends : List σ₂}
    (hver : hverdictK Hd n k h₂ M acts₂ view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' :=
  gverdict_accepts hh M ha hv (reachK_sim hH k) (Hd.closerK n k) hR hs hver

/-- The same with hidden steps inside actions. -/
theorem hverdictKIn_accepts {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {H₁ : σ₁ → σ₁ → Prop} {Hd : Hidden σ₂} (hH : HiddenSim1 R H₁ Hd.rel)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂) {n k : Nat}
    (hs : HSteps (ReachK H₁ k) (WStepIn (ReachK H₁ k) h₁ M acts₁ view₁) s₁ lines s₁')
    {ends : List σ₂}
    (hver : hverdictKIn Hd n k h₂ M acts₂ view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' :=
  gverdict_accepts_in hh M ha hv (reachK_sim hH k) (Hd.closerK n k) hR hs hver

/-- **The driver's log is accepted** with enough fuel, for listed model handlers and actions and
a complete `Hidden`, with hidden steps between lines. -/
theorem hdriver_accepted {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {H₁ : σ₁ → σ₁ → Prop} {Hd : Hidden σ₂} (hH : HiddenSim R H₁ Hd.rel)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l)) (hc : Hd.Complete)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps (Reach H₁) (WStep h₁ M acts₁ view₁) s₁ lines s₁') :
    ∃ n k, ∃ s₂' ∈ hcheckLines Hd n k h₂ M acts₂ view₂ [s₂] lines, R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ := hsteps_sim hh M ha hv (reach_sim hH) hs s₂ hR
  obtain ⟨n, k, hn⟩ := hcheckLines_complete M hl hla hc hst
  exact ⟨n, k, s₂', hn [s₂] (List.mem_singleton_self _), hR'⟩

/-- **The driver's log is accepted with enough fuel, with hidden steps inside actions**: before
every operation, before each line's observation and between lines. The validator is
`hverdictIn`'s. -/
theorem hdriverIn_accepted {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {H₁ : σ₁ → σ₁ → Prop} {Hd : Hidden σ₂} (hH : HiddenSim R H₁ Hd.rel)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l)) (hc : Hd.Complete)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps (Reach H₁) (WStepIn (Reach H₁) h₁ M acts₁ view₁) s₁ lines s₁') :
    ∃ n k, ∃ s₂' ∈ gcheckLines (Hd.closer n k) n ((Hd.closer n k).handler h₂) M
      ((Hd.closer n k).acts acts₂) view₂ [s₂] lines, R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ := hstepsIn_sim hh M ha hv (reach_sim hH) hs s₂ hR
  obtain ⟨n, k, hn⟩ := hcheckLinesIn_complete M hl hla hc hst
  exact ⟨n, k, s₂', hn [s₂] (List.mem_singleton_self _), hR'⟩

/-- The same for at most `k` hidden steps of the driver per gap, each a batch of at most `m`
model steps: the bounded validator with bound `m * k` accepts with enough fuel. -/
theorem hdriverKIn_accepted {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {H₁ : σ₁ → σ₁ → Prop} {Hd : Hidden σ₂} {m : Nat} (hH : GapSim R H₁ (ReachK Hd.rel m))
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l)) (hc : Hd.Complete)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂) {k : Nat}
    (hs : HSteps (ReachK H₁ k) (WStepIn (ReachK H₁ k) h₁ M acts₁ view₁) s₁ lines s₁') :
    ∃ n, ∃ s₂' ∈ hcheckLinesKIn Hd n (m * k) h₂ M acts₂ view₂ [s₂] lines, R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ := hstepsIn_sim hh M ha hv (reachK_sim_mul hH k) hs s₂ hR
  obtain ⟨n, hn⟩ := hcheckLinesKIn_complete M hl hla hc hst
  exact ⟨n, s₂', hn [s₂] (List.mem_singleton_self _), hR'⟩

end Driver

end Prog

end Composed
