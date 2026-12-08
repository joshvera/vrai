import Composed.EffectReplay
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
  and the implementation runs between them. `Handler.hid G h` is `h` with a gap before every
  operation, so a logged run under it (`RunL`) has hidden steps between the operations of one
  line. The log of an implementation with hidden steps is
  `HSteps G (WStep (Handler.hid G h) M acts view)`: gaps before each operation and between lines.
* A `Hidden` packages a hidden relation with a fuelled successor function, a gave-up flag and a
  membership test on states (`Member`; decidable equality is one instance, and none is needed
  when hidden steps terminate). `Hidden.close` is a breadth-first closure that keeps each state
  once (`mem_close`); it is exact for `ReachK` when no search gave up (`closeK_exact`) and for
  `Reach` when it is also saturated (`close_exact`).
* A `Closer` is a gap with a closure the validator can run. `gverdict` closes the frontier
  before every line and after the last; with `Closer.handler` as the model's handler it also
  closes before every operation. It is sound (`gcheckLines_sound`) and exact when it answers
  (`gverdict_exact`, `gverdict_exact_in`). `hverdict` is the instance for `Reach`: it answers only
  when the hidden reach of every frontier is finite. `hverdictK` is the instance for `ReachK`:
  it answers whenever no search gave up, and is exact for at most `k` hidden steps per gap.
* `gverdict_accepts`, `gverdict_accepts_in`, **the driver theorem with hidden steps**: if the
  model's gap simulates the driver's (`GapSim`; from `HiddenSim` for `Reach`, from `HiddenSim1`
  for `ReachK`), a simulating driver's log is never rejected, with hidden steps between lines
  and inside actions. `hdriver_accepted`: between lines it is accepted with enough fuel.
* `hsteps_iff_frontier`: **the correspondence with Typed TLA's trace calculus**
  (`formal/TypedTLA/TypedTLA/Trace.lean`). For the labelled system `lineSystem` whose
  unlabelled steps are the hidden relation and whose labelled steps are the lines, a log with
  hidden steps is accepted exactly if Typed TLA's frontier is non-empty for the log's lines with
  some number of unlabelled observations before each and after the last.
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

/-! ## Gaps -/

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

theorem reach_sim {R : S₁ → S₂ → Prop} {H₁ : S₁ → S₁ → Prop} {H₂ : S₂ → S₂ → Prop}
    (hH : HiddenSim R H₁ H₂) : GapSim R (Reach H₁) (Reach H₂) := by
  intro s₁ s₁' s₂ hR h
  induction h generalizing s₂ with
  | refl s => exact ⟨s₂, Reach.refl _, hR⟩
  | step h _ ih =>
    obtain ⟨t₂, ht, hR'⟩ := hH _ _ _ hR h
    obtain ⟨s₂', hs, hR''⟩ := ih t₂ hR'
    exact ⟨s₂', ht.trans hs, hR''⟩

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
with hidden steps can end in are exactly the states of Typed TLA's frontier (`frontierFrom`,
its Theorem 5.1) for `lineSystem` over some padding of the log's lines with unlabelled
observations. -/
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

/-! ## Hidden steps inside an action -/

/-- A gap as a step of the step layer: it moves to any state the gap `G` allows. Where `ok s`
holds the states are `list s`, which the evaluator enumerates; elsewhere the step is a choice
over a predicate, on which the evaluator gives up. -/
def gapAct (G : σ → σ → Prop) (ok : σ → Bool) (list : σ → List σ) : Act σ ε Unit :=
  .step fun s =>
    if ok s then .list ((list s).map (Out.ok ())) else .pred fun o => ∃ s', o = .ok () s' ∧ G s s'

/-- The runs of `g` are the gap `G`. -/
def IsGap (g : Act σ ε Unit) (G : σ → σ → Prop) : Prop :=
  ∀ s o, g.Run s o ↔ ∃ s', o = .ok () s' ∧ G s s'

theorem isGap_gapAct {G : σ → σ → Prop} {ok : σ → Bool} {list : σ → List σ}
    (hs : ∀ s s', ok s = true → s' ∈ list s → G s s')
    (he : ∀ s s', ok s = true → G s s' → s' ∈ list s) : IsGap (ε := ε) (gapAct G ok list) G := by
  intro s o
  unfold gapAct
  rw [Act.run_step]
  by_cases hok : ok s = true
  · simp only [hok, ite_true, Dom.mem_list, List.mem_map]
    constructor
    · rintro ⟨s', hm, rfl⟩; exact ⟨s', rfl, hs s s' hok hm⟩
    · rintro ⟨s', rfl, hg⟩; exact ⟨s', he s s' hok hg, rfl⟩
  · simp only [hok, Bool.false_eq_true, ite_false, Dom.mem_pred]

/-- `h` with the step `g` before every operation. -/
def _root_.Composed.Handler.hidden (g : Act σ ε Unit) (h : Handler E σ ε) : Handler E σ ε :=
  fun β c => Act.bind g fun _ => h β c

theorem run_hidden {g : Act σ ε Unit} {G : σ → σ → Prop} (hg : IsGap g G) {h : Handler E σ ε}
    {β : Type} {c : E β} {s : σ} {o : Out σ ε β} :
    (Handler.hidden g h β c).Run s o ↔ ∃ t, G s t ∧ (h β c).Run t o := by
  unfold Handler.hidden
  rw [Act.run_bind]
  constructor
  · rintro (⟨u, t, hx, hf⟩ | ⟨e, t, hx, -⟩)
    · obtain ⟨t', he, hG⟩ := (hg _ _).1 hx
      cases he
      exact ⟨t, hG, hf⟩
    · obtain ⟨t', he, -⟩ := (hg _ _).1 hx
      cases he
  · rintro ⟨t, hG, hf⟩
    exact Or.inl ⟨(), t, (hg _ _).2 ⟨t, rfl, hG⟩, hf⟩

/-- **Hidden steps inside an action**: `h` with the gap `G` before every operation. A logged run
under it has hidden steps between the operations of one line. This is the meaning; a validator
runs `Closer.handler`, which has the same runs. -/
def _root_.Composed.Handler.hid (G : σ → σ → Prop) (h : Handler E σ ε) : Handler E σ ε :=
  Handler.hidden (gapAct G (fun _ => false) fun _ => []) h

theorem run_hid {G : σ → σ → Prop} {h : Handler E σ ε} {β : Type} {c : E β} {s : σ}
    {o : Out σ ε β} : (Handler.hid G h β c).Run s o ↔ ∃ t, G s t ∧ (h β c).Run t o :=
  run_hidden (isGap_gapAct (fun _ _ h => by cases h) (fun _ _ h => by cases h))

/-- With a reflexive gap, hidden steps inside an action lose no run. -/
theorem within_hid {G : σ → σ → Prop} (hG : ∀ s, G s s) (h : Handler E σ ε) :
    Within h (Handler.hid G h) :=
  fun _ _ s _ ho => run_hid.2 ⟨s, hG s, ho⟩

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

/-! ## Membership tests and the breadth-first closure -/

/-- A sound membership test on states: `test t l = true` only if `t` is in `l`. It need not be
complete; a test that misses a member costs a repeated state, or a closure that is not seen to
be saturated, never a wrong answer. -/
structure Member (σ : Type) where
  test : σ → List σ → Bool
  sound : ∀ {t : σ} {l : List σ}, test t l = true → t ∈ l

namespace Member

/-- Decidable equality. -/
def dec [DecidableEq σ] : Member σ := ⟨fun t l => decide (t ∈ l), fun h => of_decide_eq_true h⟩

/-- The test that finds nothing. It needs no equality on states; a closure is then seen to be
saturated only when the hidden steps terminate. -/
def never : Member σ := ⟨fun _ _ => false, fun h => Bool.noConfusion h⟩

/-- Equality through an injective key, for states without decidable equality (a function from
finitely many keys, compared at each key). -/
def ofKey {κ : Type} [DecidableEq κ] (key : σ → κ) (inj : ∀ s t, key s = key t → s = t) :
    Member σ :=
  ⟨fun t l => decide (key t ∈ l.map key), fun h => by
    obtain ⟨u, hu, he⟩ := List.mem_map.1 (of_decide_eq_true h)
    exact inj _ _ he ▸ hu⟩

/-- The members of `l` the test does not find in `seen`, each kept once. -/
def fresh (m : Member σ) (seen : List σ) : List σ → List σ
  | [] => []
  | t :: l => if m.test t (seen ++ m.fresh seen l) then m.fresh seen l else t :: m.fresh seen l

theorem fresh_sub (m : Member σ) (seen : List σ) :
    ∀ (l : List σ) {t : σ}, t ∈ m.fresh seen l → t ∈ l
  | [], _, h => h
  | u :: l, t, h => by
    simp only [fresh] at h
    split at h
    · exact List.mem_cons_of_mem _ (fresh_sub m seen l h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (fresh_sub m seen l h)

theorem mem_fresh (m : Member σ) (seen : List σ) :
    ∀ (l : List σ) {t : σ}, t ∈ l → t ∈ seen ∨ t ∈ m.fresh seen l
  | [], _, h => Or.inr h
  | u :: l, t, h => by
    simp only [fresh]
    rcases List.mem_cons.1 h with rfl | h
    · split
      · rename_i ht; exact List.mem_append.1 (m.sound ht)
      · exact Or.inr (List.mem_cons_self ..)
    · rcases mem_fresh m seen l h with h | h
      · exact Or.inl h
      · split
        · exact Or.inr h
        · exact Or.inr (List.mem_cons_of_mem _ h)

end Member

/-- Breadth-first search, `k` rounds: the states already expanded, and the frontier still to
expand. A round moves the frontier to the expanded states and takes as the new frontier the
successors the test does not find among them. -/
def bfs (m : Member σ) (next : σ → List σ) : Nat → List σ → List σ → List σ × List σ
  | 0, seen, front => (seen, front)
  | k + 1, seen, front =>
    bfs m next k (seen ++ front) (m.fresh (seen ++ front) (front.flatMap next))

section Bfs

variable (m : Member σ) (next : σ → List σ)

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

/-- Every successor of an expanded state is expanded or in the frontier. -/
def BInv (seen front : List σ) : Prop := ∀ s ∈ seen, ∀ t ∈ next s, t ∈ seen ++ front

theorem binv_step {seen front : List σ} (hi : BInv next seen front) :
    BInv next (seen ++ front) (m.fresh (seen ++ front) (front.flatMap next)) := by
  intro s hs t ht
  rcases List.mem_append.1 hs with hs | hs
  · exact List.mem_append_left _ (hi s hs t ht)
  · exact List.mem_append.2 (m.mem_fresh _ _ (List.mem_flatMap.2 ⟨s, hs, ht⟩))

theorem bfs_inv : ∀ (k : Nat) (seen front : List σ), BInv next seen front →
    BInv next (bfs m next k seen front).1 (bfs m next k seen front).2
  | 0, _, _, hi => hi
  | k + 1, _, _, hi => bfs_inv k _ _ (binv_step m next hi)

theorem bfs_complete : ∀ (k : Nat) (seen front : List σ), BInv next seen front →
    ∀ {u t : σ}, u ∈ seen ++ front → ReachK (fun s t => t ∈ next s) k u t →
      t ∈ (bfs m next k seen front).1 ++ (bfs m next k seen front).2
  | 0, _, _, _, _, _, hu, hr => by cases hr; exact hu
  | k + 1, seen, front, hi, u, t, hu, hr => by
    cases hr with
    | refl => exact bfs_sub m next (k + 1) seen front hu
    | step h₁ h₂ =>
      refine bfs_complete k _ _ (binv_step m next hi) ?_ h₂
      rcases List.mem_append.1 hu with hu | hu
      · exact List.mem_append_left _ (hi u hu _ h₁)
      · exact List.mem_append.2 (m.mem_fresh _ _ (List.mem_flatMap.2 ⟨u, hu, h₁⟩))

/-- The states within `k` steps of `next` from `front`, each kept once as far as the test
tells. -/
def closeB (k : Nat) (front : List σ) : List σ :=
  (bfs m next k [] (m.fresh [] front)).1 ++ (bfs m next k [] (m.fresh [] front)).2

/-- The states of the closure whose successors were not expanded. -/
def lastB (k : Nat) (front : List σ) : List σ := (bfs m next k [] (m.fresh [] front)).2

/-- **What the closure lists**: the states at most `k` steps from the frontier. -/
theorem mem_closeB {k : Nat} {front : List σ} {t : σ} :
    t ∈ closeB m next k front ↔ ∃ s ∈ front, ReachK (fun s t => t ∈ next s) k s t := by
  constructor
  · intro h
    rcases bfs_sound m next k _ _ h with h | ⟨s, hs, hr⟩
    · exact absurd h List.not_mem_nil
    · exact ⟨s, m.fresh_sub _ _ hs, hr⟩
  · rintro ⟨s, hs, hr⟩
    refine bfs_complete m next k [] _ (fun _ h => absurd h List.not_mem_nil) ?_ hr
    rcases m.mem_fresh [] _ hs with h | h
    · exact absurd h List.not_mem_nil
    · exact List.mem_append_right _ h

/-- If the successors of the unexpanded states are listed, so are those of every state. -/
theorem closeB_closed {k : Nat} {front : List σ}
    (hl : ∀ s ∈ lastB m next k front, ∀ t ∈ next s, t ∈ closeB m next k front) :
    ∀ s ∈ closeB m next k front, ∀ t ∈ next s, t ∈ closeB m next k front := by
  intro s hs t ht
  rcases List.mem_append.1 hs with hs | hs
  · exact bfs_inv m next k [] _ (fun _ h => absurd h List.not_mem_nil) s hs t ht
  · exact hl s hs t ht

end Bfs

/-! ## Hidden relations the validator can run -/

/-- A hidden relation the validator can run: a successor function with loop fuel, whether the
search for the successors of a state gave up, and a membership test on states. -/
structure Hidden (σ : Type) where
  /-- One hidden step. -/
  rel : σ → σ → Prop
  next : Nat → σ → List σ
  gave : Nat → σ → Bool
  mem : Member σ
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
  mem := Member.never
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
by `Act.eval`. A hidden action that fails after an operation is not modelled. -/
def Hidden.ofActs {HLab : Type} (mem : Member σ) (h : Handler E σ ε)
    (hacts : HLab → Prog E σ ε α) (labs : List HLab) : Hidden σ where
  rel s s' := ∃ l ∈ labs, (handle h (hacts l)).toTransition s s'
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
theorem hiddenSim1_ofActs {σ₁ σ₂ HLab : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂) {hacts₁ : HLab → Prog E σ₁ ε α}
    {hacts₂ : HLab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (hacts₁ l) (hacts₂ l))
    (m₁ : Member σ₁) (m₂ : Member σ₂) (labs : List HLab) :
    HiddenSim1 R (Hidden.ofActs m₁ h₁ hacts₁ labs).rel (Hidden.ofActs m₂ h₂ hacts₂ labs).rel := by
  rintro s₁ s₁' s₂ hR ⟨l, hl, a, ha₁⟩
  obtain ⟨tr, htr⟩ := (run_handle h₁ _ _ _).1 ha₁
  obtain ⟨o₂, ho₂, he, hR'⟩ := runL_sim hh htr trivial _ _ (ha l) hR
  cases o₂ with
  | err _ _ => cases he
  | ok a₂ t₂ => exact ⟨t₂, Or.inl ⟨l, hl, a₂, run_of_runL ho₂⟩, hR'⟩

theorem hiddenSim_ofActs {σ₁ σ₂ HLab : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂) {hacts₁ : HLab → Prog E σ₁ ε α}
    {hacts₂ : HLab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (hacts₁ l) (hacts₂ l))
    (m₁ : Member σ₁) (m₂ : Member σ₂) (labs : List HLab) :
    HiddenSim R (Hidden.ofActs m₁ h₁ hacts₁ labs).rel (Hidden.ofActs m₂ h₂ hacts₂ labs).rel :=
  (hiddenSim1_ofActs hh ha m₁ m₂ labs).sim

namespace Hidden

variable (Hd : Hidden σ)

/-- The frontier with the states at most `k` hidden steps away, each kept once as far as
`Hd.mem` tells. -/
def close (n k : Nat) (front : List σ) : List σ := closeB Hd.mem (Hd.next n) k front

variable {Hd}

theorem mem_close {n k : Nat} {front : List σ} {s' : σ} :
    s' ∈ Hd.close n k front ↔ ∃ s ∈ front, ReachK (fun s t => t ∈ Hd.next n s) k s s' :=
  mem_closeB _ _

/-- **The closure is sound**, and within its bound. -/
theorem close_soundK {n k : Nat} {front : List σ} {s' : σ} (hm : s' ∈ Hd.close n k front) :
    ∃ s ∈ front, ReachK Hd.rel k s s' :=
  let ⟨s, hs, hr⟩ := mem_close.1 hm
  ⟨s, hs, hr.mono (fun _ _ => Hd.sound) (Nat.le_refl k)⟩

theorem close_sound {n k : Nat} {front : List σ} {s' : σ} (hm : s' ∈ Hd.close n k front) :
    ∃ s ∈ front, Reach Hd.rel s s' :=
  let ⟨s, hs, hr⟩ := close_soundK hm
  ⟨s, hs, hr.reach⟩

theorem close_mono {n n' k k' : Nat} (hn : n ≤ n') (hk : k ≤ k') {front front' : List σ}
    (hf : ∀ s ∈ front, s ∈ front') {s' : σ} (hm : s' ∈ Hd.close n k front) :
    s' ∈ Hd.close n' k' front' := by
  obtain ⟨s, hs, hr⟩ := mem_close.1 hm
  exact mem_close.2 ⟨s, hf s hs, hr.mono (fun _ _ => Hd.mono hn) hk⟩

/-- With enough fuel the closure reaches every state hidden steps reach. -/
theorem close_complete (hc : Hd.Complete) {s s' : σ} (hr : Reach Hd.rel s s') :
    ∃ n k, ∀ front, s ∈ front → s' ∈ Hd.close n k front := by
  have : ∃ n k, ReachK (fun s t => t ∈ Hd.next n s) k s s' := by
    induction hr with
    | refl s => exact ⟨0, 0, .refl _ _⟩
    | step h _ ih =>
      obtain ⟨n₁, hn₁⟩ := hc _ _ h
      obtain ⟨n₂, k, ih⟩ := ih
      exact ⟨max n₁ n₂, k + 1, .step (Hd.mono (Nat.le_max_left ..) hn₁)
        (ih.mono (fun _ _ => Hd.mono (Nat.le_max_right ..)) (Nat.le_refl k))⟩
  obtain ⟨n, k, hr⟩ := this
  exact ⟨n, k, fun front hf => mem_close.2 ⟨s, hf, hr⟩⟩

variable (Hd)

/-- No search for the successors of a listed state gave up. -/
def sure (n k : Nat) (front : List σ) : Bool := (Hd.close n k front).all fun s => !Hd.gave n s

/-- The closure is saturated (every successor of a listed state is listed, as far as `Hd.mem`
tells) and no search for successors gave up. Otherwise more fuel may find more. For a hidden
relation with unbounded reach, no fuel saturates it. -/
def closed (n k : Nat) (front : List σ) : Bool :=
  Hd.sure n k front && (lastB Hd.mem (Hd.next n) k front).all fun s =>
    (Hd.next n s).all fun t => Hd.mem.test t (Hd.close n k front)

variable {Hd}

theorem gave_of_sure {n k : Nat} {front : List σ} (hs : Hd.sure n k front = true) {s : σ}
    (hm : s ∈ Hd.close n k front) : Hd.gave n s = false := by
  have := List.all_eq_true.1 hs s hm
  simpa using this

theorem reachK_next {n k : Nat} {s t : σ} (hr : ReachK Hd.rel k s t) :
    (∀ u, ReachK (fun s t => t ∈ Hd.next n s) k s u → Hd.gave n u = false) →
      ReachK (fun s t => t ∈ Hd.next n s) k s t := by
  induction hr with
  | refl k s => intro _; exact .refl _ _
  | step h₁ _ ih =>
    intro hg
    have h₁' := Hd.exact (hg _ (.refl _ _)) h₁
    exact .step h₁' (ih fun u hu => hg u (.step h₁' hu))

/-- **The closure is exact for at most `k` hidden steps** when no search gave up. -/
theorem closeK_exact {n k : Nat} {front : List σ} (hs : Hd.sure n k front = true) (s' : σ) :
    s' ∈ Hd.close n k front ↔ ∃ s ∈ front, ReachK Hd.rel k s s' := by
  refine ⟨close_soundK, ?_⟩
  rintro ⟨s, hf, hr⟩
  exact mem_close.2 ⟨s, hf, reachK_next hr fun u hu =>
    gave_of_sure hs (mem_close.2 ⟨s, hf, hu⟩)⟩

/-- **The closure is exact for any number of hidden steps** when it is closed. -/
theorem close_exact {n k : Nat} {front : List σ} (hc : Hd.closed n k front = true) (s' : σ) :
    s' ∈ Hd.close n k front ↔ ∃ s ∈ front, Reach Hd.rel s s' := by
  refine ⟨close_sound, ?_⟩
  rintro ⟨s, hs, hr⟩
  simp only [closed, Bool.and_eq_true, List.all_eq_true] at hc
  have hstep := closeB_closed Hd.mem (Hd.next n) (k := k) (front := front)
    fun u hu t ht => Hd.mem.sound (hc.2 u hu t ht)
  have hs' : s ∈ Hd.close n k front := mem_close.2 ⟨s, hs, .refl _ _⟩
  clear hs
  induction hr with
  | refl _ => exact hs'
  | step h _ ih => exact ih (hstep _ hs' _ (Hd.exact (gave_of_sure hc.1 hs') h))

/-- A closed closure is the bounded one: past saturation the bound does not matter. -/
theorem closed_sure {n k : Nat} {front : List σ} (hc : Hd.closed n k front = true) :
    Hd.sure n k front = true := by
  simp only [closed, Bool.and_eq_true] at hc
  exact hc.1

end Hidden

/-! ## Closers: gaps the validator can run -/

/-- A gap `G` with a closure the validator can run: `list front` holds states `G` reaches from
`front`, and all of them when `ok front`. -/
structure Closer (σ : Type) (G : σ → σ → Prop) where
  list : List σ → List σ
  ok : List σ → Bool
  sound : ∀ {front : List σ} {s' : σ}, s' ∈ list front → ∃ s ∈ front, G s s'
  exact : ∀ {front : List σ} {s s' : σ}, ok front = true → s ∈ front → G s s' → s' ∈ list front

/-- No gap: the validator of `EffectReplay.lean`. -/
def Closer.id : Closer σ Eq where
  list front := front
  ok _ := true
  sound h := ⟨_, h, rfl⟩
  exact _ hs he := he ▸ hs

/-- Any number of hidden steps. It answers only where the hidden reach is finite. -/
def Hidden.closer (Hd : Hidden σ) (n k : Nat) : Closer σ (Reach Hd.rel) where
  list := Hd.close n k
  ok := Hd.closed n k
  sound := Hidden.close_sound
  exact hc hs hr := (Hidden.close_exact hc _).2 ⟨_, hs, hr⟩

/-- At most `k` hidden steps. It answers whenever no search for successors gave up. -/
def Hidden.closerK (Hd : Hidden σ) (n k : Nat) : Closer σ (ReachK Hd.rel k) where
  list := Hd.close n k
  ok := Hd.sure n k
  sound := Hidden.close_soundK
  exact hc hs hr := (Hidden.closeK_exact hc _).2 ⟨_, hs, hr⟩

section Closer

variable {G : σ → σ → Prop} (C : Closer σ G)

/-- The gap as a step the evaluator can run: the closure of one state where it is exact. -/
def Closer.act : Act σ ε Unit := gapAct G (fun s => C.ok [s]) fun s => C.list [s]

theorem Closer.isGap : IsGap (ε := ε) C.act G :=
  isGap_gapAct
    (fun _ _ _ hm => by
      obtain ⟨t, ht, hg⟩ := C.sound hm
      rw [List.mem_singleton] at ht
      exact ht ▸ hg)
    (fun _ _ hok hg => C.exact hok (List.mem_singleton_self _) hg)

/-- The model's handler with the closure before every operation: `Handler.hid G h`, in a form
the evaluator can run. -/
def Closer.handler (h : Handler E σ ε) : Handler E σ ε := Handler.hidden C.act h

theorem Closer.run_handler {h : Handler E σ ε} {β : Type} {c : E β} {s : σ} {o : Out σ ε β} :
    (C.handler h β c).Run s o ↔ (Handler.hid G h β c).Run s o :=
  (run_hidden C.isGap).trans run_hid.symm

end Closer

/-! ## Checking a log with hidden steps -/

section Log

variable {G : σ → σ → Prop} {C : Closer σ G} {n : Nat} {h : Handler E σ ε} {M : Matcher E W}
  {acts : Lab → Prog E σ ε α} {view : σ → Ob}

theorem steps_single.{u, v} {S : Type u} {L : Type v} {r : S → L → S → Prop} {s s' : S} {l : L} :
    Steps r s [l] s' ↔ r s l s' := by
  constructor
  · intro hs
    cases hs with
    | step h₁ h₂ => cases h₂; exact h₁
  · intro hr
    exact Steps.step hr (Steps.refl _)

/-- The states a wire log can end in from `front`, with the frontier closed under the gap
before every line and after the last. Each line is checked by `checkLines`. -/
def gcheckLines (C : Closer σ G) (n : Nat) (h : Handler E σ ε) (M : Matcher E W)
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
def gexhaustive (C : Closer σ G) (n : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) : List σ → List (Line Lab W Ob) → Bool
  | front, [] => C.ok front
  | front, ln :: lines =>
    C.ok front && exhaustive n h M acts view (C.list front) [ln] &&
      gexhaustive C n h M acts view (checkLines n h M acts view (C.list front) [ln]) lines

/-- Exact, when every closure is exact and no search gave up. -/
theorem gcheckLines_exact :
    ∀ (lines : List (Line Lab W Ob)) (front : List σ),
      gexhaustive C n h M acts view front lines = true → ∀ s',
        s' ∈ gcheckLines C n h M acts view front lines ↔
          ∃ s ∈ front, HSteps G (WStep h M acts view) s lines s'
  | [], front, hx, s' => by
    refine ⟨gcheckLines_sound [] front s', ?_⟩
    rintro ⟨s, hs, hst⟩
    cases hst with
    | done hr => exact C.exact hx hs hr
  | ln :: lines, front, hx, s' => by
    simp only [gexhaustive, Bool.and_eq_true] at hx
    refine ⟨gcheckLines_sound _ front s', ?_⟩
    rintro ⟨s, hs, hst⟩
    cases hst with
    | step h₀ h₁ h₂ =>
      refine (gcheckLines_exact lines _ hx.2 s').2 ⟨_, ?_, h₂⟩
      exact (checkLines_exact [ln] _ hx.1.2 _).2
        ⟨_, C.exact hx.1.1 hs h₀, steps_single.2 h₁⟩

/-- The validator's answer with hidden steps: `none` if a closure is not exact or a search gave
up, else the end states, exactly (`gverdict_exact`). -/
def gverdict (C : Closer σ G) (n : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : Option (List σ) :=
  if gexhaustive C n h M acts view front lines then
    some (gcheckLines C n h M acts view front lines)
  else Option.none

/-- **The verdict with hidden steps is exact**: an empty answer is a rejection. -/
theorem gverdict_exact {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : gverdict C n h M acts view front lines = some ends) (s' : σ) :
    s' ∈ ends ↔ ∃ s ∈ front, HSteps G (WStep h M acts view) s lines s' := by
  unfold gverdict at hv
  split at hv
  · cases hv
    exact gcheckLines_exact lines front (by assumption) s'
  · cases hv

/-- **The verdict with hidden steps inside actions is exact.** With `C.handler h` as the model's
handler the frontier is also closed before every operation, and the answer is exact for
behaviours with a gap before each operation, before each line and after the last. -/
theorem gverdict_exact_in {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : gverdict C n (C.handler h) M acts view front lines = some ends) (s' : σ) :
    s' ∈ ends ↔ ∃ s ∈ front, HSteps G (WStep (Handler.hid G h) M acts view) s lines s' := by
  rw [gverdict_exact hv]
  constructor
  · rintro ⟨s, hs, hst⟩
    exact ⟨s, hs, hst.mono (fun _ _ h => h) fun _ _ _ =>
      wStep_within fun _ _ _ _ => C.run_handler.1⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨s, hs, hst.mono (fun _ _ h => h) fun _ _ _ =>
      wStep_within fun _ _ _ _ => C.run_handler.2⟩

end Log

/-! ## The two gaps: any number of hidden steps, and at most `k` -/

section Verdicts

variable {n k : Nat} {h : Handler E σ ε} {M : Matcher E W} {acts : Lab → Prog E σ ε α}
  {view : σ → Ob} {Hd : Hidden σ}

/-- The end states of a log with any number of hidden steps between lines, found with loop fuel
`n` and closure bound `k`. -/
abbrev hcheckLines (Hd : Hidden σ) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : List σ :=
  gcheckLines (Hd.closer n k) n h M acts view front lines

/-- The verdict for any number of hidden steps between lines. It is `none` unless every closure
saturates within `k`, so it answers only where the hidden reach is finite: for a hidden clock,
counter or retransmission it never answers, and `hverdictK` is the verdict to use. -/
abbrev hverdict (Hd : Hidden σ) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : Option (List σ) :=
  gverdict (Hd.closer n k) n h M acts view front lines

/-- The verdict for at most `k` hidden steps per gap. It answers whenever no search gave up, and
an empty answer rejects every behaviour with at most `k` hidden steps per gap. -/
abbrev hverdictK (Hd : Hidden σ) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : Option (List σ) :=
  gverdict (Hd.closerK n k) n h M acts view front lines

/-- `hverdict` with hidden steps inside actions as well. -/
abbrev hverdictIn (Hd : Hidden σ) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : Option (List σ) :=
  gverdict (Hd.closer n k) n ((Hd.closer n k).handler h) M acts view front lines

/-- `hverdictK` with hidden steps inside actions as well. -/
abbrev hverdictKIn (Hd : Hidden σ) (n k : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ)
    (lines : List (Line Lab W Ob)) : Option (List σ) :=
  gverdict (Hd.closerK n k) n ((Hd.closerK n k).handler h) M acts view front lines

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
      HSteps (Reach Hd.rel) (WStep (Handler.hid (Reach Hd.rel) h) M acts view) s lines s' :=
  gverdict_exact_in hv s'

theorem hverdictKIn_exact {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : hverdictKIn Hd n k h M acts view front lines = some ends) (s' : σ) :
    s' ∈ ends ↔ ∃ s ∈ front,
      HSteps (ReachK Hd.rel k) (WStep (Handler.hid (ReachK Hd.rel k) h) M acts view) s lines
        s' :=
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

end Verdicts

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
  obtain ⟨t₂', hst, hR'⟩ := steps_sim hh M ha hv (steps_single.2 hw) t₂ hR
  exact ⟨t₂', steps_single.1 hst, hR'⟩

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
each operation, before each line and after the last. The obligations are those of the theorem
between lines: `HSim` for the handlers and `GapSim` for the gaps. -/
theorem gverdict_accepts_in {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂) (C : Closer σ₂ G₂)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStep (Handler.hid G₁ h₁) M acts₁ view₁) s₁ lines s₁') {n : Nat}
    {ends : List σ₂}
    (hver : gverdict C n (C.handler h₂) M acts₂ view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ := hsteps_sim (hsim_hid hh hG) M ha hv hG hs s₂ hR
  exact ⟨s₂', (gverdict_exact_in hver s₂').2 ⟨s₂, List.mem_singleton_self _, hst⟩, hR'⟩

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
    (hs : HSteps (Reach H₁) (WStep (Handler.hid (Reach H₁) h₁) M acts₁ view₁) s₁ lines s₁')
    {n k : Nat} {ends : List σ₂}
    (hver : hverdictIn Hd n k h₂ M acts₂ view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' :=
  gverdict_accepts_in hh M ha hv (reach_sim hH) (Hd.closer n k) hR hs hver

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
    (hs : HSteps (ReachK H₁ k) (WStep (Handler.hid (ReachK H₁ k) h₁) M acts₁ view₁) s₁ lines
      s₁') {ends : List σ₂}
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

end Driver

end Prog

end Composed
