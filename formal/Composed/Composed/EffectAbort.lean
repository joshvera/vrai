import Composed.EffectReplay

/-!
# Abort lines

A `Line` is an action that ran to a good end. An action that performed an operation and then
did not complete (a later operation failed in the harness, or was not enabled, or the action
itself failed) fits no line, and before this file the log simply stopped there. An **abort
line** records it: the action, and the operations it performed before it failed.

* `Handler.orFail e₀ h` is `h` whose every operation may also fail with `e₀` before doing
  anything: the model's handler with harness failures allowed.
* `Aborts`: what an abort line means. Some run of the action under `orFail e₀ h`, performing
  exactly the logged operations, ends in a failure. The failure is the model's own (a step-layer
  failure, a failure of the model's handler) or a harness failure at the next operation. Nothing
  is claimed about the state after: a failed operation may have changed the implementation.
* `AStep` reads a log of lines and abort lines over `Option σ`, where `none` is "state unknown".
  `abort_ends`: **the log ends at an abort line**: no line or abort line is accepted after one.
  `asteps_iff`: a log that ends in an abort line is its lines, then the abort.
* `abortFound` checks an abort line with the replay evaluator; `averdict` checks a log that ends
  in one, and is exact when it answers (`averdict_exact`).
* `runL_err_sim`, `aborts_sim`, `averdict_accepts`, `adriver_accepted`, **the driver theorem for
  aborted logs**: if the driver's handler simulates the model's on good outcomes (`HSim`, as
  before; the driver's failures need no counterpart), a log of the driver's lines followed by an
  abort line for a failed run of the driver is never rejected, and is accepted with enough fuel.
* `abort_related`: when a failed operation of the driver leaves its state related to the model's
  state before the operation, the two failure states are related. Resuming the log from there
  would keep the driver theorem, but the model's state is then one in the middle of an action,
  which the model checker does not explore (`steps_reach` fails), so the log format does not
  resume.
-/

set_option linter.unusedSectionVars false

namespace Composed

variable {E : Type → Type} {σ ε α : Type}

/-- `h`, whose every operation may also fail with `e₀` before it does anything: a harness
failure. -/
def Handler.orFail (e₀ : ε) (h : Handler E σ ε) : Handler E σ ε :=
  fun β c => Act.bind (Act.pick (.list [true, false])) fun ok =>
    if ok then h β c else Act.fail e₀

namespace Handler

theorem run_orFail {e₀ : ε} {h : Handler E σ ε} {β : Type} {c : E β} {s : σ} {o : Out σ ε β} :
    (orFail e₀ h β c).Run s o ↔ (h β c).Run s o ∨ o = .err e₀ s := by
  unfold orFail
  rw [Act.run_pick_bind]
  constructor
  · rintro ⟨ok, -, ho⟩
    cases ok
    · exact Or.inr (Act.run_fail.1 ho)
    · exact Or.inl ho
  · rintro (ho | rfl)
    · exact ⟨true, by simp [Dom.Mem], ho⟩
    · exact ⟨false, by simp [Dom.Mem], Act.run_fail.2 rfl⟩

/-- Allowing harness failures loses no outcome. -/
theorem within_orFail (e₀ : ε) (h : Handler E σ ε) : Prog.Within h (orFail e₀ h) :=
  fun _ _ _ _ ho => run_orFail.2 (Or.inl ho)

theorem listed_orFail {e₀ : ε} {h : Handler E σ ε} (hl : ∀ β (c : E β), (h β c).Listed) :
    ∀ β (c : E β), (orFail e₀ h β c).Listed := by
  intro β c
  refine ⟨Act.listed_pick, fun ok => ?_⟩
  cases ok
  · exact Act.listed_det
  · exact hl β c

end Handler

namespace Prog

/-! ## Simulation of failed runs -/

section Sim

variable {σ₁ σ₂ : Type}

/-- Harness failures are not good outcomes, so they change no simulation, on either side. -/
theorem hsim_orFail {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (e₀ : ε) (hh : HSim R h₁ h₂) : HSim R h₁ (Handler.orFail e₀ h₂) := by
  intro β c s₁ s₂ b s₁' hR ho
  obtain ⟨s₂', ho₂, hR'⟩ := hh β c _ _ _ _ hR ho
  exact ⟨s₂', Handler.run_orFail.2 (Or.inl ho₂), hR'⟩

theorem hsim_orFail_left {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (e₀ : ε) (hh : HSim R h₁ h₂) : HSim R (Handler.orFail e₀ h₁) h₂ := by
  intro β c s₁ s₂ b s₁' hR ho
  rcases Handler.run_orFail.1 ho with ho | he
  · exact hh β c _ _ _ _ hR ho
  · cases he

theorem psim_again {R : σ₁ → σ₂ → Prop} {β : Type} {k₁ : α → Prog E σ₁ ε (α ⊕ β)}
    {k₂ : α → Prog E σ₂ ε (α ⊕ β)} (hk : ∀ a, PSim R (k₁ a) (k₂ a)) (r : α ⊕ β) :
    PSim R (again k₁ r) (again k₂ r) := by
  cases r with
  | inl a => exact PSim.loop hk a
  | inr b =>
    refine PSim.act fun s₁ s₂ o₁ hR ho => ?_
    rw [Act.run_pure] at ho; subst ho
    exact ⟨.ok b s₂, Act.run_pure.2 rfl, rfl, hR⟩

/-- **Simulation carries failed runs to runs that fail, with the same log**, when the model's
handler may fail in the harness. The driver's failed operation needs no counterpart in the
model: the model's run is cut at that operation. `R'` says what is known of the two failure
states: `R` after a step-layer failure, and whatever a failed operation of the driver keeps
(`hf`; nothing, in general). -/
theorem runL_err_sim {R R' : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (e₀ : ε) (hh : HSim R h₁ h₂) (hRR' : ∀ s₁ s₂, R s₁ s₂ → R' s₁ s₂)
    (hf : ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.err e s₁') → R' s₁' s₂)
    {α : Type} {x₁ : Prog E σ₁ ε α} {s₁ : σ₁} {tr : List (Event E)} {o₁ : Out σ₁ ε α}
    (hr : RunL h₁ x₁ s₁ tr o₁) :
    ¬ o₁.IsOk → ∀ (x₂ : Prog E σ₂ ε α) (s₂ : σ₂), PSim R x₁ x₂ → R s₁ s₂ →
      ∃ e' s₂', RunL (Handler.orFail e₀ h₂) x₂ s₂ tr (.err e' s₂') ∧ R' o₁.state s₂' := by
  induction hr with
  | @act _ _ _ o hx =>
    intro hno x₂ s₂ hs hR
    cases hs with
    | act h =>
      obtain ⟨o₂, ho₂, he, hR'⟩ := h _ _ _ hR hx
      cases o with
      | ok _ _ => exact (hno trivial).elim
      | err e s' =>
        cases o₂ with
        | ok _ _ => cases he
        | err e₂ t₂ => exact ⟨e₂, t₂, .act ho₂, hRR' _ _ hR'⟩
  | @op _ c s o hc =>
    intro hno x₂ s₂ hs hR
    cases hs
    cases o with
    | ok _ _ => exact (hno trivial).elim
    | err e s' =>
      exact ⟨e₀, s₂, RunL.op (o := .err e₀ s₂) (Handler.run_orFail.2 (Or.inr rfl)),
        hf _ c _ _ _ _ hR hc⟩
  | bindOk hx _ _ ih₂ =>
    intro hno x₂ s₂ hs hR
    cases hs with
    | bind hx' hf' =>
      obtain ⟨o₂, ho₂, he, hR'⟩ := runL_sim (hsim_orFail e₀ hh) hx trivial _ _ hx' hR
      cases o₂ with
      | err _ _ => cases he
      | ok a₂ t₂ =>
        cases he
        obtain ⟨e', s₂', ho₃, hR''⟩ := ih₂ hno _ _ (hf' _) hR'
        exact ⟨e', s₂', .bindOk ho₂ ho₃, hR''⟩
  | bindErr _ ih =>
    intro hno x₂ s₂ hs hR
    cases hs with
    | bind hx' hf' =>
      obtain ⟨e', s₂', ho₂, hR'⟩ := ih (fun h => h) _ _ hx' hR
      exact ⟨e', s₂', .bindErr ho₂, hR'⟩
  | loop _ ih =>
    intro hno x₂ s₂ hs hR
    cases hs with
    | loop hk =>
      obtain ⟨e', s₂', ho₂, hR'⟩ := ih hno _ _ (PSim.bind (hk _) (psim_again hk)) hR
      exact ⟨e', s₂', .loop ho₂, hR'⟩

/-- **Resumption, and its condition.** If a failed operation of the driver leaves its state
related to the model's state before the operation (the failure is atomic up to `R`), the
driver's and the model's failure states are related. -/
theorem abort_related {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (e₀ : ε) (hh : HSim R h₁ h₂)
    (hf : ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.err e s₁') → R s₁' s₂)
    {x₁ : Prog E σ₁ ε α} {x₂ : Prog E σ₂ ε α} (hx : PSim R x₁ x₂) {s₁ s₁' : σ₁} {s₂ : σ₂}
    (hR : R s₁ s₂) {tr : List (Event E)} {e : ε} (hr : RunL h₁ x₁ s₁ tr (.err e s₁')) :
    ∃ e' s₂', RunL (Handler.orFail e₀ h₂) x₂ s₂ tr (.err e' s₂') ∧ R s₁' s₂' :=
  runL_err_sim e₀ hh (fun _ _ h => h) hf hr (fun h => h) x₂ s₂ hx hR

end Sim

/-! ## What an abort line means -/

variable {W : Type} [DecidableEq W] {Lab Ob : Type} [DecidableEq Ob]

/-- **The meaning of an abort line**: action `lab` ran from `s`, performed operations whose
encoding is `ops`, and then failed, in the model or in the harness. -/
def Aborts (e₀ : ε) (h : Handler E σ ε) (M : Matcher E W) (acts : Lab → Prog E σ ε α) (s : σ)
    (lab : Lab) (ops : List W) : Prop :=
  ∃ tr e s', ops = tr.map M.enc ∧ RunL (Handler.orFail e₀ h) (acts lab) s tr (.err e s')

/-- A log entry: a line, or an abort line (the action and the operations it performed before it
failed; no observation, since the state after is not known). -/
inductive ALine (Lab W Ob : Type) where
  | line (ln : Line Lab W Ob)
  | abort (lab : Lab) (ops : List W)

/-- One log entry, over a state that is known (`some`) or not (`none`). A line steps between
known states; an abort line leaves the state unknown; nothing steps from an unknown state. -/
def AStep (e₀ : ε) (h : Handler E σ ε) (M : Matcher E W) (acts : Lab → Prog E σ ε α)
    (view : σ → Ob) : Option σ → ALine Lab W Ob → Option σ → Prop
  | some s, .line ln, some s' => WStep h M acts view s ln s'
  | some s, .abort lab ops, none => Aborts e₀ h M acts s lab ops
  | _, _, _ => False

section Ends

variable {e₀ : ε} {h : Handler E σ ε} {M : Matcher E W} {acts : Lab → Prog E σ ε α}
  {view : σ → Ob}

theorem not_astep_none {ln : ALine Lab W Ob} {o : Option σ} :
    ¬ AStep e₀ h M acts view none ln o := by
  intro hs
  cases ln <;> cases o <;> exact hs

theorem astep_abort {o o' : Option σ} {lab : Lab} {ops : List W}
    (hs : AStep e₀ h M acts view o (.abort lab ops) o') :
    o' = none ∧ ∃ s, o = some s ∧ Aborts e₀ h M acts s lab ops := by
  cases o with
  | none => exact (not_astep_none hs).elim
  | some s =>
    cases o' with
    | none => exact ⟨rfl, s, rfl, hs⟩
    | some _ => exact hs.elim

/-- **The log ends at an abort line**: whatever comes before it, nothing is accepted after
it. -/
theorem abort_ends {o o' : Option σ} {pre rest : List (ALine Lab W Ob)} {lab : Lab}
    {ops : List W}
    (hs : Steps (AStep e₀ h M acts view) o (pre ++ .abort lab ops :: rest) o') :
    rest = [] ∧ o' = none := by
  induction pre generalizing o with
  | cons ln pre ih =>
    cases hs with
    | step _ h₂ => exact ih h₂
  | nil =>
    cases hs with
    | step h₁ h₂ =>
      obtain ⟨rfl, -⟩ := astep_abort h₁
      cases h₂ with
      | refl => exact ⟨rfl, rfl⟩
      | step h₃ _ => exact (not_astep_none h₃).elim

/-- A log of lines only is a logged behaviour, as before. -/
theorem asteps_lines {s : σ} {lines : List (Line Lab W Ob)} {o' : Option σ} :
    Steps (AStep e₀ h M acts view) (some s) (lines.map .line) o' ↔
      ∃ s', o' = some s' ∧ Steps (WStep h M acts view) s lines s' := by
  induction lines generalizing s with
  | nil =>
    constructor
    · intro hs; cases hs; exact ⟨s, rfl, Steps.refl _⟩
    · rintro ⟨s', rfl, hs⟩; cases hs; exact Steps.refl _
  | cons ln lines ih =>
    constructor
    · intro hs
      cases hs with
      | @step _ o₁ _ _ _ h₁ h₂ =>
        cases o₁ with
        | none => exact h₁.elim
        | some s₁ =>
          obtain ⟨s', rfl, hst⟩ := ih.1 h₂
          exact ⟨s', rfl, Steps.step h₁ hst⟩
    · rintro ⟨s', rfl, hs⟩
      cases hs with
      | step h₁ h₂ => exact Steps.step (s₁ := some _) h₁ (ih.2 ⟨s', rfl, h₂⟩)

/-- **A log that ends in an abort line** is its lines, then a failed run of the last action. -/
theorem asteps_iff {s : σ} {lines : List (Line Lab W Ob)} {lab : Lab} {ops : List W}
    {o' : Option σ} :
    Steps (AStep e₀ h M acts view) (some s) (lines.map .line ++ [.abort lab ops]) o' ↔
      o' = none ∧ ∃ t, Steps (WStep h M acts view) s lines t ∧ Aborts e₀ h M acts t lab ops := by
  induction lines generalizing s with
  | nil =>
    constructor
    · intro hs
      cases hs with
      | step h₁ h₂ =>
        obtain ⟨rfl, t, ht, ha⟩ := astep_abort h₁
        cases ht
        cases h₂
        exact ⟨rfl, s, Steps.refl _, ha⟩
    · rintro ⟨rfl, t, hs, ha⟩
      cases hs
      exact Steps.step (s₁ := none) ha (Steps.refl _)
  | cons ln lines ih =>
    constructor
    · intro hs
      cases hs with
      | @step _ o₁ _ _ _ h₁ h₂ =>
        cases o₁ with
        | none => exact h₁.elim
        | some s₁ =>
          obtain ⟨rfl, t, hst, ha⟩ := ih.1 h₂
          exact ⟨rfl, t, Steps.step h₁ hst, ha⟩
    · rintro ⟨rfl, t, hs, ha⟩
      cases hs with
      | step h₁ h₂ => exact Steps.step (s₁ := some _) h₁ (ih.2 ⟨rfl, t, h₂, ha⟩)

end Ends

/-! ## Checking an abort line -/

/-- A found outcome that failed after consuming the whole wire log. -/
def errEnd : Option (Out (σ × List W) ε α) → Bool
  | some (.err _ (_, [])) => true
  | _ => false

theorem errEnd_eq {r : Option (Out (σ × List W) ε α)} :
    errEnd r = true ↔ ∃ e s', r = some (.err e (s', [])) := by
  match r with
  | none => simp [errEnd]
  | some (.ok _ _) => simp [errEnd]
  | some (.err e (s', _ :: _)) => simp [errEnd]
  | some (.err e (s', [])) => simp [errEnd]

/-- Some run of `x` from `s` under `h` with harness failures performs exactly `w` and fails,
found by `Act.eval` with loop fuel `n`. -/
def abortFound (n : Nat) (e₀ : ε) (h : Handler E σ ε) (M : Matcher E W) (x : Prog E σ ε α)
    (s : σ) (w : List W) : Bool :=
  (Act.eval n (replay (Handler.orFail e₀ h) M x) (s, w)).any errEnd

section OneLine

variable {n : Nat} {e₀ : ε} {h : Handler E σ ε} {M : Matcher E W} {x : Prog E σ ε α} {s : σ}
  {w : List W}

theorem replay_err {e : ε} {s' : σ} : (replay h M x).Run (s, w) (.err e (s', [])) ↔
    ∃ tr, w = tr.map M.enc ∧ RunL h x s tr (.err e s') := by
  rw [replay_end h M x s w _ rfl]
  constructor
  · rintro ⟨tr, o, hw, hr, he⟩
    cases o with
    | ok _ _ => cases he
    | err e' s₁ => cases he; exact ⟨tr, hw, hr⟩
  · rintro ⟨tr, hw, hr⟩
    exact ⟨tr, _, hw, hr, rfl⟩

theorem abortFound_iff : abortFound n e₀ h M x s w = true ↔
    ∃ e s', some (Out.err e (s', [])) ∈ Act.eval n (replay (Handler.orFail e₀ h) M x) (s, w) := by
  simp only [abortFound, List.any_eq_true, errEnd_eq]
  constructor
  · rintro ⟨r, hr, e, s', rfl⟩; exact ⟨e, s', hr⟩
  · rintro ⟨e, s', hr⟩; exact ⟨_, hr, e, s', rfl⟩

/-- **The abort check is sound.** -/
theorem abortFound_sound (hm : abortFound n e₀ h M x s w = true) :
    ∃ tr e s', w = tr.map M.enc ∧ RunL (Handler.orFail e₀ h) x s tr (.err e s') := by
  obtain ⟨e, s', ho⟩ := abortFound_iff.1 hm
  obtain ⟨tr, hw, hr⟩ := replay_err.1 (Act.eval_sound ho)
  exact ⟨tr, e, s', hw, hr⟩

/-- **The abort check is exact** when the search did not give up. -/
theorem abortFound_exact (hg : gaveUp n (Handler.orFail e₀ h) M x s w = false) :
    abortFound n e₀ h M x s w = true ↔
      ∃ tr e s', w = tr.map M.enc ∧ RunL (Handler.orFail e₀ h) x s tr (.err e s') := by
  refine ⟨abortFound_sound, ?_⟩
  rintro ⟨tr, e, s', rfl, hr⟩
  have hn : none ∉ Act.eval n (replay (Handler.orFail e₀ h) M x) (s, tr.map M.enc) := by
    intro hn
    have := List.any_eq_false.1 hg none hn
    simp at this
  exact abortFound_iff.2 ⟨e, s', (Act.eval_exact hn _).2 (replay_err.2 ⟨tr, rfl, hr⟩)⟩

theorem abortFound_mono {m : Nat} (hnm : n ≤ m) (hm : abortFound n e₀ h M x s w = true) :
    abortFound m e₀ h M x s w = true := by
  obtain ⟨e, s', ho⟩ := abortFound_iff.1 hm
  exact abortFound_iff.2 ⟨e, s', Act.eval_mono hnm _ _ _ ho⟩

end OneLine

/-- **The abort check is complete** for listed handlers and programs. -/
theorem abortFound_complete {e₀ : ε} {h : Handler E σ ε} (M : Matcher E W)
    (hh : ∀ β (c : E β), (h β c).Listed) {x : Prog E σ ε α} (hx : Listed x) {s s' : σ}
    {tr : List (Event E)} {e : ε} (hr : RunL (Handler.orFail e₀ h) x s tr (.err e s')) :
    ∃ n, abortFound n e₀ h M x s (tr.map M.enc) = true := by
  obtain ⟨n, hn⟩ := Act.eval_complete (replay_err.2 ⟨tr, rfl, hr⟩)
    (listed_replay M (Handler.listed_orFail hh) hx)
  exact ⟨n, abortFound_iff.2 ⟨e, s', hn⟩⟩

/-! ## Checking a log that ends in an abort line -/

section Log

variable {n : Nat} {e₀ : ε} {h : Handler E σ ε} {M : Matcher E W} {acts : Lab → Prog E σ ε α}
  {view : σ → Ob}

/-- The validator's answer for the lines `lines` followed by the abort line `lab`, `ops`: `none`
if a search gave up, else whether the log is accepted, exactly (`averdict_exact`). -/
def averdict (n : Nat) (e₀ : ε) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (front : List σ) (lines : List (Line Lab W Ob))
    (lab : Lab) (ops : List W) : Option Bool :=
  match verdict n h M acts view front lines with
  | none => none
  | some ends =>
    if ends.all fun s => !gaveUp n (Handler.orFail e₀ h) M (acts lab) s ops then
      some (ends.any fun s => abortFound n e₀ h M (acts lab) s ops)
    else none

/-- **The verdict on an aborted log is exact**: `some false` is a rejection. -/
theorem averdict_exact {front : List σ} {lines : List (Line Lab W Ob)} {lab : Lab}
    {ops : List W} {b : Bool}
    (hv : averdict n e₀ h M acts view front lines lab ops = some b) :
    b = true ↔ ∃ s ∈ front, ∃ t, Steps (WStep h M acts view) s lines t ∧
      Aborts e₀ h M acts t lab ops := by
  unfold averdict at hv
  split at hv
  · cases hv
  · rename_i ends hver
    split at hv
    · rename_i hg
      cases hv
      simp only [List.all_eq_true, Bool.not_eq_true'] at hg
      rw [List.any_eq_true]
      constructor
      · rintro ⟨t, ht, hf⟩
        obtain ⟨s, hs, hst⟩ := (verdict_exact hver t).1 ht
        exact ⟨s, hs, t, hst, abortFound_sound hf⟩
      · rintro ⟨s, hs, t, hst, ha⟩
        have ht := (verdict_exact hver t).2 ⟨s, hs, hst⟩
        exact ⟨t, ht, (abortFound_exact (hg t ht)).2 ha⟩
    · cases hv

end Log

/-! ## The driver theorem for aborted logs -/

section Driver

variable {σ₁ σ₂ : Type}

/-- A failed run of a simulating driver is an abort line the model accepts. -/
theorem aborts_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε} (e₀ : ε)
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) {s₁ s₁' : σ₁}
    {s₂ : σ₂} (hR : R s₁ s₂) {lab : Lab} {tr : List (Event E)} {e : ε}
    (hr : RunL h₁ (acts₁ lab) s₁ tr (.err e s₁')) :
    Aborts e₀ h₂ M acts₂ s₂ lab (tr.map M.enc) := by
  obtain ⟨e', s₂', ho, -⟩ := runL_err_sim (R' := fun _ _ => True) e₀ hh (fun _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) hr (fun h => h) _ s₂ (ha lab) hR
  exact ⟨tr, e', s₂', rfl, ho⟩

/-- **The driver theorem for aborted logs.** The driver wrote `lines`, then action `lab`
performed `tr` and failed, in the driver's harness or in the workload. When the validator
answers, it accepts the log. The obligation is `HSim`, on good outcomes, as for logs that do not
abort. -/
theorem averdict_accepts {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (e₀ : ε) (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {s₁ t₁ t₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : Steps (WStep h₁ M acts₁ view₁) s₁ lines t₁) {lab : Lab} {tr : List (Event E)} {e : ε}
    (hr : RunL h₁ (acts₁ lab) t₁ tr (.err e t₁')) {n : Nat} {b : Bool}
    (hver : averdict n e₀ h₂ M acts₂ view₂ [s₂] lines lab (tr.map M.enc) = some b) :
    b = true := by
  obtain ⟨t₂, hst, hR'⟩ := steps_sim hh M ha hv hs s₂ hR
  exact (averdict_exact hver).2
    ⟨s₂, List.mem_singleton_self _, t₂, hst, aborts_sim e₀ hh M ha hR' hr⟩

/-- **The aborted log is accepted** with enough fuel, for listed model handlers and actions:
the validator lists an end state of the lines from which it finds the abort. -/
theorem adriver_accepted {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (e₀ : ε) (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l))
    {s₁ t₁ t₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : Steps (WStep h₁ M acts₁ view₁) s₁ lines t₁) {lab : Lab} {tr : List (Event E)} {e : ε}
    (hr : RunL h₁ (acts₁ lab) t₁ tr (.err e t₁')) :
    ∃ n, ∃ t₂ ∈ checkLines n h₂ M acts₂ view₂ [s₂] lines,
      R t₁ t₂ ∧ abortFound n e₀ h₂ M (acts₂ lab) t₂ (tr.map M.enc) = true := by
  obtain ⟨t₂, hst, hR'⟩ := steps_sim hh M ha hv hs s₂ hR
  obtain ⟨n₁, hn₁⟩ := checkLines_complete M hl hla hst
  obtain ⟨tr', e', s₂', hw, ho⟩ := aborts_sim e₀ hh M ha hR' hr
  obtain ⟨n₂, hn₂⟩ := abortFound_complete M hl (hla lab) ho
  rw [← hw] at hn₂
  exact ⟨max n₁ n₂, t₂,
    checkLines_mono (Nat.le_max_left n₁ n₂) lines _ _ (fun _ h => h) _
      (hn₁ [s₂] (List.mem_singleton_self _)),
    hR', abortFound_mono (Nat.le_max_right n₁ n₂) hn₂⟩

end Driver

end Prog

end Composed
