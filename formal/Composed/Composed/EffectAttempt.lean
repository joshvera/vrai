import Composed.EffectAbort

/-!
# Attempts: the driver's execution, failed runs included

`Steps (WStep h₁ ..)` chains the good runs of a driver. A harness also makes runs that fail, and
a failed run can change the driver's state. The driver theorem over `Steps` says nothing about
the lines written after such a run (`leaky` in `Examples/NetAttempt.lean`: `HSim`, a send that
times out after it sent, and the next line is rejected). This file states the driver theorem
over every attempt.

* An `Attempt` is one run of an action by the harness, by what it wrote: a good run and its
  line; a failed run with no operation returned, after which the harness goes on and writes
  nothing (`failed`); a run that failed at an operation, written as a partial line, which ends
  the log (`abort`). `Recover` is the harness's policy for the second kind: the errors it goes
  on after (`keep`) and the state it goes on from (`back`). `AttStep` is one attempt and
  `Steps (AttStep ..)` an execution; `logOf` is the log it wrote.
* **A failed attempt is a hidden step of the driver** (`Skip`). An execution is lines with any
  number of failed attempts before each and after the last, then possibly a partial line
  (`attempts_cases`), so every driver theorem with a gap applies with the gap `Reach Skip`.
* The simulation on failed attempts is `GapSim R Skip G₂`: the model matches a failed attempt
  by its gap `G₂`. `G₂ := Eq` is an atomic failure; `G₂ := Reach H₂` is hidden steps of the
  model; an error outside `keep` needs no match, because the log ends there. On operations the
  obligation is `FSim keep R G₂ h₁`, and in a world it gives the one on attempts
  (`skip_world`).
* **The driver theorem over attempts.** `attempts_sim`, `sim_safe`: the model explains the log
  of every execution. `acheck_attempts`, `attempts_not_rejected`: the validator for logs with a
  partial line, when it answers, does not reject it. For executions that end in a state:
  `verdict_attempts` (atomic failures, the plain verdict), `hverdict_attempts` (failures matched
  by hidden steps, the verdict with hidden steps). With enough fuel: `attempts_accepted`,
  `hattempts_accepted`, `attempts_abort_accepted`. `verdict_accepts_of_skips` is
  `verdict_accepts`, the case of a harness that goes on after no failure. In a world the
  obligation is on the handlers alone: `verdict_attempts_world`, `acheck_attempts_world`.
* **Necessity.** `Safe` relates a driver state to a model state when the model explains every
  log the driver can write from there. It is the weakest relation the theorem can conclude, and
  it is closed under failed attempts with the model standing still (`safe_skip`). So a failed
  attempt after which the driver can write a log the model does not explain from its state
  before the attempt gives an execution whose log the validator rejects whenever it answers
  (`unexplained_skip_rejected`). `Safe` is not claimed to satisfy `HSim`.
* **Adequacy.** `Handler.null`, whose every call fails, meets `HSim` and `FSim`
  (`null_hsim`, `null_fsim`), so the theorems above hold of a driver that writes no operation.
  The obligation that excludes it is coverage, a simulation of the model by the driver:
  `covering_attempts` (every behaviour of the model is the log of an execution with no failed
  attempt), `line_logs_agree`, and `null_not_covering`, `null_not_covers`.
-/

set_option linter.unusedSectionVars false

namespace Composed

/-- The driver whose every call fails at once and changes nothing. -/
def Handler.null {E : Type → Type} {σ ε : Type} (e : ε) : Handler E σ ε := fun _ _ => Act.fail e

namespace Prog

variable {E : Type → Type} {σ ε α : Type} {W : Type} [DecidableEq W] {Lab Ob : Type}
  [DecidableEq Ob] {A : Type} [DecidableEq A]

/-! ## Attempts -/

/-- What the harness does after a run that failed with no operation returned. -/
structure Recover (σ ε : Type) where
  /-- The errors it goes on after. After any other error the log ends. -/
  keep : ε → Bool
  /-- The state it goes on from, given the state before the run and the state at the failure. -/
  back : σ → σ → σ

/-- The harness that goes on after no failure. -/
def Recover.none : Recover σ ε := ⟨fun _ => false, fun s _ => s⟩

/-- The harness of a world: it puts the workload's state back and keeps the handler's, which
it cannot put back. -/
def Recover.world {ρ τ : Type} (keep : ε → Bool) : Recover (ρ × τ) ε :=
  ⟨keep, fun w t => (w.1, t.2)⟩

/-- A failed attempt at `lab` that the harness goes on after: the run failed with an error in
`keep` before any operation returned, and the harness goes on from `s'`. -/
def SkipAt (rc : Recover σ ε) (h : Handler E σ ε) (acts : Lab → Prog E σ ε α) (s : σ) (lab : Lab)
    (s' : σ) : Prop :=
  ∃ e t, RunL h (acts lab) s [] (.err e t) ∧ rc.keep e = true ∧ s' = rc.back s t

/-- **A failed attempt, as a hidden step of the driver.** -/
def Skip (rc : Recover σ ε) (h : Handler E σ ε) (acts : Lab → Prog E σ ε α) (s s' : σ) : Prop :=
  ∃ lab, SkipAt rc h acts s lab s'

theorem skip_none {h : Handler E σ ε} {acts : Lab → Prog E σ ε α} {s s' : σ} :
    ¬ Skip Recover.none h acts s s' := by
  rintro ⟨_, _, _, _, hk, _⟩
  cases hk

/-- One run of an action by the harness, by what it wrote. -/
inductive Attempt (Lab W Ob A : Type) where
  /-- A good run, and its line. -/
  | line (ln : Line Lab W Ob)
  /-- A failed run the harness goes on after. Nothing is written. -/
  | failed (lab : Lab)
  /-- A run that failed at the operation `tried` after the operations `ops` returned, written
  as a partial line. The log ends. -/
  | abort (lab : Lab) (ops : List W) (tried : A)

/-- What an attempt writes to the log. -/
def Attempt.entry : Attempt Lab W Ob A → Option (ALine Lab W Ob A)
  | .line ln => some (.line ln)
  | .failed _ => none
  | .abort lab ops a => some (.abort lab ops (some a))

/-- The line of an attempt that ended well. -/
def Attempt.line? : Attempt Lab W Ob A → Option (Line Lab W Ob)
  | .line ln => some ln
  | _ => none

/-- The log an execution wrote. -/
def logOf (atts : List (Attempt Lab W Ob A)) : List (ALine Lab W Ob A) :=
  atts.filterMap Attempt.entry

/-- The lines an execution wrote. -/
def linesOf (atts : List (Attempt Lab W Ob A)) : List (Line Lab W Ob) :=
  atts.filterMap Attempt.line?

theorem logOf_lines (lines : List (Line Lab W Ob)) :
    logOf (lines.map (Attempt.line (A := A))) = lines.map .line := by
  induction lines with
  | nil => rfl
  | cons ln lines ih =>
    simp only [List.map_cons, logOf, List.filterMap_cons, Attempt.entry]
    exact congrArg _ ih

theorem linesOf_lines (lines : List (Line Lab W Ob)) :
    linesOf (lines.map (Attempt.line (A := A))) = lines := by
  induction lines with
  | nil => rfl
  | cons ln lines ih =>
    simp only [List.map_cons, linesOf, List.filterMap_cons, Attempt.line?]
    exact congrArg _ ih

/-- **One attempt.** A good run writes its line. A run that failed with no operation returned
and an error in `rc.keep` writes nothing, and the harness goes on from `rc.back`. A run that
failed at an operation is written as a partial line, and nothing follows. A run that failed in
a step-layer part and is not of the second kind has no attempt: it is an error of the model
(`part_fails_sim`), reported outside the log. -/
def AttStep (rc : Recover σ ε) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) :
    AState σ → Attempt Lab W Ob A → AState σ → Prop
  | .live s, .line ln, .live s' => WStep h M acts view s ln s'
  | .live s, .failed lab, .live s' => SkipAt rc h acts s lab s'
  | .live s, .abort lab ops a, .aborted =>
    ∃ tr e t, ops = tr.map M.enc ∧ ErrL N h (acts lab) s tr (.op a) e t
  | _, _, _ => False

section Exec

variable {rc : Recover σ ε} {h : Handler E σ ε} {M : Matcher E W} {N : OpName E A}
  {acts : Lab → Prog E σ ε α} {view : σ → Ob}

theorem attStep_live {o o' : AState σ} {att : Attempt Lab W Ob A}
    (hs : AttStep rc h M N acts view o att o') : ∃ s, o = .live s := by
  cases o with
  | live s => exact ⟨s, rfl⟩
  | aborted => cases att <;> cases o' <;> exact hs.elim

/-- An execution with no failed attempt and no partial line is a behaviour of lines. -/
theorem steps_attempts (rc : Recover σ ε) (N : OpName E A) {s s' : σ}
    {lines : List (Line Lab W Ob)} (hs : Steps (WStep h M acts view) s lines s') :
    Steps (AttStep rc h M N acts view) (.live s) (lines.map .line) (.live s') := by
  induction hs with
  | refl s => exact Steps.refl _
  | step h₁ _ ih =>
    exact Steps.step (s₁ := .live _)
      (show AttStep rc h M N acts view (.live _) (.line _) (.live _) from h₁) ih

/-- **What an execution is.** Its lines, with any number of failed attempts before each line
and after the last; then it stands in a state, or its last attempt failed at an operation and
is the partial line that ends its log. -/
theorem attempts_cases {s : σ} {atts : List (Attempt Lab W Ob A)} {o : AState σ}
    (hs : Steps (AttStep rc h M N acts view) (.live s) atts o) :
    ∃ t, HSteps (Reach (Skip rc h acts)) (WStep h M acts view) s (linesOf atts) t ∧
      ((o = .live t ∧ logOf atts = (linesOf atts).map .line) ∨
        (o = .aborted ∧ ∃ lab tr a e t', ErrL N h (acts lab) t tr (.op a) e t' ∧
          logOf atts = (linesOf atts).map .line ++ [.abort lab (tr.map M.enc) (some a)])) := by
  generalize hst : AState.live s = st at hs
  induction hs generalizing s with
  | refl _ => subst hst; exact ⟨s, .done (Reach.refl _), Or.inl ⟨rfl, rfl⟩⟩
  | @step _ st₁ o att rest h₁ h₂ ih =>
    subst hst
    cases att with
    | line ln =>
      cases st₁ with
      | aborted => exact h₁.elim
      | live s₁ =>
        obtain ⟨t, hl, hc⟩ := ih rfl
        refine ⟨t, .step (Reach.refl _) h₁ hl, ?_⟩
        rcases hc with ⟨ho, hlog⟩ | ⟨ho, lab, tr, a, e, t', herr, hlog⟩
        · exact Or.inl ⟨ho, congrArg (ALine.line ln :: ·) hlog⟩
        · exact Or.inr ⟨ho, lab, tr, a, e, t', herr, congrArg (ALine.line ln :: ·) hlog⟩
    | failed lab =>
      cases st₁ with
      | aborted => exact h₁.elim
      | live s₁ =>
        obtain ⟨t, hl, hc⟩ := ih rfl
        exact ⟨t, hl.gap_trans (fun _ _ _ => Reach.trans) (Reach.step ⟨lab, h₁⟩ (Reach.refl _)),
          hc⟩
    | abort lab ops a =>
      cases st₁ with
      | live s₁ => exact h₁.elim
      | aborted =>
        obtain ⟨tr, e, t', rfl, herr⟩ := h₁
        cases h₂ with
        | refl _ => exact ⟨s, .done (Reach.refl _), Or.inr ⟨rfl, lab, tr, a, e, t', herr, rfl⟩⟩
        | step h₃ _ =>
          obtain ⟨_, hl⟩ := attStep_live h₃
          cases hl

end Exec

/-! ## The simulation on failed outcomes -/

section Generic

variable {S₁ S₂ : Type}

/-- A reflexive, transitive gap that matches every step matches every path. -/
theorem gapSim_reach {R : S₁ → S₂ → Prop} {H₁ : S₁ → S₁ → Prop} {G₂ : S₂ → S₂ → Prop}
    (hP : Pre G₂) (hG : GapSim R H₁ G₂) : GapSim R (Reach H₁) G₂ := by
  intro s₁ s₁' s₂ hR h
  induction h generalizing s₂ with
  | refl s => exact ⟨s₂, hP.refl _, hR⟩
  | step h _ ih =>
    obtain ⟨t₂, ht, hR'⟩ := hG _ _ _ hR h
    obtain ⟨s₂', hs, hR''⟩ := ih t₂ hR'
    exact ⟨s₂', hP.trans ht hs, hR''⟩

theorem pre_reach (H : S₁ → S₁ → Prop) : Pre (Reach H) := ⟨Reach.refl, Reach.trans⟩

end Generic

theorem pre_world {ρ τ : Type} {G : τ → τ → Prop} (hP : Pre G) : Pre (World (ρ := ρ) G) :=
  ⟨fun _ => ⟨rfl, hP.refl _⟩, fun h₁ h₂ => ⟨h₁.1.trans h₂.1, hP.trans h₁.2 h₂.2⟩⟩

section Failed

variable {σ₁ σ₂ : Type}

/-- **The simulation on failed outcomes of operations.** A failed operation of the driver with
an error in `keep`, from related states, leaves the driver related to a state the model's gap
`G₂` reaches. The three ways to meet it: `G₂ := Eq`, the failure is atomic up to `R`
(`fsim_atomic`, the hypothesis of `rollback_related`); `G₂ := Reach H₂`, the model matches the
failure by hidden steps; the error is not in `keep`, the harness ends the log there with a
partial line, and nothing is asked (`fsim_none`). `HSim` is the simulation on good outcomes. -/
def FSim (keep : ε → Bool) (R : σ₁ → σ₂ → Prop) (G₂ : σ₂ → σ₂ → Prop) (h₁ : Handler E σ₁ ε) :
    Prop :=
  ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → keep e = true → (h₁ β c).Run s₁ (.err e s₁') →
    ∃ s₂', G₂ s₂ s₂' ∧ R s₁' s₂'

/-- A harness that ends the log at every failure owes nothing for failures. -/
theorem fsim_none (R : σ₁ → σ₂ → Prop) (G₂ : σ₂ → σ₂ → Prop) (h₁ : Handler E σ₁ ε) :
    FSim (fun _ => false) R G₂ h₁ :=
  fun _ _ _ _ _ _ _ hk => nomatch hk

/-- Atomic failures: a failed operation keeps the driver related to the model's state. -/
theorem fsim_atomic {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    (hf : ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.err e s₁') → R s₁' s₂)
    (keep : ε → Bool) : FSim keep R Eq h₁ :=
  fun β c s₁ s₂ e s₁' hR _ ho => ⟨s₂, rfl, hf β c s₁ s₂ e s₁' hR ho⟩

theorem FSim.mono {keep : ε → Bool} {R : σ₁ → σ₂ → Prop} {G₂ G₂' : σ₂ → σ₂ → Prop}
    {h₁ : Handler E σ₁ ε} (hG : ∀ s t, G₂ s t → G₂' s t) (hf : FSim keep R G₂ h₁) :
    FSim keep R G₂' h₁ := fun β c s₁ s₂ e s₁' hR hk ho =>
  let ⟨s₂', hg, hR'⟩ := hf β c s₁ s₂ e s₁' hR hk ho
  ⟨s₂', hG _ _ hg, hR'⟩

/-- With hidden steps of the driver before its operations, the obligation is the same, for a
transitive gap of the model that matches the driver's. -/
theorem fsim_hid {keep : ε → Bool} {R : σ₁ → σ₂ → Prop} {G₁ : σ₁ → σ₁ → Prop}
    {G₂ : σ₂ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} (hP : Pre G₂) (hG : GapSim R G₁ G₂)
    (hf : FSim keep R G₂ h₁) : FSim keep R G₂ (Handler.hid G₁ h₁) := by
  intro β c s₁ s₂ e s₁' hR hk ho
  obtain ⟨u, hg, ho⟩ := run_hid.1 ho
  obtain ⟨u₂, hg₂, hR'⟩ := hG _ _ _ hR hg
  obtain ⟨s₂', hg', hR''⟩ := hf β c _ _ _ _ hR' hk ho
  exact ⟨s₂', hP.trans hg₂ hg', hR''⟩

/-- **From operations to attempts, in a world.** If the driver's failed operations are matched
by the gap `G₂` (`FSim`), then a failed attempt of a harness that puts the workload's state
back is matched by `G₂` on the model's handler state. Nothing is asked of the step-layer parts
before the first operation: they write the workload's state only. -/
theorem skip_world {ρ τ₁ τ₂ : Type} {keep : ε → Bool} {R : τ₁ → τ₂ → Prop}
    {G₂ : τ₂ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} (hP : Pre G₂) (hf : FSim keep R G₂ h₁)
    (acts : Lab → Prog E ρ ε α) :
    GapSim (World R)
      (Skip (Recover.world keep) (Handler.at (Lens.snd ρ τ₁) h₁) fun l => inWorld τ₁ (acts l))
      (World (ρ := ρ) G₂) := by
  rintro w _ v hR ⟨lab, e, t, hr, hk, rfl⟩
  obtain ⟨t₂, hg, hW⟩ := rollback_related_gap_on (K := fun e => keep e = true) hP
    (fun β c t₁ t₂ e t₁' hR hK ho => hf β c t₁ t₂ e t₁' hR hK ho) hR hr
    (fun _ _ he => by cases he; exact hk)
  exact ⟨(v.1, t₂), ⟨rfl, hg⟩, hW⟩

/-- `skip_world` for atomic failures: the model's world stays where it is. -/
theorem skip_world_eq {ρ τ₁ τ₂ : Type} {keep : ε → Bool} {R : τ₁ → τ₂ → Prop}
    {h₁ : Handler E τ₁ ε} (hf : FSim keep R Eq h₁) (acts : Lab → Prog E ρ ε α) :
    GapSim (World R)
      (Skip (Recover.world keep) (Handler.at (Lens.snd ρ τ₁) h₁) fun l => inWorld τ₁ (acts l))
      (@Eq (ρ × τ₂)) := fun w w' v hR hsk =>
  let ⟨v', hg, hW⟩ := skip_world Pre.eq hf acts w w' v hR hsk
  ⟨v, rfl, (Prod.ext hg.1 hg.2 : v = v') ▸ hW⟩

end Failed

/-! ## The driver theorem over attempts -/

/-- Lines with gaps, as a log that stands in the state they end in. -/
theorem hsteps_lines {line : σ → Line Lab W Ob → σ → Prop}
    {ab : σ → Lab → List W → Option A → Prop} {G : σ → σ → Prop} {s t : σ}
    {lines : List (Line Lab W Ob)} (hs : HSteps G line s lines t) :
    HSteps (aGap G) (AStepOf line ab) (.live s) (lines.map .line) (.live t) := by
  induction hs with
  | done hg => exact .done (show aGap G (.live _) (.live _) from hg)
  | step h₀ h₁ _ ih =>
    exact .step (t := .live _) (s₁ := .live _) (show aGap G (.live _) (.live _) from h₀)
      (show AStepOf line ab (.live _) (.line _) (.live _) from h₁) ih

/-- **The model explains the log** `entries` from `s`: it has a behaviour of these entries, with
gaps `G` between them. When the validator answers, this is exactly a log it does not reject
(`acheck_exact_gap`, `acheck_rejects`). -/
def Explains (G : σ → σ → Prop) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (s : σ) (entries : List (ALine Lab W Ob A)) :
    Prop :=
  ∃ o, HSteps (aGap G) (AStep h M N acts view) (.live s) entries o

/-- **A log the model does not explain is rejected**, whenever the validator answers. -/
theorem acheck_rejects {G : σ → σ → Prop} {C : Closer σ G} {n : Nat} {h : Handler E σ ε}
    {M : Matcher E W} {N : OpName E A} {acts : Lab → Prog E σ ε α} {view : σ → Ob} {s : σ}
    {entries : List (ALine Lab W Ob A)} (hne : ¬ Explains G h M N acts view s entries)
    {res : AEnd σ} (hver : acheck C n h M N acts view [s] entries = some res) :
    res.isRejected = true :=
  AEnd.isRejected_iff.2 fun o hh =>
    let ⟨_, hs, hst⟩ := (acheck_exact_gap _ _ res hver o).1 hh
    hne ⟨o, List.mem_singleton.1 hs ▸ hst⟩

/-- **Never rejected, as a relation** between a state of the driver and a state of the model:
the model explains the log of every execution of the driver. `step` is one attempt of the
driver (`AttStep`) and `ok s₂ log` says that the model explains `log` from `s₂` (`Explains`). -/
def Safe {σ₁ σ₂ : Type} (step : AState σ₁ → Attempt Lab W Ob A → AState σ₁ → Prop)
    (ok : σ₂ → List (ALine Lab W Ob A) → Prop) (s₁ : σ₁) (s₂ : σ₂) : Prop :=
  ∀ atts o₁, Steps step (.live s₁) atts o₁ → ok s₂ (logOf atts)

section Driver

variable {σ₁ σ₂ : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
  (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
  {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
  {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
  {rc : Recover σ₁ ε} {s₁ s₁' : σ₁} {s₂ : σ₂}

include hh ha hv

/-! ### Executions that end in a state -/

/-- **Atomic failures, lines with failed attempts between them.** The plain verdict does not
reject the lines. -/
theorem verdict_skips (hF : GapSim R (Skip rc h₁ acts₁) Eq) (hR : R s₁ s₂)
    {lines : List (Line Lab W Ob)}
    (hs : HSteps (Reach (Skip rc h₁ acts₁)) (WStep h₁ M acts₁ view₁) s₁ lines s₁') {n : Nat}
    {ends : List σ₂} (hver : verdict n h₂ M acts₂ view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ := hsteps_sim hh M ha hv (gapSim_reach Pre.eq hF) hs s₂ hR
  exact ⟨s₂', (verdict_exact hver s₂').2 ⟨s₂, List.mem_singleton_self _, hsteps_eq.1 hst⟩, hR'⟩

/-- **`verdict_accepts` is the case of no failed attempt**: a harness that goes on after no
failure has no failed attempt to match, and a behaviour of lines is its execution. -/
theorem verdict_accepts_of_skips {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : Steps (WStep h₁ M acts₁ view₁) s₁ lines s₁') {n : Nat} {ends : List σ₂}
    (hver : verdict n h₂ M acts₂ view₂ [s₂] lines = some ends) : ∃ s₂' ∈ ends, R s₁' s₂' :=
  verdict_skips hh M ha hv (rc := Recover.none) (fun _ _ _ _ hk => (skip_none hk).elim) hR
    (hsteps_of_steps Reach.refl hs) hver

variable (N : OpName E A) {atts : List (Attempt Lab W Ob A)}

/-- **The driver theorem over attempts, atomic failures.** Every failed attempt the harness
goes on after leaves the driver related to the model's state before it. Then for an execution
that ends in a state, the plain verdict on its lines, when it answers, lists a state related to
the driver's. -/
theorem verdict_attempts (hF : GapSim R (Skip rc h₁ acts₁) Eq) (hR : R s₁ s₂)
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts (.live s₁')) {n : Nat}
    {ends : List σ₂} (hver : verdict n h₂ M acts₂ view₂ [s₂] (linesOf atts) = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' := by
  obtain ⟨t, hl, ⟨ho, -⟩ | ⟨ho, -⟩⟩ := attempts_cases hs
  · cases ho
    exact verdict_skips hh M ha hv hF hR hl hver
  · cases ho

/-- **The driver theorem over attempts, failures matched by hidden steps.** Every failed
attempt the harness goes on after is matched by zero or more hidden steps of the model. Then
the verdict with hidden steps between lines does not reject the lines. For at most `k` failed
attempts before each line, each matched by at most `m` hidden steps, the bounded verdict is
`hverdictK_accepts_mul` with the hidden relation `Skip`. -/
theorem hverdict_attempts {Hd : Hidden σ₂} (hH : HiddenSim R (Skip rc h₁ acts₁) Hd.rel)
    (hR : R s₁ s₂) (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts (.live s₁'))
    {n k : Nat} {ends : List σ₂}
    (hver : hverdict Hd n k h₂ M acts₂ view₂ [s₂] (linesOf atts) = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' := by
  obtain ⟨t, hl, ⟨ho, -⟩ | ⟨ho, -⟩⟩ := attempts_cases hs
  · cases ho
    exact hverdict_accepts hh M ha hv hH hR hl hver
  · cases ho

/-- **Accepted with enough fuel**, atomic failures, listed model handlers and actions. -/
theorem attempts_accepted (hF : GapSim R (Skip rc h₁ acts₁) Eq)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l)) (hR : R s₁ s₂)
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts (.live s₁')) :
    ∃ n, ∃ s₂' ∈ checkLines n h₂ M acts₂ view₂ [s₂] (linesOf atts), R s₁' s₂' := by
  obtain ⟨t, hln, ⟨ho, -⟩ | ⟨ho, -⟩⟩ := attempts_cases hs
  · cases ho
    obtain ⟨s₂', hst, hR'⟩ := hsteps_sim hh M ha hv (gapSim_reach Pre.eq hF) hln s₂ hR
    obtain ⟨n, hn⟩ := checkLines_complete M hl hla (hsteps_eq.1 hst)
    exact ⟨n, s₂', hn [s₂] (List.mem_singleton_self _), hR'⟩
  · cases ho

/-- **Accepted with enough fuel**, failures matched by hidden steps, a complete `Hidden`. -/
theorem hattempts_accepted {Hd : Hidden σ₂} (hH : HiddenSim R (Skip rc h₁ acts₁) Hd.rel)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l)) (hc : Hd.Complete)
    (hR : R s₁ s₂) (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts (.live s₁')) :
    ∃ n k, ∃ s₂' ∈ hcheckLines Hd n k h₂ M acts₂ view₂ [s₂] (linesOf atts), R s₁' s₂' := by
  obtain ⟨t, hln, ⟨ho, -⟩ | ⟨ho, -⟩⟩ := attempts_cases hs
  · cases ho
    exact hdriver_accepted hh M ha hv hH hl hla hc hR hln
  · cases ho

/-! ### Every execution, a partial line included -/

variable {G₂ : σ₂ → σ₂ → Prop} (hP : Pre G₂) (hF : GapSim R (Skip rc h₁ acts₁) G₂)
  {o₁ : AState σ₁}

include hP hF

/-- **The driver theorem over attempts.** The handlers simulate on good outcomes (`HSim`), the
actions simulate, the views agree, and every failed attempt the harness goes on after is
matched by the model's gap `G₂`, which is reflexive and transitive. Then the model explains the
log of every execution, and stands where the driver does: in a related state, or at the partial
line. Nothing is assumed about the failure that a partial line records. -/
theorem attempts_sim (hR : R s₁ s₂)
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) :
    ∃ o₂, HSteps (aGap G₂) (AStep h₂ M N acts₂ view₂) (.live s₂) (logOf atts) o₂ ∧
      aGap R o₁ o₂ := by
  obtain ⟨t, hl, hc⟩ := attempts_cases hs
  obtain ⟨t₂, hst, hR'⟩ := hsteps_sim hh M ha hv (gapSim_reach hP hF) hl s₂ hR
  rcases hc with ⟨rfl, hlog⟩ | ⟨rfl, lab, tr, a, e, t', herr, hlog⟩
  · exact ⟨.live t₂, hlog ▸ hsteps_lines hst, hR'⟩
  · exact ⟨.aborted, hlog ▸ hsteps_abort hst (aborts_harness_sim hh M N ha hR' herr), trivial⟩

/-- **A simulating driver is safe**: the relation is inside `Safe`. -/
theorem sim_safe (hR : R s₁ s₂) :
    Safe (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁ s₂ :=
  fun _ _ hs =>
    let ⟨o₂, hst, _⟩ := attempts_sim hh M ha hv N hP hF hR hs
    ⟨o₂, hst⟩

/-- **The validator does not reject the log of any execution.** When it answers, its answer
allows an end that stands where the driver does. With `Closer.id` there are no hidden steps and
the failures are atomic; with `Hd.closer n k` the failures are matched by hidden steps. -/
theorem acheck_attempts (C : Closer σ₂ G₂) (hR : R s₁ s₂)
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) {n : Nat} {res : AEnd σ₂}
    (hver : acheck C n h₂ M N acts₂ view₂ [s₂] (logOf atts) = some res) :
    ∃ o₂, res.Has o₂ ∧ aGap R o₁ o₂ := by
  obtain ⟨o₂, hst, hR'⟩ := attempts_sim hh M ha hv N hP hF hR hs
  exact ⟨o₂, (acheck_exact_gap _ _ res hver o₂).2 ⟨s₂, List.mem_singleton_self _, hst⟩, hR'⟩

theorem attempts_not_rejected (C : Closer σ₂ G₂) (hR : R s₁ s₂)
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) {n : Nat} {res : AEnd σ₂}
    (hver : acheck C n h₂ M N acts₂ view₂ [s₂] (logOf atts) = some res) :
    res.isRejected = false := by
  obtain ⟨o₂, hh₂, -⟩ := acheck_attempts hh M ha hv N hP hF C hR hs hver
  exact Bool.eq_false_iff.2 fun hrej => AEnd.isRejected_iff.1 hrej o₂ hh₂

omit hP hF in
/-- **An execution that ends in a partial line is accepted with enough fuel**, atomic failures,
listed model handlers and actions: the validator lists an end state of the lines and finds,
from it, the run stopped at the operation the harness failed at. -/
theorem attempts_abort_accepted (hF : GapSim R (Skip rc h₁ acts₁) Eq)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l)) (hR : R s₁ s₂)
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts .aborted) :
    ∃ (lab : Lab) (tr : List (Event E)) (a : A),
      logOf atts = (linesOf atts).map .line ++ [.abort lab (tr.map M.enc) (some a)] ∧
      ∃ n, ∃ t₂ ∈ checkLines n h₂ M acts₂ view₂ [s₂] (linesOf atts),
        ∃ t₂', t₂' ∈ lineEnds n h₂ M (stopP (N.is a) (acts₂ lab)) (fun _ => true) t₂
          (tr.map M.enc) := by
  obtain ⟨t, hln, ⟨ho, -⟩ | ⟨-, lab, tr, a, e, t', herr, hlog⟩⟩ := attempts_cases hs
  · cases ho
  · obtain ⟨t₂, hst, hR'⟩ := hsteps_sim hh M ha hv (gapSim_reach Pre.eq hF) hln s₂ hR
    obtain ⟨t₂', hc, -⟩ := errL_sim (F := fun _ _ => True) hh
      (fun _ _ _ _ _ _ _ _ => trivial) N herr _ t₂ (ha lab) hR'
    obtain ⟨n, hn, hn'⟩ := abort_found M N hl hla (hsteps_eq.1 hst) hc
    exact ⟨lab, tr, a, hlog, n, t₂, hn, t₂', hn'⟩

end Driver

/-! ### In a world -/

section InWorld

variable {ρ τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
  (hh : HSim R h₁ h₂) {keep : ε → Bool} (M : Matcher E W) (N : OpName E A)
  (acts : Lab → Prog E ρ ε α) (view : ρ → Ob) {w w' : ρ × τ₁} {v : ρ × τ₂}
  {atts : List (Attempt Lab W Ob A)}

include hh

/-- **The driver theorem over attempts, from the handlers alone, atomic failures.** In a world
the whole obligation is on the driver's handler: `HSim` for its good outcomes and `FSim` for
its failed ones (the hypothesis of `rollback_related`, for the errors the harness goes on
after). The harness puts the workload's state back after a failed attempt. -/
theorem verdict_attempts_world (hf : FSim keep R Eq h₁) (hR : World R w v)
    (hs : Steps (AttStep (Recover.world keep) (Handler.at (Lens.snd ρ τ₁) h₁) M N
      (fun l => inWorld τ₁ (acts l)) (fun w => view w.1)) (.live w) atts (.live w'))
    {n : Nat} {ends : List (ρ × τ₂)}
    (hver : verdict n (Handler.at (Lens.snd ρ τ₂) h₂) M (fun l => inWorld τ₂ (acts l))
      (fun v => view v.1) [v] (linesOf atts) = some ends) : ∃ v' ∈ ends, World R w' v' :=
  verdict_attempts (hsim_world hh) M (fun l => psim_world R (acts l))
    (fun _ _ hR => congrArg view hR.1) N (skip_world_eq hf acts) hR hs hver

/-- **The driver theorem over attempts in a world, with a partial line and a gap.** The driver's
failed operations are matched by the gap `G₂` on the model's handler state, and the validator
closes its frontier under that gap in the world. -/
theorem acheck_attempts_world {G₂ : τ₂ → τ₂ → Prop} (hP : Pre G₂) (hf : FSim keep R G₂ h₁)
    (C : Closer (ρ × τ₂) (World G₂)) (hR : World R w v) {o₁ : AState (ρ × τ₁)}
    (hs : Steps (AttStep (Recover.world keep) (Handler.at (Lens.snd ρ τ₁) h₁) M N
      (fun l => inWorld τ₁ (acts l)) (fun w => view w.1)) (.live w) atts o₁)
    {n : Nat} {res : AEnd (ρ × τ₂)}
    (hver : acheck C n (Handler.at (Lens.snd ρ τ₂) h₂) M N (fun l => inWorld τ₂ (acts l))
      (fun v => view v.1) [v] (logOf atts) = some res) :
    ∃ o₂, res.Has o₂ ∧ aGap (World R) o₁ o₂ :=
  acheck_attempts (hsim_world hh) M (fun l => psim_world R (acts l))
    (fun _ _ hR => congrArg view hR.1) N (pre_world hP) (skip_world hP hf acts) C hR hs hver

/-- The same with no hidden steps: atomic failures and `Closer.id`. -/
theorem acheck_attempts_world_eq (hf : FSim keep R Eq h₁) (hR : World R w v)
    {o₁ : AState (ρ × τ₁)}
    (hs : Steps (AttStep (Recover.world keep) (Handler.at (Lens.snd ρ τ₁) h₁) M N
      (fun l => inWorld τ₁ (acts l)) (fun w => view w.1)) (.live w) atts o₁)
    {n : Nat} {res : AEnd (ρ × τ₂)}
    (hver : acheck Closer.id n (Handler.at (Lens.snd ρ τ₂) h₂) M N
      (fun l => inWorld τ₂ (acts l)) (fun v => view v.1) [v] (logOf atts) = some res) :
    ∃ o₂, res.Has o₂ ∧ aGap (World R) o₁ o₂ :=
  acheck_attempts (hsim_world hh) M (fun l => psim_world R (acts l))
    (fun _ _ hR => congrArg view hR.1) N Pre.eq (skip_world_eq hf acts) Closer.id hR hs hver

end InWorld

/-! ## Necessity: what a failed attempt may leave behind -/

section Necessity

variable {σ₁ σ₂ : Type} {step : AState σ₁ → Attempt Lab W Ob A → AState σ₁ → Prop}
  {ok : σ₂ → List (ALine Lab W Ob A) → Prop}

/-- A failed attempt writes nothing, so what follows it is a log of the state before it. -/
theorem safe_failed {s₁ s₁' : σ₁} {s₂ : σ₂} {lab : Lab} (hsafe : Safe step ok s₁ s₂)
    (hf : step (.live s₁) (.failed lab) (.live s₁')) : Safe step ok s₁' s₂ :=
  fun atts o₁ hs => hsafe (.failed lab :: atts) o₁ (Steps.step hf hs)

variable {rc : Recover σ₁ ε} {h₁ : Handler E σ₁ ε} {M : Matcher E W} {N : OpName E A}
  {acts₁ : Lab → Prog E σ₁ ε α} {view₁ : σ₁ → Ob}

/-- **The condition on failed attempts is necessary.** `Safe` is the conclusion of the driver
theorem, so it is the weakest relation a proof of it can use; and `Safe` meets the condition on
failed attempts in its atomic form: a failed attempt keeps the driver safe for the model's
state before the attempt. A relation `R` with `GapSim R Skip G₂` is one way to prove this
(`sim_safe`); no driver that is never rejected can violate it. -/
theorem safe_skip :
    GapSim (Safe (AttStep rc h₁ M N acts₁ view₁) ok) (Skip rc h₁ acts₁) Eq :=
  fun _ s₁' s₂ hsafe ⟨_, hsk⟩ => ⟨s₂, rfl, safe_failed (s₁' := s₁') hsafe hsk⟩

/-- **A failed attempt the model cannot absorb gives a rejected log.** The harness goes on
after a failed attempt from `s₁` to `s₁'`, and from `s₁'` the driver can write a log that the
model does not explain from `s₂`. Then the driver has an execution from `s₁` with that log, and
the validator from `s₂` rejects it whenever it answers. -/
theorem unexplained_skip_rejected {G₂ : σ₂ → σ₂ → Prop} {h₂ : Handler E σ₂ ε}
    {acts₂ : Lab → Prog E σ₂ ε α} {view₂ : σ₂ → Ob} {s₁ s₁' : σ₁} {s₂ : σ₂}
    (hsk : Skip rc h₁ acts₁ s₁ s₁') {atts : List (Attempt Lab W Ob A)} {o₁ : AState σ₁}
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁') atts o₁)
    (hne : ¬ Explains G₂ h₂ M N acts₂ view₂ s₂ (logOf atts)) :
    ∃ atts', Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts' o₁ ∧
      logOf atts' = logOf atts ∧
      ∀ (C : Closer σ₂ G₂) (n : Nat) (res : AEnd σ₂),
        acheck C n h₂ M N acts₂ view₂ [s₂] (logOf atts') = some res → res.isRejected = true := by
  obtain ⟨lab, hsk⟩ := hsk
  exact ⟨.failed lab :: atts,
    Steps.step (show AttStep rc h₁ M N acts₁ view₁ (.live s₁) (.failed lab) (.live s₁') from hsk)
      hs, rfl,
    fun _ _ _ hver => acheck_rejects hne hver⟩

end Necessity

/-! ## Adequacy: coverage excludes the driver that does nothing -/

section Adequacy

variable {σ₁ σ₂ : Type}

/-- The null driver simulates every model handler through every relation: it has no good
outcome. -/
theorem null_hsim (e : ε) (R : σ₁ → σ₂ → Prop) (h₂ : Handler E σ₂ ε) :
    HSim R (Handler.null e) h₂ := by
  intro β c s₁ s₂ b s₁' _ ho
  simp [Handler.null, Act.run_fail] at ho

/-- Its failures are atomic, so it meets the simulation on failed outcomes too. -/
theorem null_fsim (e : ε) (keep : ε → Bool) (R : σ₁ → σ₂ → Prop) :
    FSim keep R Eq (Handler.null (E := E) e) := by
  intro β c s₁ s₂ e' s₁' hR _ ho
  have : e' = e ∧ s₁' = s₁ := by simpa [Handler.null, Act.run_fail] using ho
  exact ⟨s₂, rfl, this.2 ▸ hR⟩

/-- **Coverage.** The driver simulates the model on good outcomes (`HSim` from the model to the
driver, through `R'`; on one state type this is `Covers`, by `covers_iff_hsim`). Then every
behaviour of the model is the log of an execution of the driver with no failed attempt. With
the driver theorem, the logs of lines the validator accepts are those the driver can write
(`line_logs_agree`). -/
theorem covering_attempts {R' : σ₂ → σ₁ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hc : HSim R' h₂ h₁) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R' (acts₂ l) (acts₁ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₂ s₁, R' s₂ s₁ → view₂ s₂ = view₁ s₁)
    (rc : Recover σ₁ ε) {s₁ : σ₁} {s₂ s₂' : σ₂} {lines : List (Line Lab W Ob)} (hR : R' s₂ s₁)
    (hs : Steps (WStep h₂ M acts₂ view₂) s₂ lines s₂') :
    ∃ s₁', Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) (lines.map .line) (.live s₁') ∧
      R' s₂' s₁' := by
  obtain ⟨s₁', hst, hR'⟩ := steps_sim hc M ha hv hs s₁ hR
  exact ⟨s₁', steps_attempts rc N hst, hR'⟩

/-- **With coverage, the driver writes exactly the model's logs of lines**, from related
states: simulation gives one direction (the driver theorem), coverage the other. -/
theorem line_logs_agree {R : σ₁ → σ₂ → Prop} {R' : σ₂ → σ₁ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂) (hc : HSim R' h₂ h₁) (M : Matcher E W)
    {acts₁ : Lab → Prog E σ₁ ε α} {acts₂ : Lab → Prog E σ₂ ε α}
    (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) (hb : ∀ l, PSim R' (acts₂ l) (acts₁ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    (hv' : ∀ s₂ s₁, R' s₂ s₁ → view₂ s₂ = view₁ s₁) {s₁ : σ₁} {s₂ : σ₂} (hR : R s₁ s₂)
    (hR' : R' s₂ s₁) (lines : List (Line Lab W Ob)) :
    (∃ s₁', Steps (WStep h₁ M acts₁ view₁) s₁ lines s₁') ↔
      ∃ s₂', Steps (WStep h₂ M acts₂ view₂) s₂ lines s₂' :=
  ⟨fun ⟨_, hs⟩ => let ⟨s₂', hst, _⟩ := steps_sim hh M ha hv hs s₂ hR; ⟨s₂', hst⟩,
   fun ⟨_, hs⟩ => let ⟨s₁', hst, _⟩ := steps_sim hc M hb hv' hs s₁ hR'; ⟨s₁', hst⟩⟩

/-- **The null driver covers no model that can do anything**: where an operation of the model
has a good outcome from a related state, the null driver does not simulate it. -/
theorem null_not_covering {R' : σ₂ → σ₁ → Prop} {h₂ : Handler E σ₂ ε} (e : ε) {β : Type}
    {c : E β} {s₁ : σ₁} {s₂ s₂' : σ₂} {b : β} (hR : R' s₂ s₁)
    (ho : (h₂ β c).Run s₂ (.ok b s₂')) : ¬ HSim R' h₂ (Handler.null e) := by
  intro hc
  obtain ⟨s₁', ho₁, -⟩ := hc β c s₂ s₁ b s₂' hR ho
  simp [Handler.null, Act.run_fail] at ho₁

theorem null_not_covers {h₂ : Handler E σ ε} (e : ε) {β : Type} {c : E β} {s s' : σ} {b : β}
    (ho : (h₂ β c).Run s (.ok b s')) : ¬ Covers (Handler.null e) h₂ :=
  fun hc => null_not_covering e rfl ho ((covers_iff_hsim _ _).1 hc)

end Adequacy

end Prog

end Composed
