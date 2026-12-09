import Composed.EffectAbort

/-!
# Attempts: the driver's execution, failed runs included

`Steps (WStep h₁ ..)` chains the good runs of a driver. A harness also makes runs that fail, and
a failed run can change the driver's state. The driver theorem over `Steps` says nothing about
the lines written after such a run (`leaky` in `Examples/NetAttempt.lean`: `HSim`, a send that
times out after it sent, and the next line is rejected). This file states the driver theorem
over every attempt.

* An `Attempt` is one run of an action by the harness, by what it wrote: a good run and its
  line; a failed run after which the harness goes on and writes nothing (`failed`); a run the
  harness did not complete, written as a partial line, which ends the log (`abort`). The
  partial line has the three causes of the log format (`Died`): the run failed at an operation,
  was stopped before one, or ended well and the harness died before it wrote the line.
  `Recover` is the harness's policy for a failed run: whether it goes on, given the operations
  that returned and the error (`keep`), and the state it goes on from (`back`). `AttStep` is
  one attempt and `Steps (AttStep ..)` an execution; `logOf` is the log it wrote. Every run of
  an action is an attempt or a failure in a step-layer part that the harness does not go on
  after, which is an error of the model (`run_classified`).
* **A failed attempt is a hidden step of the driver** (`Skip`). An execution is lines with any
  number of failed attempts before each and after the last, then possibly a partial line
  (`attempts_cases`), so every driver theorem with a gap applies with the gap `Reach Skip`.
* The simulation on failed attempts is `GapSim R Skip G₂`: the model matches a failed attempt
  by its gap `G₂`. `G₂ := Eq` is an atomic failure; `G₂ := Reach H₂` is hidden steps of the
  model; a failure the harness does not go on after needs no match, because the log ends
  there. On operations the obligation is `FSim keep R G₂ h₁`, and in a world it gives the one
  on attempts for a harness that goes on only when no operation returned (`skip_world`). A
  harness that goes on after operations returned, writing nothing, owes the match of those
  operations too (`OSim`, `skip_world_ops`).
* **The driver theorem over attempts.** `attempts_sim`: the model explains the log of every
  execution. `acheck_attempts`, `attempts_not_rejected`: the validator for logs with a partial
  line, when it answers, does not reject it. For executions that end in a state:
  `verdict_attempts` (atomic failures, the plain verdict), `hverdict_attempts` (failures matched
  by hidden steps, the verdict with hidden steps). With enough fuel: `attempts_accepted`,
  `hattempts_accepted`, `attempts_abort_accepted`. `verdict_accepts_of_skips` is
  `verdict_accepts`, the case of a harness that goes on after no failure. In a world the
  obligation is on the handlers alone: `verdict_attempts_world`, `acheck_attempts_world`.
* **Never rejected, exactly.** `SafeF` relates a driver state to a frontier of the model, the
  set of states the validator starts from, when the model explains every log the driver can
  write from some state of the frontier. A relation between driver states and frontiers is
  `FClosed` when every attempt keeps it: a failed attempt with the same frontier, a line with
  the frontier after the line, a partial line accepted from the frontier. `SafeF` is the
  greatest such relation (`safeF_closed`, `FClosed.safeF`), so `SafeF` holds exactly when one
  exists (`safeF_iff`). A simulation gives one (`sim_fclosed`, `sim_safeF`). When the
  validator answers, `SafeF` is the driver none of whose logs is rejected
  (`safeF_not_rejected`, `unsafe_rejected`, `safeF_iff_never_rejected`). It is not proved that
  a safe driver has a relation `R` that meets `HSim` and `FSim`.
* **Adequacy.** `Handler.null`, whose every call fails, meets `HSim` and `FSim`
  (`null_hsim`, `null_fsim`), so the theorems above hold of a driver that writes no operation.
  The obligation that excludes it is coverage, a simulation of the model by the driver:
  `covering_attempts` (every behaviour of the model is the log of an execution with no failed
  attempt), `line_logs_agree`, and `null_not_covering`, `null_not_covers`.
* Not covered: a harness that writes the partial operations of a failed run and then goes on.
  The log format ends at a partial line (`abort_ends`).
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α : Type} {W : Type} [DecidableEq W] {Lab Ob : Type}
  [DecidableEq Ob] {A : Type} [DecidableEq A]

/-! ## Attempts -/

/-- What the harness does after a run that failed. -/
structure Recover (E : Type → Type) (σ ε : Type) where
  /-- Whether it goes on, writing nothing, given the operations that returned before the
  failure and the error. Where it does not, the run is a partial line and the log ends. -/
  keep : List (Event E) → ε → Bool
  /-- The state it goes on from, given the state before the run and the state at the failure. -/
  back : σ → σ → σ

/-- The harness that goes on after no failure. -/
def Recover.none : Recover E σ ε := ⟨fun _ _ => false, fun s _ => s⟩

/-- The harness of a world that goes on after a failure with an error in `keep` and no
operation returned: it puts the workload's state back and keeps the handler's, which it cannot
put back. -/
def Recover.world {ρ τ : Type} (keep : ε → Bool) : Recover E (ρ × τ) ε :=
  ⟨fun tr e => tr.isEmpty && keep e, fun w t => (w.1, t.2)⟩

/-- The harness of a world that goes on after every failure with an error in `keep`, also
after operations returned. It writes nothing for them. -/
def Recover.worldOps {ρ τ : Type} (keep : ε → Bool) : Recover E (ρ × τ) ε :=
  ⟨fun _ e => keep e, fun w t => (w.1, t.2)⟩

/-- A failed attempt at `lab` that the harness goes on after: the run failed, after the
operations `tr` returned, with an error the harness goes on after (`rc.keep tr e`), and the
harness goes on from `s'`. Nothing is written. -/
def SkipAt (rc : Recover E σ ε) (h : Handler E σ ε) (acts : Lab → Prog E σ ε α) (s : σ)
    (lab : Lab) (s' : σ) : Prop :=
  ∃ tr e t, RunL h (acts lab) s tr (.err e t) ∧ rc.keep tr e = true ∧ s' = rc.back s t

/-- **A failed attempt, as a hidden step of the driver.** -/
def Skip (rc : Recover E σ ε) (h : Handler E σ ε) (acts : Lab → Prog E σ ε α) (s s' : σ) : Prop :=
  ∃ lab, SkipAt rc h acts s lab s'

theorem skip_none {h : Handler E σ ε} {acts : Lab → Prog E σ ε α} {s s' : σ} :
    ¬ Skip Recover.none h acts s s' := by
  rintro ⟨_, _, _, _, _, hk, _⟩
  cases hk

/-- **A run the harness did not complete, as the partial line it wrote.** The three causes on
the driver's side: the run failed at the operation named `a` (`tried = some a`); the run was
stopped before the operation named `a`, a cancellation (`tried = some a`); the run ended well
after at least one operation and the harness died before it wrote the line (`tried = none`).
`ops` are the operations that returned. -/
def Died (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A) (acts : Lab → Prog E σ ε α)
    (s : σ) (lab : Lab) (ops : List W) : Option A → Prop
  | some a => ∃ tr t, ops = tr.map M.enc ∧
      ((∃ e, ErrL N h (acts lab) s tr (.op a) e t) ∨
        RunL h (cutP (N.is a) (acts lab)) s tr (.ok none t))
  | none => ∃ tr r t, ops = tr.map M.enc ∧ tr ≠ [] ∧ RunL h (acts lab) s tr (.ok r t)

/-- **Every partial line a simulating driver writes is one the model accepts**, whichever of
the three causes it has (`aborts_harness_sim`, `aborts_cut_sim`, `aborts_end_sim`). Nothing is
assumed about a failed operation. -/
theorem died_sim {σ₁ σ₂ : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) {s₁ : σ₁} {s₂ : σ₂}
    (hR : R s₁ s₂) {lab : Lab} {ops : List W} {a : Option A}
    (hd : Died h₁ M N acts₁ s₁ lab ops a) : Aborts h₂ M N acts₂ s₂ lab ops a := by
  cases a with
  | some a =>
    obtain ⟨tr, t, rfl, ⟨e, herr⟩ | hcut⟩ := hd
    · exact aborts_harness_sim hh M N ha hR herr
    · exact aborts_cut_sim hh M N ha hR hcut
  | none =>
    obtain ⟨tr, r, t, rfl, hne, hr⟩ := hd
    exact aborts_end_sim hh M N ha hR hr hne

/-- A good run with at least one operation, whose line the harness did not write, is the
partial line with no attempted operation. -/
theorem died_of_line {h : Handler E σ ε} {M : Matcher E W} (N : OpName E A)
    {acts : Lab → Prog E σ ε α} {view : σ → Ob} {s s' : σ} {ln : Line Lab W Ob}
    (hw : WStep h M acts view s ln s') (hne : ln.ops ≠ []) :
    Died h M N acts s ln.lab ln.ops none := by
  obtain ⟨tr, r, hops, hr, -⟩ := hw
  exact ⟨tr, r, s', hops, fun h0 => hne (by rw [hops, h0]; rfl), hr⟩

/-- One run of an action by the harness, by what it wrote. -/
inductive Attempt (Lab W Ob A : Type) where
  /-- A good run, and its line. -/
  | line (ln : Line Lab W Ob)
  /-- A failed run the harness goes on after. Nothing is written. -/
  | failed (lab : Lab)
  /-- A run the harness did not complete, written as a partial line: the operations `ops`
  returned, and `tried` is the operation it failed at or was stopped before, if any. The log
  ends. -/
  | abort (lab : Lab) (ops : List W) (tried : Option A)

/-- What an attempt writes to the log. -/
def Attempt.entry : Attempt Lab W Ob A → Option (ALine Lab W Ob A)
  | .line ln => some (.line ln)
  | .failed _ => none
  | .abort lab ops a => some (.abort lab ops a)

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

/-- **One attempt.** A good run writes its line. A failed run the harness goes on after
(`SkipAt`) writes nothing, and the harness goes on from `rc.back`. A run the harness did not
complete (`Died`) is written as a partial line, and nothing follows. A run that failed in a
step-layer part and that the harness does not go on after has no attempt: it is an error of the
model (`part_fails_sim`), reported outside the log. `run_classified` says these are all the
runs. -/
def AttStep (rc : Recover E σ ε) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) :
    AState σ → Attempt Lab W Ob A → AState σ → Prop
  | .live s, .line ln, .live s' => WStep h M acts view s ln s'
  | .live s, .failed lab, .live s' => SkipAt rc h acts s lab s'
  | .live s, .abort lab ops a, .aborted => Died h M N acts s lab ops a
  | _, _, _ => False

section Exec

variable {rc : Recover E σ ε} {h : Handler E σ ε} {M : Matcher E W} {N : OpName E A}
  {acts : Lab → Prog E σ ε α} {view : σ → Ob}

theorem attStep_live {o o' : AState σ} {att : Attempt Lab W Ob A}
    (hs : AttStep rc h M N acts view o att o') : ∃ s, o = .live s := by
  cases o with
  | live s => exact ⟨s, rfl⟩
  | aborted => cases att <;> cases o' <;> exact hs.elim

/-- An execution with no failed attempt and no partial line is a behaviour of lines. -/
theorem steps_attempts (rc : Recover E σ ε) (N : OpName E A) {s s' : σ}
    {lines : List (Line Lab W Ob)} (hs : Steps (WStep h M acts view) s lines s') :
    Steps (AttStep rc h M N acts view) (.live s) (lines.map .line) (.live s') := by
  induction hs with
  | refl s => exact Steps.refl _
  | step h₁ _ ih =>
    exact Steps.step (s₁ := .live _)
      (show AttStep rc h M N acts view (.live _) (.line _) (.live _) from h₁) ih

/-- **Every run of an action is an attempt, or an error of the model.** A run that ended well
is a line (here with the observation of the state it ended in). A failed run that the harness
goes on after is a failed attempt. A run that failed at an operation is a partial line, also
where the harness would go on. What is left is a run that failed in a step-layer part and that
the harness does not go on after: no attempt, and for a simulating driver a failure of the
model with the same operations and error (`part_fails_sim`). -/
theorem run_classified (rc : Recover E σ ε) (M : Matcher E W) (N : OpName E A) (view : σ → Ob)
    {s : σ} {lab : Lab} {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h (acts lab) s tr o) :
    (∃ r s', o = .ok r s' ∧ AttStep rc h M N acts view (.live s)
        (.line ⟨lab, tr.map M.enc, some (view s')⟩) (.live s')) ∨
      (∃ e t, o = .err e t ∧ rc.keep tr e = true ∧
        AttStep rc h M N acts view (.live s) (.failed lab) (.live (rc.back s t))) ∨
      (∃ e t a, o = .err e t ∧
        AttStep rc h M N acts view (.live s) (.abort lab (tr.map M.enc) (some a)) .aborted) ∨
      (∃ e t, o = .err e t ∧ rc.keep tr e = false ∧ ErrL N h (acts lab) s tr .part e t) := by
  cases o with
  | ok r s' =>
    exact Or.inl ⟨r, s', rfl, tr, r, rfl, hr, by simp [Line.accepts]⟩
  | err e t =>
    obtain ⟨st, hst⟩ := errL_iff (N := N).1 hr
    cases st with
    | op a => exact Or.inr (Or.inr (Or.inl ⟨e, t, a, rfl, tr, t, rfl, Or.inl ⟨e, hst⟩⟩))
    | part =>
      cases hk : rc.keep tr e with
      | true => exact Or.inr (Or.inl ⟨e, t, rfl, hk, tr, e, t, hr, hk, rfl⟩)
      | false => exact Or.inr (Or.inr (Or.inr ⟨e, t, rfl, hk, hst⟩))

/-- **What an execution is.** Its lines, with any number of failed attempts before each line
and after the last; then it stands in a state, or its last attempt is the partial line that
ends its log. -/
theorem attempts_cases {s : σ} {atts : List (Attempt Lab W Ob A)} {o : AState σ}
    (hs : Steps (AttStep rc h M N acts view) (.live s) atts o) :
    ∃ t, HSteps (Reach (Skip rc h acts)) (WStep h M acts view) s (linesOf atts) t ∧
      ((o = .live t ∧ logOf atts = (linesOf atts).map .line) ∨
        (o = .aborted ∧ ∃ lab ops a, Died h M N acts t lab ops a ∧
          logOf atts = (linesOf atts).map .line ++ [.abort lab ops a])) := by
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
        rcases hc with ⟨ho, hlog⟩ | ⟨ho, lab, ops, a, hd, hlog⟩
        · exact Or.inl ⟨ho, congrArg (ALine.line ln :: ·) hlog⟩
        · exact Or.inr ⟨ho, lab, ops, a, hd, congrArg (ALine.line ln :: ·) hlog⟩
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
        cases h₂ with
        | refl _ => exact ⟨s, .done (Reach.refl _), Or.inr ⟨rfl, lab, ops, a, h₁, rfl⟩⟩
        | step h₃ _ =>
          obtain ⟨_, hl⟩ := attStep_live h₃
          cases hl

end Exec

/-! ## The simulation on failed outcomes -/

section Generic

variable {S₁ S₂ : Type}

theorem pre_reach (H : S₁ → S₁ → Prop) : Pre (Reach H) := ⟨Reach.refl, Reach.trans⟩

/-- `gapSim_reach`, for a gap given as a `Pre`. -/
theorem Pre.gapSim_reach {R : S₁ → S₂ → Prop} {H₁ : S₁ → S₁ → Prop} {G₂ : S₂ → S₂ → Prop}
    (hP : Pre G₂) (hG : GapSim R H₁ G₂) : GapSim R (Reach H₁) G₂ :=
  Prog.gapSim_reach hP.refl (fun _ _ _ => hP.trans) hG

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
  rintro w _ v hR ⟨lab, tr, e, t, hr, hk, rfl⟩
  obtain ⟨htr, hk⟩ := Bool.and_eq_true_iff.1 hk
  cases List.isEmpty_iff.1 htr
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

/-! ### Failed attempts after operations returned -/

/-- **The simulation of good outcomes by the gap.** A good outcome of an operation of the
driver, from related states, leaves the driver related to a state the model's gap `G₂`
reaches. It is asked of a driver whose harness goes on, writing nothing, after a run that
failed after operations returned (`Recover.worldOps`): those operations are in no line, so the
model has to match them by hidden steps. With `G₂ := Eq` it says that no operation changes the
state up to `R`. -/
def OSim (R : σ₁ → σ₂ → Prop) (G₂ : σ₂ → σ₂ → Prop) (h₁ : Handler E σ₁ ε) : Prop :=
  ∀ β (c : E β) s₁ s₂ b s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.ok b s₁') → ∃ s₂', G₂ s₂ s₂' ∧ R s₁' s₂'

/-- A run whose step-layer parts keep `I`, whose operations that return keep `I`, and whose
failed operation keeps `I` for the errors in `K`, keeps `I` if it ends well or fails with an
error in `K`. `runL_nil_keeps_on` is the case of no operation returned, where nothing is asked
of the operations that return. -/
theorem runL_keeps_on {h : Handler E σ ε} {I : σ → Prop} {K : ε → Prop}
    (hok : ∀ β (c : E β) s b s', I s → (h β c).Run s (.ok b s') → I s')
    (hop : ∀ β (c : E β) s e s', I s → K e → (h β c).Run s (.err e s') → I s')
    {x : Prog E σ ε α} {s : σ} {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h x s tr o) :
    PartsKeep I x → I s → (∀ e s', o = .err e s' → K e) → I o.state := by
  induction hr with
  | act hx => intro hk hI _; exact hk _ _ hI hx
  | @op _ c s o hc =>
    intro _ hI hK
    cases o with
    | ok b s' => exact hok _ c _ _ _ hI hc
    | err e s' => exact hop _ c _ _ _ hI (hK e s' rfl) hc
  | bindOk _ _ ih₁ ih₂ =>
    intro hk hI hK
    exact ih₂ (hk.2 _) (ih₁ hk.1 hI (fun _ _ he => nomatch he)) hK
  | bindErr _ ih =>
    intro hk hI hK
    exact ih hk.1 hI fun e s' he => hK e s' (by cases he; rfl)
  | loop _ ih =>
    intro hk hI hK
    refine ih ⟨hk _, fun r => ?_⟩ hI hK
    cases r with
    | inl a => exact hk
    | inr b =>
      intro s o hI' ho
      rw [Act.run_pure] at ho
      subst ho
      exact hI'

/-- **From operations to attempts, in a world, for a harness that goes on after operations
returned.** The driver's good outcomes and its failed ones are matched by the gap `G₂` (`OSim`,
`FSim`). Then a failed attempt, wherever the run failed, is matched by `G₂` on the model's
handler state once the workload's state is put back. -/
theorem skip_world_ops {ρ τ₁ τ₂ : Type} {keep : ε → Bool} {R : τ₁ → τ₂ → Prop}
    {G₂ : τ₂ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} (hP : Pre G₂) (ho : OSim R G₂ h₁)
    (hf : FSim keep R G₂ h₁) (acts : Lab → Prog E ρ ε α) :
    GapSim (World R)
      (Skip (Recover.worldOps keep) (Handler.at (Lens.snd ρ τ₁) h₁) fun l => inWorld τ₁ (acts l))
      (World (ρ := ρ) G₂) := by
  rintro w _ v hR ⟨lab, tr, e, t, hr, hk, rfl⟩
  have hI := runL_keeps_on (I := fun w' : ρ × τ₁ => ∃ t₂, G₂ v.2 t₂ ∧ R w'.2 t₂)
    (K := fun e => keep e = true) ?_ ?_ hr
    (partsKeep_inWorld (fun t => ∃ t₂, G₂ v.2 t₂ ∧ R t t₂) (acts lab)) ⟨v.2, hP.refl _, hR.2⟩
    (fun _ _ he => by cases he; exact hk)
  · obtain ⟨t₂, hg, hR'⟩ := hI
    exact ⟨(v.1, t₂), ⟨rfl, hg⟩, hR.1, hR'⟩
  · rintro β c s b s' ⟨t₂, hg, hI⟩ hrun
    obtain ⟨o', ho', he⟩ := (Act.run_zoom (Lens.snd ρ τ₁) (h₁ β c) s _).1 hrun
    cases o' with
    | err _ _ => cases he
    | ok b' t' =>
      cases he
      obtain ⟨t₂', hg', hR'⟩ := ho β c _ _ _ _ hI ho'
      exact ⟨t₂', hP.trans hg hg', hR'⟩
  · rintro β c s e s' ⟨t₂, hg, hI⟩ hKe hrun
    obtain ⟨o', ho', he⟩ := (Act.run_zoom (Lens.snd ρ τ₁) (h₁ β c) s _).1 hrun
    cases o' with
    | ok _ _ => cases he
    | err e' t' =>
      cases he
      obtain ⟨t₂', hg', hR'⟩ := hf β c _ _ _ _ hI hKe ho'
      exact ⟨t₂', hP.trans hg hg', hR'⟩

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

/-- **A log the model explains from no state of the frontier is rejected**, whenever the
validator answers. -/
theorem acheck_rejects {G : σ → σ → Prop} {C : Closer σ G} {n : Nat} {h : Handler E σ ε}
    {M : Matcher E W} {N : OpName E A} {acts : Lab → Prog E σ ε α} {view : σ → Ob}
    {front : List σ} {entries : List (ALine Lab W Ob A)}
    (hne : ∀ s ∈ front, ¬ Explains G h M N acts view s entries)
    {res : AEnd σ} (hver : acheck C n h M N acts view front entries = some res) :
    res.isRejected = true :=
  AEnd.isRejected_iff.2 fun o hh =>
    let ⟨s, hs, hst⟩ := (acheck_exact_gap _ _ res hver o).1 hh
    hne s hs ⟨o, hst⟩

/-- **Never rejected, as a relation** between a state of the driver and a frontier of the
model, the set of states the validator starts from: the model explains the log of every
execution of the driver from some state of the frontier. `step` is one attempt of the driver
(`AttStep`) and `ok s₂ log` says that the model explains `log` from `s₂` (`Explains`). When the
validator answers, this is the driver none of whose logs it rejects
(`safeF_iff_never_rejected`). -/
def SafeF {σ₁ σ₂ : Type} (step : AState σ₁ → Attempt Lab W Ob A → AState σ₁ → Prop)
    (ok : σ₂ → List (ALine Lab W Ob A) → Prop) (s₁ : σ₁) (F : σ₂ → Prop) : Prop :=
  ∀ atts o₁, Steps step (.live s₁) atts o₁ → ∃ s₂, F s₂ ∧ ok s₂ (logOf atts)

/-- The frontier after a line: the states the model reaches from the frontier `F` by a gap and
then the line. It is what the validator keeps after the line. -/
def linePost (G : σ → σ → Prop) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (F : σ → Prop) (ln : Line Lab W Ob) (t : σ) :
    Prop :=
  ∃ s, F s ∧ ∃ u, G s u ∧ WStep h M acts view u ln t

section Driver

variable {σ₁ σ₂ : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
  (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
  {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
  {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
  {rc : Recover E σ₁ ε} {s₁ s₁' : σ₁} {s₂ : σ₂}

include hh ha hv

/-! ### Executions that end in a state -/

/-- **Atomic failures, lines with failed attempts between them.** The plain verdict does not
reject the lines. -/
theorem verdict_skips (hF : GapSim R (Skip rc h₁ acts₁) Eq) (hR : R s₁ s₂)
    {lines : List (Line Lab W Ob)}
    (hs : HSteps (Reach (Skip rc h₁ acts₁)) (WStep h₁ M acts₁ view₁) s₁ lines s₁') {n : Nat}
    {ends : List σ₂} (hver : verdict n h₂ M acts₂ view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ := hsteps_sim hh M ha hv (Pre.eq.gapSim_reach hF) hs s₂ hR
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
    obtain ⟨s₂', hst, hR'⟩ := hsteps_sim hh M ha hv (Pre.eq.gapSim_reach hF) hln s₂ hR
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
line. The partial line is any of the three the harness writes (`Died`), and nothing is assumed
about the failure it records. -/
theorem attempts_sim (hR : R s₁ s₂)
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) :
    ∃ o₂, HSteps (aGap G₂) (AStep h₂ M N acts₂ view₂) (.live s₂) (logOf atts) o₂ ∧
      aGap R o₁ o₂ := by
  obtain ⟨t, hl, hc⟩ := attempts_cases hs
  obtain ⟨t₂, hst, hR'⟩ := hsteps_sim hh M ha hv (hP.gapSim_reach hF) hl s₂ hR
  rcases hc with ⟨rfl, hlog⟩ | ⟨rfl, lab, ops, a, hd, hlog⟩
  · exact ⟨.live t₂, hlog ▸ hsteps_lines hst, hR'⟩
  · exact ⟨.aborted, hlog ▸ hsteps_abort hst (died_sim hh M N ha hR' hd), trivial⟩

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
from it, the run that the partial line records: stopped at the attempted operation, or, with
none, ended well after at least one operation. -/
theorem attempts_abort_accepted (hF : GapSim R (Skip rc h₁ acts₁) Eq)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l)) (hR : R s₁ s₂)
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts .aborted) :
    ∃ (lab : Lab) (ops : List W) (a : Option A),
      logOf atts = (linesOf atts).map .line ++ [.abort lab ops a] ∧
      ∃ n, ∃ t₂ ∈ checkLines n h₂ M acts₂ view₂ [s₂] (linesOf atts),
        match a with
        | some a => ∃ t₂', t₂' ∈ lineEnds n h₂ M (stopP (N.is a) (acts₂ lab)) (fun _ => true) t₂ ops
        | none => ops ≠ [] ∧ ∃ t₂', t₂' ∈ lineEnds n h₂ M (acts₂ lab) (fun _ => true) t₂ ops := by
  obtain ⟨t, hln, ⟨ho, -⟩ | ⟨-, lab, ops, a, hd, hlog⟩⟩ := attempts_cases hs
  · cases ho
  · obtain ⟨t₂, hst, hR'⟩ := hsteps_sim hh M ha hv (Pre.eq.gapSim_reach hF) hln s₂ hR
    have hab := died_sim hh M N ha hR' hd
    refine ⟨lab, ops, a, hlog, ?_⟩
    cases a with
    | some a =>
      obtain ⟨tr, t₂', rfl, hc⟩ := hab
      obtain ⟨n, hn, hn'⟩ := abort_found M N hl hla (hsteps_eq.1 hst) hc
      exact ⟨n, t₂, hn, t₂', hn'⟩
    | none =>
      obtain ⟨hne, tr, r, t₂', rfl, hr⟩ := hab
      obtain ⟨n₁, hn₁⟩ := checkLines_complete M hl hla (hsteps_eq.1 hst)
      obtain ⟨n₂, hn₂⟩ := lineEnds_complete M hl (hla lab) (acc := fun _ => true) hr rfl
      exact ⟨max n₁ n₂,
        t₂, checkLines_mono (Nat.le_max_left n₁ n₂) _ _ _ (fun _ h => h) _
          (hn₁ [s₂] (List.mem_singleton_self _)),
        hne, t₂', lineEnds_mono (Nat.le_max_right n₁ n₂) hn₂⟩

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

/-! ## Never rejected, exactly: the frontier relation

`attempts_sim` concludes from a relation `R` between a state of the driver and a state of the
model. That is sufficient, and it is not proved necessary. The validator does not keep one
state of the model. It keeps a frontier, and over frontiers the condition is exact. -/

section Frontier

variable {σ₁ σ₂ : Type} {rc : Recover E σ₁ ε} {h₁ : Handler E σ₁ ε} {M : Matcher E W}
  {N : OpName E A} {acts₁ : Lab → Prog E σ₁ ε α} {view₁ : σ₁ → Ob} {G₂ : σ₂ → σ₂ → Prop}
  {h₂ : Handler E σ₂ ε} {acts₂ : Lab → Prog E σ₂ ε α} {view₂ : σ₂ → Ob}

/-- **A relation between states of the driver and frontiers of the model that every attempt
keeps.** `live`: the frontier is not empty (some state of it has a gap). `failed`: a failed
attempt the harness goes on after keeps the relation with the same frontier, since nothing was
written. `line`: a line keeps it with the frontier after the line (`linePost`). `abort`: a
partial line the driver writes is one the model accepts from the frontier, after a gap. -/
structure FClosed (rc : Recover E σ₁ ε) (h₁ : Handler E σ₁ ε) (M : Matcher E W) (N : OpName E A)
    (acts₁ : Lab → Prog E σ₁ ε α) (view₁ : σ₁ → Ob) (G₂ : σ₂ → σ₂ → Prop) (h₂ : Handler E σ₂ ε)
    (acts₂ : Lab → Prog E σ₂ ε α) (view₂ : σ₂ → Ob) (Q : σ₁ → (σ₂ → Prop) → Prop) : Prop where
  live : ∀ {s₁ F}, Q s₁ F → ∃ s₂ t, F s₂ ∧ G₂ s₂ t
  failed : ∀ {s₁ s₁' F}, Q s₁ F → Skip rc h₁ acts₁ s₁ s₁' → Q s₁' F
  line : ∀ {s₁ s₁' F ln}, Q s₁ F → WStep h₁ M acts₁ view₁ s₁ ln s₁' →
    Q s₁' (linePost G₂ h₂ M acts₂ view₂ F ln)
  abort : ∀ {s₁ F lab ops a}, Q s₁ F → Died h₁ M N acts₁ s₁ lab ops a →
    ∃ s₂, F s₂ ∧ ∃ u, G₂ s₂ u ∧ Aborts h₂ M N acts₂ u lab ops a

/-- **`SafeF` is such a relation.** In particular a driver that is never rejected stays so
after a failed attempt, for the frontier the validator had before it (`failed`): the condition
on failed attempts, with the model standing still, is necessary in this form. -/
theorem safeF_closed :
    FClosed rc h₁ M N acts₁ view₁ G₂ h₂ acts₂ view₂
      (SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂)) where
  live := fun hsafe => by
    obtain ⟨s₂, hF, o, hst⟩ := hsafe [] _ (Steps.refl _)
    cases hst with
    | done hg =>
      obtain ⟨t, -, hg⟩ := aGap_live hg
      exact ⟨s₂, t, hF, hg⟩
  failed := fun {_ s₁' _} hsafe ⟨lab, hsk⟩ atts o₁ hs =>
    hsafe (.failed lab :: atts) o₁ (Steps.step (s₁ := .live s₁')
      (show AttStep rc h₁ M N acts₁ view₁ (.live _) (.failed lab) (.live s₁') from hsk) hs)
  line := fun {_ s₁' _ ln} hsafe hw atts o₁ hs => by
    obtain ⟨s₂, hF, o, hst⟩ := hsafe (.line ln :: atts) o₁ (Steps.step (s₁ := .live s₁')
      (show AttStep rc h₁ M N acts₁ view₁ (.live _) (.line ln) (.live s₁') from hw) hs)
    cases hst with
    | step h₀ h₁ h₂ =>
      obtain ⟨u, t, rfl, rfl, hw₂⟩ := astep_line h₁
      exact ⟨t, ⟨s₂, hF, u, h₀, hw₂⟩, o, h₂⟩
  abort := fun {_ _ lab ops a} hsafe hd => by
    obtain ⟨s₂, hF, o, hst⟩ := hsafe [.abort lab ops a] .aborted
      (Steps.step (s₁ := .aborted)
        (show AttStep rc h₁ M N acts₁ view₁ (.live _) (.abort lab ops a) .aborted from hd)
        (Steps.refl _))
    cases hst with
    | step h₀ h₁ h₂ =>
      obtain ⟨u, rfl, -, hab⟩ := astep_abort h₁
      exact ⟨s₂, hF, u, h₀, hab⟩

/-- **Every such relation is inside `SafeF`**: `SafeF` is the greatest one. -/
theorem FClosed.safeF {Q : σ₁ → (σ₂ → Prop) → Prop}
    (hQ : FClosed rc h₁ M N acts₁ view₁ G₂ h₂ acts₂ view₂ Q) {s₁ : σ₁} {F : σ₂ → Prop}
    (hq : Q s₁ F) :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁ F := by
  intro atts o₁ hs
  generalize hst : AState.live s₁ = st at hs
  induction hs generalizing s₁ F with
  | refl _ =>
    obtain ⟨s₂, t, hF, hg⟩ := hQ.live hq
    exact ⟨s₂, hF, .live t, .done (show aGap G₂ (.live s₂) (.live t) from hg)⟩
  | @step _ st₁ o att rest hstep hrest ih =>
    subst hst
    cases att with
    | line ln =>
      cases st₁ with
      | aborted => exact hstep.elim
      | live s₁' =>
        obtain ⟨t, ⟨s₂, hF, u, hg, hw⟩, o₂, hst⟩ := ih (hQ.line hq hstep) rfl
        exact ⟨s₂, hF, o₂, .step (t := .live u) (s₁ := .live t)
          (show aGap G₂ (.live s₂) (.live u) from hg)
          (show AStep h₂ M N acts₂ view₂ (.live u) (.line ln) (.live t) from hw) hst⟩
    | failed lab =>
      cases st₁ with
      | aborted => exact hstep.elim
      | live s₁' => exact ih (hQ.failed hq ⟨lab, hstep⟩) rfl
    | abort lab ops a =>
      cases st₁ with
      | live _ => exact hstep.elim
      | aborted =>
        obtain ⟨s₂, hF, u, hg, hab⟩ := hQ.abort hq hstep
        cases hrest with
        | refl _ => exact ⟨s₂, hF, .aborted, hsteps_abort (lines := []) (.done hg) hab⟩
        | step h₃ _ =>
          obtain ⟨_, hl⟩ := attStep_live h₃
          cases hl

/-- **Never rejected, characterised.** The model explains every log of the driver from the
frontier `F` exactly when some relation between states of the driver and frontiers that every
attempt keeps (`FClosed`) relates the driver's state to `F`. -/
theorem safeF_iff {s₁ : σ₁} {F : σ₂ → Prop} :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁ F ↔
      ∃ Q, FClosed rc h₁ M N acts₁ view₁ G₂ h₂ acts₂ view₂ Q ∧ Q s₁ F :=
  ⟨fun h => ⟨_, safeF_closed, h⟩, fun ⟨_, hQ, hq⟩ => hQ.safeF hq⟩

/-- **A simulation is one way to give such a relation**: the frontier holds a state from which
a gap of the model reaches a state related to the driver's. The hypotheses are those of
`attempts_sim`. -/
theorem sim_fclosed {R : σ₁ → σ₂ → Prop} (hh : HSim R h₁ h₂) (M : Matcher E W)
    (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    (N : OpName E A) (hP : Pre G₂) (hF : GapSim R (Skip rc h₁ acts₁) G₂) :
    FClosed rc h₁ M N acts₁ view₁ G₂ h₂ acts₂ view₂
      fun s₁ F => ∃ s₂, F s₂ ∧ ∃ t, G₂ s₂ t ∧ R s₁ t where
  live := fun ⟨s₂, hF₂, _, hg, _⟩ => ⟨s₂, _, hF₂, hg⟩
  failed := fun ⟨s₂, hF₂, _, hg, hR⟩ hsk =>
    let ⟨t', hg', hR'⟩ := hF _ _ _ hR hsk
    ⟨s₂, hF₂, t', hP.trans hg hg', hR'⟩
  line := fun ⟨s₂, hF₂, t, hg, hR⟩ hw =>
    let ⟨t', hw₂, hR'⟩ := wStep_sim hh M ha hv hw hR
    ⟨t', ⟨s₂, hF₂, t, hg, hw₂⟩, t', hP.refl _, hR'⟩
  abort := fun ⟨s₂, hF₂, t, hg, hR⟩ hd => ⟨s₂, hF₂, t, hg, died_sim hh M N ha hR hd⟩

/-- **A simulating driver is safe** for every frontier that holds a state related to its own. -/
theorem sim_safeF {R : σ₁ → σ₂ → Prop} (hh : HSim R h₁ h₂) (M : Matcher E W)
    (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    (N : OpName E A) (hP : Pre G₂) (hF : GapSim R (Skip rc h₁ acts₁) G₂) {s₁ : σ₁} {s₂ : σ₂}
    (hR : R s₁ s₂) {F : σ₂ → Prop} (hF₂ : F s₂) :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁ F :=
  (sim_fclosed hh M ha hv N hP hF).safeF ⟨s₂, hF₂, s₂, hP.refl _, hR⟩

/-! ### The validator -/

variable {s₁ : σ₁} {front : List σ₂}

/-- **No log of a safe driver is rejected**, from the validator's frontier. -/
theorem safeF_not_rejected
    (hsafe : SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁
      (· ∈ front))
    {atts : List (Attempt Lab W Ob A)} {o₁ : AState σ₁}
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) {C : Closer σ₂ G₂} {n : Nat}
    {res : AEnd σ₂} (hver : acheck C n h₂ M N acts₂ view₂ front (logOf atts) = some res) :
    res.isRejected = false := by
  obtain ⟨s₂, hF, o₂, hst⟩ := hsafe _ _ hs
  exact Bool.eq_false_iff.2 fun hrej =>
    AEnd.isRejected_iff.1 hrej o₂ ((acheck_exact_gap _ _ res hver o₂).2 ⟨s₂, hF, hst⟩)

/-- **A driver that is not safe has an execution whose log is rejected**, whenever the
validator answers. -/
theorem unsafe_rejected
    (hns : ¬ SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁
      (· ∈ front)) :
    ∃ atts o₁, Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ ∧
      ∀ (C : Closer σ₂ G₂) (n : Nat) (res : AEnd σ₂),
        acheck C n h₂ M N acts₂ view₂ front (logOf atts) = some res → res.isRejected = true := by
  obtain ⟨atts, hns⟩ := Classical.not_forall.1 hns
  obtain ⟨o₁, hns⟩ := Classical.not_forall.1 hns
  obtain ⟨hs, hne⟩ := Classical.not_imp.1 hns
  exact ⟨atts, o₁, hs, fun _ _ _ hver => acheck_rejects (fun s hs hex => hne ⟨s, hs, hex⟩) hver⟩

/-- **Safe is never rejected, when the validator answers.** If the validator answers on every
log of the driver, the driver is safe for the frontier exactly when no log of an execution is
rejected. With `safeF_iff`: no log is rejected exactly when a relation that every attempt keeps
relates the driver's state to the frontier. -/
theorem safeF_iff_never_rejected
    (hans : ∀ atts o₁, Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ →
      ∃ (C : Closer σ₂ G₂) (n : Nat) (res : AEnd σ₂),
        acheck C n h₂ M N acts₂ view₂ front (logOf atts) = some res) :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁ (· ∈ front) ↔
      ∀ atts o₁, Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ →
        ∀ (C : Closer σ₂ G₂) (n : Nat) (res : AEnd σ₂),
          acheck C n h₂ M N acts₂ view₂ front (logOf atts) = some res →
            res.isRejected = false := by
  refine ⟨fun hsafe _ _ hs _ _ _ hver => safeF_not_rejected hsafe hs hver, fun hall => ?_⟩
  refine Classical.byContradiction fun hns => ?_
  obtain ⟨atts, o₁, hs, hrej⟩ := unsafe_rejected hns
  obtain ⟨C, n, res, hver⟩ := hans atts o₁ hs
  exact absurd (hrej C n res hver) (by rw [hall atts o₁ hs C n res hver]; exact Bool.false_ne_true)

end Frontier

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
    (rc : Recover E σ₁ ε) {s₁ : σ₁} {s₂ s₂' : σ₂} {lines : List (Line Lab W Ob)} (hR : R' s₂ s₁)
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
