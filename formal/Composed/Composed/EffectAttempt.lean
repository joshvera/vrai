import Composed.EffectAbort

/-!
# Attempts: the driver's execution, failed runs included

`Steps (WStep h₁ ..)` chains the good runs of a driver. A harness also makes runs that fail, and
a failed run can change the driver's state. The driver theorem over `Steps` says nothing about
the lines written after such a run (`leaky` in `Examples/NetAttemptHidden.lean`: `HSim`, a send
that times out after it sent, and the next line is rejected). This file defines the executions
the driver theorem over attempts is about. The theory is in nine files:

| file | content |
|---|---|
| `EffectAttempt.lean` (this file) | attempts and executions; what an execution is |
| `EffectFailed.lean` | the simulation on failed outcomes (`FSim`, `OSim`), from operations to attempts in a world |
| `EffectAttemptDriver.lean` | the driver theorem over attempts, and its statements about the validator |
| `EffectAnswer.lean` | when the validator answers |
| `EffectFrontier.lean` | never rejected, exactly: `SafeF`, `FClosed` |
| `EffectAdequacy.lean` | coverage excludes the driver that does nothing |
| `EffectAttemptOps.lean` | failed attempts after operations returned: the bounded validator theorem, from the operations |
| `EffectHiddenFin.lean` | hidden steps of finite reach: the closer answers exactly, with no bound |
| `EffectAnswerLoop.lean` | models with loops: the validator with no fuel answers |

* An `Attempt` is one run of an action by the harness, by what it wrote: a good run and its
  line; a failed run after which the harness goes on and writes nothing (`failed`); a run the
  harness did not complete, written as a partial line, which ends the log (`abort`). The
  partial line has the three causes of the log format (`Died`): the run failed at an operation,
  was stopped before one, or ended well and the harness died before it wrote the line.
  `Recover` is the harness's policy for a failed run: whether it goes on, given the operations
  that returned and the error (`keep`), and the state it goes on from (`back`).
  `Recover.worldOn on keep` is the policy of a world, by the operations that returned (`on`):
  `Recover.world` goes on when none did, `Recover.worldOps` wherever the run failed. `AttStep`
  is one attempt and `Steps (AttStep ..)` an execution; `logOf` is the log it wrote.
* **Every run of an action is an attempt, or an error of the model**, by the policy
  (`run_classified`): a good run is a line; a failed run the harness goes on after is a failed
  attempt; one it does not go on after is a partial line if it failed at an operation, and
  otherwise a failure in a step-layer part, which is an error of the model.
* **A failed attempt is a hidden step of the driver** (`Skip`). An execution is lines with any
  number of failed attempts before each and after the last, then possibly a partial line
  (`attempts_cases`, `Ends`), so every driver theorem with a gap applies with the gap
  `Reach Skip`. With at most `k` failed attempts in a row (`failsLe`) the gap is `ReachK Skip k`
  (`attempts_casesK`, of which `attempts_cases` is the case `k := atts.length`). An execution
  that ends in a state is its lines (`attempts_live`).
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

/-- The harness of a world that goes on after a failure with an error in `keep`, when the
operations that returned before it are in `on`: it puts the workload's state back and keeps
the handler's, which it cannot put back. It writes nothing for the operations that returned. -/
def Recover.worldOn {ρ τ : Type} (on : List (Event E) → Bool) (keep : ε → Bool) :
    Recover E (ρ × τ) ε :=
  ⟨fun tr e => on tr && keep e, fun w t => (w.1, t.2)⟩

/-- The harness that goes on only when no operation returned. -/
abbrev Recover.world {ρ τ : Type} (keep : ε → Bool) : Recover E (ρ × τ) ε :=
  Recover.worldOn List.isEmpty keep

/-- The harness that goes on wherever the run failed, also after operations returned. -/
abbrev Recover.worldOps {ρ τ : Type} (keep : ε → Bool) : Recover E (ρ × τ) ε :=
  Recover.worldOn (fun _ => true) keep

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

/-- **Every run of an action is an attempt, or an error of the model**, by the harness's
policy. A run that ended well is a line (here with the observation of the state it ended in).
A failed run that the harness goes on after (`rc.keep tr e = true`) is a failed attempt,
wherever it failed. A failed run that the harness does not go on after is a partial line if it
failed at an operation. What is left is a run that failed in a step-layer part and that the
harness does not go on after: no attempt, and for a simulating driver a failure of the model
with the same operations and error (`part_fails_sim`). -/
theorem run_classified (rc : Recover E σ ε) (M : Matcher E W) (N : OpName E A) (view : σ → Ob)
    {s : σ} {lab : Lab} {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h (acts lab) s tr o) :
    (∃ r s', o = .ok r s' ∧ AttStep rc h M N acts view (.live s)
        (.line ⟨lab, tr.map M.enc, some (view s')⟩) (.live s')) ∨
      (∃ e t, o = .err e t ∧ rc.keep tr e = true ∧
        AttStep rc h M N acts view (.live s) (.failed lab) (.live (rc.back s t))) ∨
      (∃ e t a, o = .err e t ∧ rc.keep tr e = false ∧
        AttStep rc h M N acts view (.live s) (.abort lab (tr.map M.enc) (some a)) .aborted) ∨
      (∃ e t, o = .err e t ∧ rc.keep tr e = false ∧ ErrL N h (acts lab) s tr .part e t) := by
  cases o with
  | ok r s' =>
    exact Or.inl ⟨r, s', rfl, tr, r, rfl, hr, by simp [Line.accepts]⟩
  | err e t =>
    cases hk : rc.keep tr e with
    | true => exact Or.inr (Or.inl ⟨e, t, rfl, hk, tr, e, t, hr, hk, rfl⟩)
    | false =>
      obtain ⟨st, hst⟩ := errL_iff (N := N).1 hr
      cases st with
      | op a => exact Or.inr (Or.inr (Or.inl ⟨e, t, a, rfl, hk, tr, t, rfl, Or.inl ⟨e, hst⟩⟩))
      | part => exact Or.inr (Or.inr (Or.inr ⟨e, t, rfl, hk, hst⟩))

/-! ## What an execution is -/

/-- At most `k` failed attempts before each entry of the log and after the last, with `c` of
them already made before the first of `atts`. -/
def failsLe (k : Nat) : Nat → List (Attempt Lab W Ob A) → Bool
  | _, [] => true
  | c, .failed _ :: rest => decide (c < k) && failsLe k (c + 1) rest
  | _, .line _ :: rest => failsLe k 0 rest
  | _, .abort _ _ _ :: rest => failsLe k 0 rest

/-- Every execution meets the bound of its length. -/
theorem failsLe_length {k : Nat} : ∀ (atts : List (Attempt Lab W Ob A)) (c : Nat),
    c + atts.length ≤ k → failsLe k c atts = true
  | [], _, _ => rfl
  | .failed _ :: rest, c, h => by
    simp only [List.length_cons] at h
    simp only [failsLe, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, failsLe_length rest (c + 1) (by omega)⟩
  | .line _ :: rest, _, h => by
    simp only [List.length_cons] at h
    exact failsLe_length rest 0 (by omega)
  | .abort _ _ _ :: rest, _, h => by
    simp only [List.length_cons] at h
    exact failsLe_length rest 0 (by omega)

/-- How an execution ends, from the state `t` its lines and failed attempts lead to: it stands
in `t` and its log is its lines, or its last attempt is a partial line written from `t`, which
ends its log. -/
def Ends (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A) (acts : Lab → Prog E σ ε α)
    (atts : List (Attempt Lab W Ob A)) (o : AState σ) (t : σ) : Prop :=
  (o = .live t ∧ logOf atts = (linesOf atts).map .line) ∨
    (o = .aborted ∧ ∃ lab ops a, Died h M N acts t lab ops a ∧
      logOf atts = (linesOf atts).map .line ++ [.abort lab ops a])

theorem Ends.live {atts : List (Attempt Lab W Ob A)} {s' t : σ}
    (he : Ends h M N acts atts (.live s') t) : s' = t := by
  rcases he with ⟨ho, -⟩ | ⟨ho, -⟩ <;> cases ho
  rfl

/-- **What an execution is, with at most `k` failed attempts in a row.** Its lines, with at
most `k` failed attempts before each line and after the last; then it stands in a state, or its
last attempt is the partial line that ends its log. `c` failed attempts were made from `s₀`
before the execution. -/
theorem attempts_casesK {k : Nat} {s : σ} {atts : List (Attempt Lab W Ob A)} {o : AState σ}
    (hs : Steps (AttStep rc h M N acts view) (.live s) atts o) :
    ∀ {c : Nat} {s₀ : σ}, c ≤ k → failsLe k c atts = true → ReachK (Skip rc h acts) c s₀ s →
      ∃ t, HSteps (ReachK (Skip rc h acts) k) (WStep h M acts view) s₀ (linesOf atts) t ∧
        Ends h M N acts atts o t := by
  generalize hst : AState.live s = st at hs
  induction hs generalizing s with
  | refl _ =>
    subst hst
    intro c s₀ hc _ h₀
    exact ⟨s, .done (h₀.mono (fun _ _ h => h) hc), Or.inl ⟨rfl, rfl⟩⟩
  | @step _ st₁ o att rest h₁ h₂ ih =>
    subst hst
    intro c s₀ hc hk h₀
    cases att with
    | line ln =>
      cases st₁ with
      | aborted => exact h₁.elim
      | live s₁ =>
        obtain ⟨t, hl, he⟩ := ih rfl (Nat.zero_le k) hk (ReachK.refl 0 s₁)
        refine ⟨t, .step (h₀.mono (fun _ _ h => h) hc) h₁ hl, ?_⟩
        rcases he with ⟨ho, hlog⟩ | ⟨ho, lab, ops, a, hd, hlog⟩
        · exact Or.inl ⟨ho, congrArg (ALine.line ln :: ·) hlog⟩
        · exact Or.inr ⟨ho, lab, ops, a, hd, congrArg (ALine.line ln :: ·) hlog⟩
    | failed lab =>
      cases st₁ with
      | aborted => exact h₁.elim
      | live s₁ =>
        have hk' : c < k ∧ failsLe k (c + 1) rest = true := by
          simpa only [failsLe, Bool.and_eq_true, decide_eq_true_eq] using hk
        exact ih rfl hk'.1 hk'.2 (h₀.trans (ReachK.step ⟨lab, h₁⟩ (ReachK.refl 0 _)))
    | abort lab ops a =>
      cases st₁ with
      | live s₁ => exact h₁.elim
      | aborted =>
        cases h₂ with
        | refl _ =>
          exact ⟨s, .done (h₀.mono (fun _ _ h => h) hc), Or.inr ⟨rfl, lab, ops, a, h₁, rfl⟩⟩
        | step h₃ _ =>
          obtain ⟨_, hl⟩ := attStep_live h₃
          cases hl

/-- **What an execution is.** Its lines, with any number of failed attempts before each line
and after the last; then it stands in a state, or its last attempt is the partial line that
ends its log. -/
theorem attempts_cases {s : σ} {atts : List (Attempt Lab W Ob A)} {o : AState σ}
    (hs : Steps (AttStep rc h M N acts view) (.live s) atts o) :
    ∃ t, HSteps (Reach (Skip rc h acts)) (WStep h M acts view) s (linesOf atts) t ∧
      Ends h M N acts atts o t :=
  let ⟨t, hl, he⟩ := attempts_casesK (k := atts.length) hs (Nat.zero_le _)
    (failsLe_length atts 0 (by omega)) (ReachK.refl 0 s)
  ⟨t, hl.mono (fun _ _ h => h.reach) (fun _ _ _ h => h), he⟩

/-- An execution that ends in a state: its lines lead there, with failed attempts between
them. -/
theorem attempts_live {s s' : σ} {atts : List (Attempt Lab W Ob A)}
    (hs : Steps (AttStep rc h M N acts view) (.live s) atts (.live s')) :
    HSteps (Reach (Skip rc h acts)) (WStep h M acts view) s (linesOf atts) s' :=
  let ⟨_, hl, he⟩ := attempts_cases hs
  he.live ▸ hl

end Exec

end Prog

end Composed
