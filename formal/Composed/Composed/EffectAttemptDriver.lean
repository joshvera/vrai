import Composed.EffectFailed

/-!
# The driver theorem over attempts

The handlers simulate on good outcomes (`HSim`), the actions simulate, the views agree, and
every failed attempt the harness goes on after is matched by a gap of the model
(`GapSim R Skip G₂`, `EffectFailed.lean`). Then the model explains the log of every execution
(`EffectAttempt.lean`). What is said about the validator depends on the gap:

| gap of the model | about the logs the model explains | about the validator |
|---|---|---|
| `Eq`, atomic failures | `attempts_sim` | `verdict_attempts`, `acheck_attempts` with `Closer.id`, `attempts_accepted`, `attempts_abort_accepted`; in a world `verdict_attempts_world`, `acheck_attempts_world_eq` |
| `ReachK H₂ j`, at most `k` failed attempts in a row, each matched by at most `m` hidden steps, `m * k ≤ j` | `attempts_simK` | `acheck_attemptsK` with `Hd.closerK n j` |
| reflexive and transitive, `Reach H₂` | `attempts_sim` | `hverdict_attempts`, `hattempts_accepted`, `acheck_attempts`: only where the validator answers, which for `Hd.closer` is where the hidden reach is finite |

A statement "when the validator answers" is about a log only if the validator answers on it.
`EffectAnswer.lean` proves that it does, for a model without loops, with `Closer.id` and with
`Hd.closerK`. For hidden steps of finite reach `Hd.closerFin` answers with no bound on the
failed attempts in a row (`attempts_answered_fin`, `EffectHiddenFin.lean`). For a gap of
infinite reach no closer answers (`no_closer_of_infinite`; `appears_no_closer` in
`Examples/NetAttemptHidden.lean`), so there the theorem about the validator is the bounded one,
and `attempts_sim` is a statement about `Explains` only. For a harness that goes on after
operations returned the bounded theorem from the operations is in `EffectAttemptOps.lean`, and
for a model with loops the validator is `acheckF` (`EffectAnswerLoop.lean`).

`verdict_accepts_of_skips` is `verdict_accepts`, the case of a harness that goes on after no
failure. `ends_sim` is the one proof behind `attempts_sim` and `attempts_simK`.
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α : Type} {W : Type} [DecidableEq W] {Lab Ob : Type}
  [DecidableEq Ob] {A : Type} [DecidableEq A]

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
  exact verdict_skips hh M ha hv hF hR (attempts_live hs) hver

/-- **The driver theorem over attempts, failures matched by hidden steps.** Every failed
attempt the harness goes on after is matched by zero or more hidden steps of the model. Then
the verdict with hidden steps between lines does not reject the lines. For at most `k` failed
attempts before each line, each matched by at most `m` hidden steps, the bounded verdict is
`hverdictK_accepts_mul` with the hidden relation `Skip`. -/
theorem hverdict_attempts {Hd : Hidden σ₂} (hH : HiddenSim R (Skip rc h₁ acts₁) Hd.rel)
    (hR : R s₁ s₂) (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts (.live s₁'))
    {n k : Nat} {ends : List σ₂}
    (hver : hverdict Hd n k h₂ M acts₂ view₂ [s₂] (linesOf atts) = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' :=
  hverdict_accepts hh M ha hv hH hR (attempts_live hs) hver

/-- **Accepted with enough fuel**, atomic failures, listed model handlers and actions. -/
theorem attempts_accepted (hF : GapSim R (Skip rc h₁ acts₁) Eq)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l)) (hR : R s₁ s₂)
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts (.live s₁')) :
    ∃ n, ∃ s₂' ∈ checkLines n h₂ M acts₂ view₂ [s₂] (linesOf atts), R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ :=
    hsteps_sim hh M ha hv (Pre.eq.gapSim_reach hF) (attempts_live hs) s₂ hR
  obtain ⟨n, hn⟩ := checkLines_complete M hl hla (hsteps_eq.1 hst)
  exact ⟨n, s₂', hn [s₂] (List.mem_singleton_self _), hR'⟩

/-- **Accepted with enough fuel**, failures matched by hidden steps, a complete `Hidden`. -/
theorem hattempts_accepted {Hd : Hidden σ₂} (hH : HiddenSim R (Skip rc h₁ acts₁) Hd.rel)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l)) (hc : Hd.Complete)
    (hR : R s₁ s₂) (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts (.live s₁')) :
    ∃ n k, ∃ s₂' ∈ hcheckLines Hd n k h₂ M acts₂ view₂ [s₂] (linesOf atts), R s₁' s₂' :=
  hdriver_accepted hh M ha hv hH hl hla hc hR (attempts_live hs)

/-! ### Every execution, a partial line included -/

variable {o₁ : AState σ₁}

/-- The simulation, from what an execution is: lines with gaps `G₁` that the model's gap `G₂`
matches, and the way the execution ends. -/
theorem ends_sim {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂)
    (hR : R s₁ s₂) {t : σ₁} (hl : HSteps G₁ (WStep h₁ M acts₁ view₁) s₁ (linesOf atts) t)
    (hc : Ends h₁ M N acts₁ atts o₁ t) :
    ∃ o₂, HSteps (aGap G₂) (AStep h₂ M N acts₂ view₂) (.live s₂) (logOf atts) o₂ ∧
      aGap R o₁ o₂ := by
  obtain ⟨t₂, hst, hR'⟩ := hsteps_sim hh M ha hv hG hl s₂ hR
  rcases hc with ⟨rfl, hlog⟩ | ⟨rfl, lab, ops, a, hd, hlog⟩
  · exact ⟨.live t₂, hlog ▸ hsteps_lines hst, hR'⟩
  · exact ⟨.aborted, hlog ▸ hsteps_abort hst (died_sim hh M N ha hR' hd), trivial⟩

/-! ### A bounded gap: the form the validator answers

A gap of infinite reach has no closer that answers: `Closer.ok` asks for every state the gap
reaches, in a list. So with failures matched by hidden steps the statement about the validator
is for a bounded gap. An execution with at most `k` failed attempts in a row (`failsLe`), each
matched by at most `m` hidden steps of the model, is explained with at most `m * k` hidden
steps between entries, and `Hd.closerK n (m * k)` is a closer for that gap, which answers
whenever no search gave up (`acheck_answers_closerK`). -/

/-- **The driver theorem over attempts, bounded.** Every failed attempt the harness goes on
after is matched by at most `m` steps of `H₂`. Then the model explains the log of every
execution with at most `k` failed attempts in a row, with at most `j ≥ m * k` steps of `H₂`
between entries, and stands where the driver does. -/
theorem attempts_simK {H₂ : σ₂ → σ₂ → Prop} {m k j : Nat}
    (hF : GapSim R (Skip rc h₁ acts₁) (ReachK H₂ m)) (hj : m * k ≤ j)
    (hk : failsLe k 0 atts = true) (hR : R s₁ s₂)
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) :
    ∃ o₂, HSteps (aGap (ReachK H₂ j)) (AStep h₂ M N acts₂ view₂) (.live s₂) (logOf atts) o₂ ∧
      aGap R o₁ o₂ := by
  obtain ⟨t, hl, hc⟩ := attempts_casesK hs (Nat.zero_le k) hk (ReachK.refl 0 s₁)
  refine ends_sim hh M ha hv N (fun u₁ u₁' u₂ hRu hg => ?_) hR hl hc
  obtain ⟨u₂', hg', hRu'⟩ := reachK_sim_mul hF k u₁ u₁' u₂ hRu hg
  exact ⟨u₂', hg'.mono (fun _ _ h => h) hj, hRu'⟩

/-- **The validator with a bounded closure does not reject the log** of an execution with at
most `k` failed attempts in a row. With `C := Hd.closerK n j` it answers whenever no search
gave up (`acheck_answers_closerK`). -/
theorem acheck_attemptsK {H₂ : σ₂ → σ₂ → Prop} {m k j : Nat}
    (hF : GapSim R (Skip rc h₁ acts₁) (ReachK H₂ m)) (hj : m * k ≤ j)
    (C : Closer σ₂ (ReachK H₂ j)) (hk : failsLe k 0 atts = true) (hR : R s₁ s₂)
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) {n : Nat} {res : AEnd σ₂}
    (hver : acheck C n h₂ M N acts₂ view₂ [s₂] (logOf atts) = some res) :
    ∃ o₂, res.Has o₂ ∧ aGap R o₁ o₂ := by
  obtain ⟨o₂, hst, hR'⟩ := attempts_simK hh M ha hv N hF hj hk hR hs
  exact ⟨o₂, (acheck_exact_gap _ _ res hver o₂).2 ⟨s₂, List.mem_singleton_self _, hst⟩, hR'⟩

/-! ### Any reflexive and transitive gap -/

variable {G₂ : σ₂ → σ₂ → Prop} (hP : Pre G₂) (hF : GapSim R (Skip rc h₁ acts₁) G₂)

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
  exact ends_sim hh M ha hv N (hP.gapSim_reach hF) hR hl hc

/-- **No validator with exact searches rejects the log of any execution**: the one statement
behind `acheck_attempts` (searches with fuel) and `acheckF_attempts` (searches with no fuel).
The searches need be exact only on the frontiers in an invariant `P` that holds the start. When
the validator answers, its answer allows an end that stands where the driver does. -/
theorem acheckBy_attempts {P : σ₂ → Prop} {S : Search σ₂ Lab W Ob A} (C : Closer σ₂ G₂)
    (hS : S.ExactOn P h₂ M N acts₂ view₂) (hI : FrontInv P G₂ h₂ M acts₂ view₂) (hp : P s₂)
    (hR : R s₁ s₂) (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁)
    {res : AEnd σ₂} (hver : acheckBy C S [s₂] (logOf atts) = some res) :
    ∃ o₂, res.Has o₂ ∧ aGap R o₁ o₂ := by
  obtain ⟨o₂, hst, hR'⟩ := attempts_sim hh M ha hv N hP hF hR hs
  exact ⟨o₂, (acheckBy_exactOn hS hI _ _ res (fun _ h => List.mem_singleton.1 h ▸ hp) hver o₂).2
    ⟨s₂, List.mem_singleton_self _, hst⟩, hR'⟩

/-- **The validator does not reject the log of any execution.** When it answers, its answer
allows an end that stands where the driver does. With `Closer.id` there are no hidden steps and
the failures are atomic, and the validator answers whenever no search gave up. With
`Hd.closer n k` the failures are matched by hidden steps, and the validator answers only where
the hidden reach is finite; where it is not, no closer answers and the statement to use is
`acheck_attemptsK`. The case of `acheckBy_attempts` for the searches with fuel. -/
theorem acheck_attempts (C : Closer σ₂ G₂) (hR : R s₁ s₂)
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) {n : Nat} {res : AEnd σ₂}
    (hver : acheck C n h₂ M N acts₂ view₂ [s₂] (logOf atts) = some res) :
    ∃ o₂, res.Has o₂ ∧ aGap R o₁ o₂ :=
  acheckBy_attempts hh M ha hv N hP hF C (Search.fuel_exact.on _) FrontInv.top trivial hR hs hver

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

/-- **The driver theorem over attempts in a world, with a partial line**: atomic failures and
`Closer.id`. With failures matched by a gap of the model the statement in a world is
`attempts_sim` with `skip_world`, about the logs the model explains; about the validator it is
`acheck_attemptsK`, for a bounded gap. -/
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

end Prog

end Composed
