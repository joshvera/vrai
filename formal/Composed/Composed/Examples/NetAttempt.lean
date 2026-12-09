import Composed.EffectFrontier
import Composed.EffectAdequacy
import Composed.Examples.NetCommit

/-!
# Example: attempts of network drivers

`EffectAttempt.lean` and the files after it state the driver theorem over every attempt of the
harness. Here its hypotheses are met by the drivers of `NetEffect.lean` and `NetCommit.lean`.
Drivers whose failures are not atomic are in `NetAttemptHidden.lean`.

* `fifo`, `flakyFifo`, `totalFifo` and `countFifo` meet `FSim` in its atomic form (`fifo_fsim`,
  `flakyFifo_fsim`, `totalFifo_fsim`, `countFifo_fsim`), so no log of any execution of theirs
  under `retry` is rejected (`bag_attempts` and its instances). `flaky_execution` is one with a
  failed attempt.
* **The validator answers.** The bag model is searchable (`bag_searchable`), so the validator
  with no hidden steps answers on every log, with any fuel. For every network driver and every
  harness, safe is: every log is answered and not rejected (`bag_safeF_iff`, no hypothesis
  left). `totalFifo_never_rejected` is the instance for a driver that simulates the bag.
* The three causes of a partial line, as last attempts of `sendRecv` under the flaky driver:
  `stranded_execution` (failed at an operation), `cancelled_execution` (stopped before it),
  `ended_execution` (ended, the line not written); none is rejected (`flaky_partial_lines`).
* Coverage: the null driver meets the same hypotheses and covers nothing
  (`null_not_covers_bag`). `totalFifo` covers the FIFO model (`totalFifo_covers_fifo`) and
  writes exactly its logs of lines (`totalFifo_logs`). `fifo` does not cover the bag
  (`fifo_not_covers_bag`): the driver theorem for it says nothing about the bag's other
  behaviours.
-/

namespace Composed.Examples.NetEffect

open Composed.Prog

/-- The harness that goes on after every failed attempt, with the workload's state put back. -/
abbrev retry (τ : Type) : Recover Net (St × τ) Unit := Recover.world fun _ => true

/-- The harness that ends the log at every failure. -/
abbrev halt (τ : Type) : Recover Net (St × τ) Unit := Recover.world fun _ => false

/-- One attempt of a network driver with state `τ`. -/
abbrev netAttempt {τ : Type} (rc : Recover Net (St × τ) Unit) (h : Handler Net τ Unit) :
    AState (St × τ) → Attempt Lab Wire St NetOp → AState (St × τ) → Prop :=
  AttStep rc (Handler.at (Lens.snd St τ) h) wireM netN (dacts τ) (·.1)

/-! ## Drivers that meet the simulation on failed outcomes -/

/-- **No log of a network driver that simulates the bag, failed outcomes included, is
rejected**, under the harness that goes on after the errors in `keep`. -/
theorem bag_attempts {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) {keep : Unit → Bool} (hf : FSim keep R Eq h) {w : St × τ} {v : World}
    (hR : Prog.World R w v) {atts : List (Attempt Lab Wire St NetOp)} {o₁ : AState (St × τ)}
    (hs : Steps (netAttempt (Recover.world keep) h) (.live w) atts o₁) {n : Nat}
    {res : AEnd World}
    (hv : acheck Closer.id n (Handler.at net bag) wireM netN wacts view [v] (logOf atts) =
      some res) : ∃ o₂, res.Has o₂ ∧ aGap (Prog.World R) o₁ o₂ :=
  acheck_attempts_world_eq hh wireM netN acts id hf hR hs hv

theorem fifo_no_err {β : Type} {c : Net β} {n n' : List Nat} {e : Unit} :
    ¬ (fifo β c).Run n (.err e n') := by
  intro ho
  cases c with
  | send d => simp [fifo, Act.run_bind, Act.modify, Act.run_det, Act.run_pure] at ho
  | pending => simp [fifo, Act.run_bind, Act.run_get, Act.run_pure] at ho
  | recv =>
    simp only [fifo, Act.run_get_bind] at ho
    split at ho
    · simp [Act.run_pick, Dom.Mem] at ho
    · simp [Act.run_bind, Act.run_set, Act.run_pure] at ho

/-- The FIFO driver has no failed outcome. -/
theorem fifo_fsim (keep : Unit → Bool) : FSim keep Eq Eq fifo :=
  fun _ _ _ _ _ _ _ _ ho => (fifo_no_err ho).elim

/-- The flaky FIFO's failures change nothing. -/
theorem flakyFifo_fsim (keep : Unit → Bool) : FSim keep Eq Eq flakyFifo :=
  fsim_atomic flakyFifo_fail_keeps keep

/-- `totalFifo` fails a `recv` only when nothing is in flight, and changes nothing. -/
theorem totalFifo_fsim (keep : Unit → Bool) : FSim keep Eq Eq totalFifo := by
  refine fsim_atomic (fun β c t₁ t₂ e t₁' hR ho => ?_) keep
  subst hR
  cases c with
  | send d => exact (fifo_no_err (c := Net.send d) ho).elim
  | pending => exact (fifo_no_err (c := Net.pending) ho).elim
  | recv =>
    simp only [totalFifo, Act.run_get_bind] at ho
    split at ho
    · simpa [Act.run_fail] using ho
    · simp [Act.run_bind, Act.run_set, Act.run_pure] at ho

/-- The counting FIFO has no failed outcome. -/
theorem countFifo_fsim (keep : Unit → Bool) :
    FSim keep (fun (s : Nat × List Nat) (n : List Nat) => s.2 = n) Eq countFifo := by
  have key : ∀ {β : Type} (c : Net β) (s s' : Nat × List Nat) (e : Unit),
      ¬ (Act.zoom (Lens.snd Nat (List Nat)) (fifo _ c)).Run s (.err e s') := by
    intro β c s s' e ho
    obtain ⟨o, ho', he⟩ := (Act.run_zoom _ _ _ _).1 ho
    cases o with
    | ok _ _ => cases he
    | err _ _ => exact fifo_no_err ho'
  intro β c s₁ s₂ e s₁' _ _ ho
  cases c with
  | send d => exact (key _ _ _ _ ho).elim
  | pending => exact (key _ _ _ _ ho).elim
  | recv =>
    rcases Act.run_bind.1 ho with ⟨d, s₁, h₁, h₂⟩ | ⟨e, s₁, h₁, he⟩
    · simp [Act.run_bind, Act.modify, Act.run_det, Act.run_pure] at h₂
    · exact (key _ _ _ _ h₁).elim

/-- No log of the flaky FIFO is rejected, whichever of its failures the harness goes on
after. -/
example {keep : Unit → Bool} {w : World} {atts : List (Attempt Lab Wire St NetOp)}
    {o₁ : AState World} (hs : Steps (netAttempt (Recover.world keep) flakyFifo) (.live w) atts o₁)
    {n : Nat} {res : AEnd World}
    (hv : acheck Closer.id n (Handler.at net bag) wireM netN wacts view [w] (logOf atts) =
      some res) : ∃ o₂, res.Has o₂ ∧ aGap (Prog.World Eq) o₁ o₂ :=
  bag_attempts flakyFifo_hsim (flakyFifo_fsim keep) ⟨rfl, rfl⟩ hs hv

/-- Nor of the FIFO, of `totalFifo`, or of the counting FIFO from related worlds. -/
example {w : World} {atts : List (Attempt Lab Wire St NetOp)} {o₁ : AState World}
    (hs : Steps (netAttempt (retry _) fifo) (.live w) atts o₁) {n : Nat} {res : AEnd World}
    (hv : acheck Closer.id n (Handler.at net bag) wireM netN wacts view [w] (logOf atts) =
      some res) : ∃ o₂, res.Has o₂ ∧ aGap (Prog.World Eq) o₁ o₂ :=
  bag_attempts (hsim_of_within fifo_within_bag) (fifo_fsim _) ⟨rfl, rfl⟩ hs hv

example {w : World} {atts : List (Attempt Lab Wire St NetOp)} {o₁ : AState World}
    (hs : Steps (netAttempt (retry _) totalFifo) (.live w) atts o₁) {n : Nat} {res : AEnd World}
    (hv : acheck Closer.id n (Handler.at net bag) wireM netN wacts view [w] (logOf atts) =
      some res) : ∃ o₂, res.Has o₂ ∧ aGap (Prog.World Eq) o₁ o₂ :=
  bag_attempts totalFifo_hsim (totalFifo_fsim _) ⟨rfl, rfl⟩ hs hv

example {w : St × (Nat × List Nat)} {v : World} (hR : Prog.World (fun s n => s.2 = n) w v)
    {atts : List (Attempt Lab Wire St NetOp)} {o₁ : AState (St × (Nat × List Nat))}
    (hs : Steps (netAttempt (retry _) countFifo) (.live w) atts o₁) {n : Nat} {res : AEnd World}
    (hv : acheck Closer.id n (Handler.at net bag) wireM netN wacts view [v] (logOf atts) =
      some res) : ∃ o₂, res.Has o₂ ∧ aGap (Prog.World fun s n => s.2 = n) o₁ o₂ :=
  bag_attempts countFifo_hsim (countFifo_fsim _) hR hs hv

/-- **An execution with a failed attempt**: the flaky driver's `deliver` fails at its receive,
the harness goes on, and the retry writes the line. -/
theorem flaky_execution (tok : St) :
    Steps (netAttempt (retry _) flakyFifo) (.live (tok, [1]))
      [.failed .deliver, .line ⟨.deliver, [.got 1], none⟩] (.live (⟨some 1⟩, [])) :=
  Steps.step (s₁ := .live (tok, [1]))
    (show netAttempt (retry _) flakyFifo (.live (tok, [1])) (.failed .deliver)
        (.live (tok, [1])) from ⟨[], (), (tok, [1]), failed_first_op tok, rfl, rfl⟩)
    (Steps.step (s₁ := .live (⟨some 1⟩, []))
      (show netAttempt (retry _) flakyFifo (.live (tok, [1]))
        (.line ⟨.deliver, [.got 1], none⟩) (.live (⟨some 1⟩, [])) from retry_line tok)
      (Steps.refl _))

/-- Its lines are accepted, from the attempts and not from the good runs alone
(`log_continues`). -/
theorem flaky_execution_accepted (tok : St) :
    ∃ n, ((⟨some 1⟩, []) : World) ∈
      checkLines n (Handler.at net bag) wireM wacts view [(tok, [1])]
        [⟨.deliver, [.got 1], none⟩] := by
  obtain ⟨n, v', hv', hR⟩ := attempts_accepted (hsim_world flakyFifo_hsim) wireM
    (fun l => psim_world Eq (acts l)) (fun _ _ hR => hR.1) netN
    (skip_world_eq (flakyFifo_fsim _) acts) bag_listed wacts_listed
    (s₂ := (tok, [1])) ⟨rfl, rfl⟩ (flaky_execution tok)
  exact ⟨n, (Prod.ext hR.1 hR.2 : ((⟨some 1⟩, []) : World) = v') ▸ hv'⟩

/-! ## The validator answers, and safe is never rejected

The bag model in the world has listed handlers and actions without loops, so the validator
answers on every log, with any fuel (`acheck_answers_id`). The statements above of the form
"when the validator answers, it does not reject" are therefore about every log. -/

/-- The bag model is one the validator searches without giving up. -/
theorem bag_searchable : Searchable (Handler.at net bag) wacts where
  handlerListed := bag_listed
  handlerNoLoop := fun β c => Act.noLoop_zoom _ _ (bag_noLoop β c)
  actsListed := wacts_listed
  actsNoLoop := fun l => by
    refine noLoop_lift _ _ ?_
    cases l <;> simp [acts, pass, deliver, Prog.NoLoop, Act.NoLoop, Act.get, Act.set, Act.pure,
      Act.assume, Act.pick, Act.det]
    intro _ r
    rcases r with _ | ⟨⟨⟩⟩ <;> simp [Prog.NoLoop, Act.NoLoop]

/-- **Safe is never rejected, for every network driver against the bag**, under every harness:
the model explains every log of the driver from the frontier exactly when the validator, with
any fuel, answers on every log of the driver and does not reject it. No hypothesis that the
validator answers is left. `totalFifo_never_rejected` is a driver for which both sides hold,
and `leaky_some_log_rejected` one for which both fail. -/
theorem bag_safeF_iff {τ : Type} (rc : Recover Net (St × τ) Unit) (h : Handler Net τ Unit)
    (w : St × τ) (front : List World) :
    SafeF (netAttempt rc h) (Explains Eq (Handler.at net bag) wireM netN wacts view) w
        (· ∈ front) ↔
      ∀ atts o₁, Steps (netAttempt rc h) (.live w) atts o₁ →
        ∀ n, ∃ res, acheck Closer.id n (Handler.at net bag) wireM netN wacts view front
          (logOf atts) = some res ∧ res.isRejected = false :=
  safeF_iff_never_rejected_id bag_searchable

/-- **Every log of `totalFifo` under `retry` is answered and not rejected**, with any fuel:
the instance of `bag_safeF_iff` for a driver that simulates the bag, failed outcomes
included. -/
theorem totalFifo_never_rejected (w : World) {atts : List (Attempt Lab Wire St NetOp)}
    {o₁ : AState World} (hs : Steps (netAttempt (retry _) totalFifo) (.live w) atts o₁)
    (n : Nat) :
    ∃ res, acheck Closer.id n (Handler.at net bag) wireM netN wacts view [w] (logOf atts) =
      some res ∧ res.isRejected = false :=
  (bag_safeF_iff (retry _) totalFifo w [w]).1
    (sim_safeF (hsim_world totalFifo_hsim) wireM (fun l => psim_world Eq (acts l))
      (fun _ _ hR => hR.1) netN Pre.eq (skip_world_eq (totalFifo_fsim _) acts) ⟨rfl, rfl⟩
      (List.mem_singleton_self _)) atts o₁ hs n

/-! ## Partial lines: the three causes

A partial line is the last attempt of an execution whichever way the harness came to write
it. -/

/-- One attempt at `sendRecv` by the flaky driver. -/
abbrev srAttempt (rc : Recover Net World Unit) :
    AState World → Attempt Unit Wire St NetOp → AState World → Prop :=
  AttStep rc (Handler.at net flakyFifo) wireM netN srActs view

/-- The run failed at its receive, after the send returned. -/
theorem stranded_execution (tok : St) :
    Steps (srAttempt (halt _)) (.live (tok, [])) [.abort () [.sent 1] (some .recv)] .aborted :=
  Steps.step (s₁ := .aborted)
    (show srAttempt (halt _) (.live (tok, [])) (.abort () [.sent 1] (some .recv)) .aborted from
      ⟨_, (tok, [1]), rfl, Or.inl ⟨(), stranded_site tok⟩⟩) (Steps.refl _)

/-- The run was stopped before its receive: a cancellation. The entry is the same. -/
theorem cancelled_execution (tok : St) :
    Steps (srAttempt (halt _)) (.live (tok, [])) [.abort () [.sent 1] (some .recv)] .aborted :=
  Steps.step (s₁ := .aborted)
    (show srAttempt (halt _) (.live (tok, [])) (.abort () [.sent 1] (some .recv)) .aborted from
      ⟨_, (tok, [1]), rfl, Or.inr (RunL.bindOk (runL_cut_some (flaky_send tok))
        (runL_then_ret (runL_cut_op Net.recv rfl _) rfl))⟩) (Steps.refl _)

/-- The run ended well and the harness died before it wrote the line. -/
theorem ended_execution :
    Steps (srAttempt (halt _)) (.live (⟨none⟩, [])) [.abort () [.sent 1, .got 1] none]
      .aborted := by
  have hw : WStep (Handler.at net flakyFifo) wireM srActs view (⟨none⟩, [])
      ⟨(), [.sent 1, .got 1], none⟩ (⟨some 1⟩, []) :=
    step_of_lineEnds (n := 0) (by decide +kernel)
  exact Steps.step (s₁ := .aborted)
    (show srAttempt (halt _) (.live (⟨none⟩, [])) (.abort () [.sent 1, .got 1] none) .aborted
      from died_of_line netN hw (by simp)) (Steps.refl _)

/-- **None of the three is rejected**: the driver theorem over attempts covers them in one
statement. -/
theorem flaky_partial_lines {rc : Recover Net World Unit}
    (hF : GapSim (Prog.World Eq) (Skip rc (Handler.at net flakyFifo) srActs) Eq) {w : World}
    {atts : List (Attempt Unit Wire St NetOp)} {o₁ : AState World}
    (hs : Steps (srAttempt rc) (.live w) atts o₁) {n : Nat} {res : AEnd World}
    (hv : acheck Closer.id n (Handler.at net bag) wireM netN srActs view [w] (logOf atts) =
      some res) : res.isRejected = false :=
  attempts_not_rejected (hsim_world flakyFifo_hsim) wireM (fun _ => psim_world Eq sendRecv)
    (fun _ _ hR => hR.1) netN Pre.eq hF Closer.id ⟨rfl, rfl⟩ hs hv

/-! ## Coverage -/

/-- The null driver meets `HSim` and `FSim` against the bag (`null_hsim`, `null_fsim`) and
covers nothing of it. -/
theorem null_not_covers_bag : ¬ Covers (Handler.null ()) bag :=
  null_not_covers () (c := Net.send 1) (s := []) (b := .ok ()) (s' := [1])
    (by simp [bag, Act.run_bind, Act.modify, Act.run_det, Act.run_pure])

theorem totalFifo_good_iff {β : Type} (c : Net β) (n n' : List Nat) (b : β) :
    (totalFifo β c).Run n (.ok b n') ↔ (fifo β c).Run n (.ok b n') := by
  cases c with
  | send d => exact Iff.rfl
  | pending => exact Iff.rfl
  | recv =>
    cases n with
    | nil => simp [totalFifo, fifo, Act.run_get_bind, Act.run_fail, Act.run_pick, Dom.Mem]
    | cons d rest => simp [totalFifo, fifo, Act.run_get_bind]

/-- `totalFifo` keeps every good outcome of the FIFO model. -/
theorem totalFifo_covers_fifo : Covers totalFifo fifo :=
  fun _ c n b n' ho => (totalFifo_good_iff c n n' b).2 ho

/-- **With coverage, the driver's logs of lines are the model's**: `totalFifo` writes exactly
the logs of lines of the FIFO model. -/
theorem totalFifo_logs (w : World) (lines : List (Line Lab Wire St)) :
    (∃ w', Steps (WStep (Handler.at net totalFifo) wireM wacts view) w lines w') ↔
      ∃ w', Steps (WStep (Handler.at net fifo) wireM wacts view) w lines w' :=
  line_logs_agree
    (hsim_world fun _ c n _ b n' hR ho => hR ▸ ⟨n', (totalFifo_good_iff c n n' b).1 ho, rfl⟩)
    (hsim_world ((covers_iff_hsim _ _).1 totalFifo_covers_fifo)) wireM
    (fun l => psim_world Eq (acts l)) (fun l => psim_world Eq (acts l)) (fun _ _ hR => hR.1)
    (fun _ _ hR => hR.1) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ lines

end Composed.Examples.NetEffect
