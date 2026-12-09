import Composed.EffectAttempt
import Composed.Examples.NetCommit

/-!
# Example: failed attempts of network drivers

`EffectAttempt.lean` states the driver theorem over every attempt of the harness. Here its
hypotheses are met by the drivers of `NetEffect.lean` and `NetCommit.lean`, and fail for a
driver that the theorem over good runs admitted.

* `leaky` simulates the bag on good outcomes (`leaky_hsim`), and its `send` can time out after
  the message went out (`leaky_send_fails_dirty`). A harness that goes on after that failure
  (`retry`) has an execution, a failed `pass` and then an honest `deliver`
  (`leaky_execution`), whose log the bag rejects (`leaky_log_rejected`). So `leaky` is not safe
  (`leaky_unsafe`), its failures are not atomic (`leaky_not_fsim`), and no relation makes it a
  simulating driver under `retry` (`leaky_no_sim`).
* The same driver under a harness that ends the log at every failure (`halt`) owes nothing for
  its failures (`fsim_none`): the timed-out send is a partial line (`leaky_halt_execution`),
  the bag accepts it (`leaky_halt_accepted`), and no log of it is rejected (`leaky_halt`).
* `fifo`, `flakyFifo`, `totalFifo` and `countFifo` meet `FSim` in its atomic form (`fifo_fsim`,
  `flakyFifo_fsim`, `totalFifo_fsim`, `countFifo_fsim`), so no log of any execution of theirs
  under `retry` is rejected (`bag_attempts` and its instances). `flaky_execution` is one with a
  failed attempt.
* Coverage: the null driver meets the same hypotheses and covers nothing
  (`null_not_covers_bag`). `totalFifo` covers the FIFO model (`totalFifo_covers_fifo`) and
  writes exactly its logs of lines (`totalFifo_logs`). `fifo` does not cover the bag
  (`fifo_not_covers_bag`): the driver theorem for it says nothing about the bag's other
  behaviours.
-/

namespace Composed.Examples.NetEffect

open Composed.Prog

/-- The harness that goes on after every failed attempt, with the workload's state put back. -/
abbrev retry (τ : Type) : Recover (St × τ) Unit := Recover.world fun _ => true

/-- The harness that ends the log at every failure. -/
abbrev halt (τ : Type) : Recover (St × τ) Unit := Recover.world fun _ => false

/-- One attempt of a network driver with state `τ`. -/
abbrev netAttempt {τ : Type} (rc : Recover (St × τ) Unit) (h : Handler Net τ Unit) :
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
        (.live (tok, [1])) from ⟨(), (tok, [1]), failed_first_op tok, rfl, rfl⟩)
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

/-! ## A driver whose failure is not atomic -/

/-- A driver whose `send` may time out after the message was sent. -/
def leaky : Handler Net (List Nat) Unit
  | _, .send d => Act.bind (Act.pick (.list [true, false])) fun ok =>
      if ok then bag _ (.send d)
      else Act.bind (Act.modify fun n => n ++ [d]) fun _ => Act.fail ()
  | _, .recv => totalFifo _ .recv
  | _, .pending => fifo _ .pending

/-- It simulates the bag on good outcomes, through equality. -/
theorem leaky_hsim : HSim Eq leaky bag := by
  intro β c n _ b n' hR ho
  subst hR
  refine ⟨n', ?_, rfl⟩
  cases c with
  | send d =>
    obtain ⟨ok, -, ho⟩ := Act.run_pick_bind.1 ho
    cases ok
    · simp [Act.run_bind, Act.modify, Act.run_det, Act.run_fail] at ho
    · exact ho
  | pending => exact fifo_within_bag _ _ _ _ ho
  | recv => exact (totalFifo_hsim _ Net.recv n n b n' rfl ho).elim fun _ h => h.2 ▸ h.1

/-- The timed-out send: a failure whose state has the message in flight. -/
theorem leaky_send_fails_dirty : (leaky _ (Net.send 1)).Run [] (.err () [1]) :=
  Act.run_pick_bind.2 ⟨false, by simp [Dom.Mem],
    by simp [Act.run_bind, Act.modify, Act.run_det, Act.run_fail]⟩

/-- **The separating lemma**: `leaky`'s failures are not atomic. -/
theorem leaky_not_fsim : ¬ FSim (fun _ => true) Eq Eq leaky := fun hf => by
  obtain ⟨_, rfl, h⟩ := hf _ (Net.send 1) [] [] () [1] rfl rfl leaky_send_fails_dirty
  cases h

/-- `pass 0` from the initial world fails at its send, with nothing logged, and the driver's
network holds a message. -/
theorem leaky_pass_site :
    ErrL netN (Handler.at net leaky) (wacts (.pass 0)) (⟨some 0⟩, []) [] (.op (.send 1)) ()
      (⟨none⟩, [1]) := by
  have hop : ErrL netN (Handler.at net leaky) (.op (Net.send 1)) ((⟨none⟩, []) : World) []
      (.op (.send 1)) () (⟨none⟩, [1]) :=
    ErrL.op ((Act.run_zoom _ _ _ _).2 ⟨Out.err () [1], leaky_send_fails_dirty, rfl⟩)
  have h1 : RunL (Handler.at net leaky)
      (.act (Act.zoom (Lens.fst St (List Nat)) Act.get)) ((⟨some 0⟩, []) : World) []
      (.ok ⟨some 0⟩ (⟨some 0⟩, [])) :=
    RunL.act ((Act.run_zoom _ _ _ _).2 ⟨Out.ok ⟨some 0⟩ ⟨some 0⟩, Act.run_get.2 rfl, rfl⟩)
  have h2 : RunL (Handler.at net leaky)
      (.act (Act.zoom (Lens.fst St (List Nat)) (Act.assume ((⟨some 0⟩ : St).tok = some 0))))
      ((⟨some 0⟩, []) : World) [] (.ok () (⟨some 0⟩, [])) :=
    RunL.act ((Act.run_zoom _ _ _ _).2 ⟨Out.ok () ⟨some 0⟩,
      by simp [Act.assume, Act.run_pick, Dom.Mem, Lens.fst], rfl⟩)
  have h3 : RunL (Handler.at net leaky)
      (.act (Act.zoom (Lens.fst St (List Nat)) (Act.set ⟨none⟩))) ((⟨some 0⟩, []) : World) []
      (.ok () (⟨none⟩, [])) :=
    RunL.act ((Act.run_zoom _ _ _ _).2 ⟨Out.ok () ⟨none⟩, Act.run_set.2 rfl, rfl⟩)
  exact ErrL.bindOk (tr₁ := []) h1 (ErrL.bindOk (tr₁ := []) h2
    (ErrL.bindOk (tr₁ := []) h3 (ErrL.bindErr hop)))

/-- After the failed `pass`, with the workload's state put back, `deliver` receives the
message: an honest line of the driver. -/
theorem leaky_deliver_line :
    WStep (Handler.at net leaky) wireM wacts view (⟨some 0⟩, [1]) ⟨.deliver, [.got 1], none⟩
      (⟨some 1⟩, []) :=
  step_of_lineEnds (n := 0) (by decide +kernel)

/-- **The execution `Steps` does not see**: a failed `pass` that the harness goes on after,
then the `deliver`. -/
theorem leaky_execution :
    Steps (netAttempt (retry _) leaky) (.live (⟨some 0⟩, []))
      [.failed (.pass 0), .line ⟨.deliver, [.got 1], none⟩] (.live (⟨some 1⟩, [])) :=
  Steps.step (s₁ := .live (⟨some 0⟩, [1]))
    (show netAttempt (retry _) leaky (.live (⟨some 0⟩, [])) (.failed (.pass 0))
        (.live (⟨some 0⟩, [1])) from ⟨(), (⟨none⟩, [1]), leaky_pass_site.runL, rfl, rfl⟩)
    (Steps.step (s₁ := .live (⟨some 1⟩, []))
      (show netAttempt (retry _) leaky (.live (⟨some 0⟩, [1]))
        (.line ⟨.deliver, [.got 1], none⟩) (.live (⟨some 1⟩, [])) from leaky_deliver_line)
      (Steps.refl _))

/-- **The validator rejects its log**, conclusively: from the model's initial world no
`deliver` can receive. -/
theorem leaky_log_rejected :
    acheck Closer.id 0 (Handler.at net bag) wireM netN wacts view [(⟨some 0⟩, [])]
      (logOf [.failed (.pass 0), .line ⟨.deliver, [.got 1], none⟩]) = some (.states []) := by
  decide +kernel

/-- The plain verdict on its lines says the same. -/
theorem leaky_lines_rejected :
    verdict 0 (Handler.at net bag) wireM wacts view [(⟨some 0⟩, [])]
      (linesOf (A := NetOp) [.failed (.pass 0), .line ⟨.deliver, [.got 1], none⟩]) =
        some [] := by
  decide +kernel

/-- **`leaky` under `retry` is not safe**: the model does not explain every log it writes. -/
theorem leaky_unsafe :
    ¬ Safe (netAttempt (retry _) leaky) (Explains Eq (Handler.at net bag) wireM netN wacts view)
      (⟨some 0⟩, []) (⟨some 0⟩, []) := fun hsafe => by
  obtain ⟨o, hst⟩ := hsafe _ _ leaky_execution
  have hh := (acheck_exact_gap _ _ _ leaky_log_rejected o).2 ⟨_, List.mem_singleton_self _, hst⟩
  cases o with
  | live s => exact absurd hh List.not_mem_nil
  | aborted => exact hh

/-- **No relation makes `leaky` a simulating driver under `retry`**: whatever relates the
initial states, the simulation fails on good outcomes or on failed ones. `HSim` alone holds
(`leaky_hsim`). -/
theorem leaky_no_sim (R : List Nat → List Nat → Prop) (hR : R [] []) (hh : HSim R leaky bag) :
    ¬ FSim (fun _ => true) R Eq leaky := fun hf =>
  leaky_unsafe (sim_safe (hsim_world hh) wireM (fun l => psim_world R (acts l))
    (fun _ _ hR => hR.1) netN Pre.eq (skip_world_eq hf acts) ⟨rfl, hR⟩)

/-- **The failed attempt, as an instance of the necessity theorem**: the harness went on after
it, and what the driver then wrote is a log the validator rejects whenever it answers. -/
example : ∃ atts', Steps (netAttempt (retry _) leaky) (.live (⟨some 0⟩, [])) atts'
      (.live (⟨some 1⟩, [])) ∧
    ∀ (C : Closer World Eq) (n : Nat) (res : AEnd World),
      acheck C n (Handler.at net bag) wireM netN wacts view [(⟨some 0⟩, [])] (logOf atts') =
        some res → res.isRejected = true := by
  have hsk : Skip (retry (List Nat)) (Handler.at net leaky) wacts (⟨some 0⟩, [])
      (⟨some 0⟩, [1]) := ⟨.pass 0, (), (⟨none⟩, [1]), leaky_pass_site.runL, rfl, rfl⟩
  have hs : Steps (netAttempt (retry _) leaky) (.live (⟨some 0⟩, [1]))
      [.line ⟨.deliver, [.got 1], none⟩] (.live (⟨some 1⟩, [])) :=
    steps_attempts _ netN (Steps.step leaky_deliver_line (Steps.refl _))
  obtain ⟨atts', hs', -, hrej⟩ := unexplained_skip_rejected (h₂ := Handler.at net bag)
    (acts₂ := wacts) (view₂ := view) (G₂ := Eq) (s₂ := (⟨some 0⟩, [])) hsk hs (fun ⟨o, hst⟩ => by
      have hh := (acheck_exact_gap _ _ _ leaky_log_rejected o).2
        ⟨_, List.mem_singleton_self _, hst⟩
      cases o with
      | live s => exact absurd hh List.not_mem_nil
      | aborted => exact hh)
  exact ⟨atts', hs', hrej⟩

/-! ### The same driver, with the log ended at the failure -/

/-- Under the harness that ends the log at every failure, the timed-out send is a partial
line. -/
theorem leaky_halt_execution :
    Steps (netAttempt (halt _) leaky) (.live (⟨some 0⟩, [])) [.abort (.pass 0) [] (.send 1)]
      .aborted :=
  Steps.step (s₁ := .aborted)
    (show netAttempt (halt _) leaky (.live (⟨some 0⟩, [])) (.abort (.pass 0) [] (.send 1))
      .aborted from ⟨[], (), (⟨none⟩, [1]), rfl, leaky_pass_site⟩) (Steps.refl _)

/-- The bag accepts it: `pass 0` can arrive at its send. -/
theorem leaky_halt_accepted :
    acheck Closer.id 0 (Handler.at net bag) wireM netN wacts view [(⟨some 0⟩, [])]
      (logOf [.abort (.pass 0) [] (.send 1)]) = some .aborted := by
  decide +kernel

/-- **No log of `leaky` under `halt` is rejected**: `HSim` is the whole obligation when the
harness goes on after no failure. -/
theorem leaky_halt {w : World} {atts : List (Attempt Lab Wire St NetOp)} {o₁ : AState World}
    (hs : Steps (netAttempt (halt _) leaky) (.live w) atts o₁) {n : Nat} {res : AEnd World}
    (hv : acheck Closer.id n (Handler.at net bag) wireM netN wacts view [w] (logOf atts) =
      some res) : res.isRejected = false := by
  obtain ⟨o₂, hh, -⟩ := bag_attempts leaky_hsim (fsim_none Eq Eq leaky) ⟨rfl, rfl⟩ hs hv
  exact Bool.eq_false_iff.2 fun hrej => AEnd.isRejected_iff.1 hrej o₂ hh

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
