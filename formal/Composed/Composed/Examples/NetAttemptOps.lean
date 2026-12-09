import Composed.Examples.NetAttemptHidden

/-!
# Example: a harness that goes on after operations returned

`stranded_failed` is a failed
attempt that left a message in flight, and the bag with a hidden step that adds or takes a
message explains every log of the flaky driver under it (`flakyFifo_osim`,
`flaky_retry_ops`). That too is about `Explains`: the reach of `churn` is not finite. About
the validator: for the action `sendRecv` a failed attempt is a step of `appearsH`
(`stranded_skip`), and the bounded validator answers and does not reject
(`flaky_retry_ops_bounded`, `stranded_log_accepted`). A statement about the validator from
`OSim` alone, for any actions, is not proved.
-/

namespace Composed.Examples.NetEffect

open Composed.Prog

/-! ## A harness that goes on after operations returned

`sendRecv` under the flaky driver can fail at its receive after its send returned
(`stranded`). A harness that ends the log there writes the partial line
(`stranded_execution`). A harness that goes on and writes nothing (`Recover.worldOps`) has a
failed attempt that left a message in flight, with nothing atomic about it. -/

/-- The harness that goes on after every failure, wherever the run failed. -/
abbrev retryOps (τ : Type) : Recover Net (St × τ) Unit := Recover.worldOps fun _ => true

/-- The stranded run, as a failed attempt. -/
theorem stranded_failed (tok : St) :
    Steps (srAttempt (retryOps _)) (.live (tok, [])) [.failed ()] (.live (tok, [1])) :=
  Steps.step (s₁ := .live (tok, [1]))
    (show srAttempt (retryOps _) (.live (tok, [])) (.failed ()) (.live (tok, [1])) from
      ⟨_, (), (tok, [1]), stranded tok, rfl, rfl⟩) (Steps.refl _)

/-- The network changes: a message appears, or one is taken. -/
def churn (n n' : List Nat) : Prop := appears n n' ∨ ∃ d, (bag _ .recv).Run n (.ok d n')

/-- Every good outcome of the flaky driver is a change of the network or none. -/
theorem flakyFifo_osim : OSim Eq (Reach churn) flakyFifo := by
  intro β c n _ b n' hR ho
  subst hR
  obtain ⟨_, hb, rfl⟩ := flakyFifo_hsim β c n n b n' rfl ho
  refine ⟨n', ?_, rfl⟩
  cases c with
  | send d =>
    have : b = Except.ok () ∧ n' = n ++ [d] := by
      simpa [bag, Act.run_bind, Act.modify, Act.run_det, Act.run_pure, eq_comm] using hb
    exact Reach.step (Or.inl ⟨d, this.2⟩) (Reach.refl _)
  | recv => exact Reach.step (Or.inr ⟨b, hb⟩) (Reach.refl _)
  | pending =>
    have : ∃ a, (n = a ∧ n = n') ∧ b = !a.isEmpty := by
      simpa [bag, Act.run_bind, Act.run_get, Act.run_pure, eq_comm] using hb
    obtain ⟨_, ⟨-, h⟩, -⟩ := this
    exact h ▸ Reach.refl _

/-- **The driver theorem for that harness.** The operations of a run the harness abandoned are
in no line, so the model matches them by hidden steps: the bag with `churn` between entries
explains every log of the flaky driver under a harness that goes on after every failure. -/
theorem flaky_retry_ops {acts' : Lab → Prog Net St Unit Unit} {w : World}
    {atts : List (Attempt Lab Wire St NetOp)} {o₁ : AState World}
    (hs : Steps (AttStep (retryOps _) (Handler.at net flakyFifo) wireM netN
      (fun l => inWorld (List Nat) (acts' l)) view) (.live w) atts o₁) :
    ∃ o₂, HSteps (aGap (Prog.World (Reach churn)))
        (AStep (Handler.at net bag) wireM netN (fun l => inWorld (List Nat) (acts' l)) view)
        (.live w) (logOf atts) o₂ ∧ aGap (Prog.World Eq) o₁ o₂ :=
  attempts_sim (hsim_world flakyFifo_hsim) wireM (fun l => psim_world Eq (acts' l))
    (fun _ _ hR => hR.1) netN (pre_world (pre_reach churn))
    (skip_world_ops (pre_reach churn) flakyFifo_osim
      (FSim.mono (fun s t (h : s = t) => h ▸ Reach.refl s) (flakyFifo_fsim _)) acts') ⟨rfl, rfl⟩ hs

/-! ### The validator, for that harness

`flaky_retry_ops` is about the logs the model explains: the reach of `churn` is not finite, so
no closer for it answers. For the action `sendRecv` a failed attempt left the message 1 in
flight (`stranded_skip`), which is a step of `appearsH`, so the bounded validator answers and
does not reject. -/

/-- The bag model with the action `sendRecv` is searchable. -/
theorem sr_searchable : Searchable (Handler.at net bag) srActs where
  handlerListed := bag_listed
  handlerNoLoop := fun β c => Act.noLoop_zoom _ _ (bag_noLoop β c)
  actsListed := fun _ => listed_lift _ _ (by
    simp [sendRecv, Prog.Listed, Act.Listed, Act.set, Act.det])
  actsNoLoop := fun _ => noLoop_lift _ _ (by
    simp [sendRecv, Prog.NoLoop, Act.NoLoop, Act.set, Act.det])

/-- **Every failed attempt at `sendRecv` by the flaky driver, wherever it failed, left the
message 1 in flight.** -/
theorem stranded_skip {w w' : World}
    (h : Skip (retryOps _) (Handler.at net flakyFifo) srActs w w') :
    w' = w ∨ appearsH.rel w w' := by
  obtain ⟨⟨⟩, tr, e, t, hr, -, rfl⟩ := h
  have hrun := run_of_runL hr
  obtain ⟨tok, n⟩ := w
  simp [srActs, sendRecv, Prog.lift, handle, Handler.at, flakyFifo, fifo, Act.run_bind,
    Act.run_zoom, Act.run_get, Act.run_set, Act.run_pure, Act.run_fail,
    Act.run_pick, Dom.Mem, Act.modify, Act.run_det, Out.mapState, Lens.fst, Lens.snd] at hrun
  obtain ⟨_, _, _, ⟨-, rfl, rfl⟩, _, h⟩ := hrun
  rcases h with rfl | ⟨a, ⟨_, _, ⟨rfl, rfl⟩, ha⟩, heq⟩
  · exact Or.inr ⟨rfl, 1, by decide, rfl⟩
  · exfalso
    cases a with
    | ok _ _ => cases heq
    | err _ _ =>
      split at ha
      · simp [Act.run_pick, Dom.Mem] at ha
      · simp [Act.run_bind, Act.run_set, Act.run_pure] at ha

/-- **The validator answers on every log of the flaky driver under a harness that goes on after
every failure, and does not reject it**, for the action `sendRecv`, with a closure of at most
`k` hidden steps for an execution with at most `k` failed attempts in a row. -/
theorem flaky_retry_ops_bounded {k : Nat} {w : World}
    {atts : List (Attempt Unit Wire St NetOp)} {o₁ : AState World}
    (hk : failsLe k 0 atts = true) (hs : Steps (srAttempt (retryOps _)) (.live w) atts o₁)
    (n m : Nat) :
    ∃ res, acheck (appearsH.closerK m k) n (Handler.at net bag) wireM netN srActs view [w]
        (logOf atts) = some res ∧ ∃ o₂, res.Has o₂ ∧ aGap (Prog.World Eq) o₁ o₂ := by
  obtain ⟨res, hres⟩ := acheck_answers_closerK (N := netN) (view := view) (n := n)
    sr_searchable (Hd := appearsH) (fun _ _ => rfl) m k (logOf atts) [w]
  exact ⟨res, hres, acheck_attemptsK (hsim_world flakyFifo_hsim) wireM
    (fun _ => psim_world Eq sendRecv) (fun _ _ hR => hR.1) netN
    (gapSim_appearsH fun _ _ => stranded_skip) (by omega) _ hk ⟨rfl, rfl⟩ hs hres⟩

/-- The stranded run and then the line, accepted with one hidden step, computed. -/
theorem stranded_log_accepted :
    (acheck (appearsH.closerK 0 1) 0 (Handler.at net bag) wireM netN srActs view
      [(⟨none⟩, [])] (logOf [.failed (), .line ⟨(), [.sent 1, .got 1], none⟩])).map
        AEnd.isRejected = some false := by
  decide +kernel

end Composed.Examples.NetEffect
