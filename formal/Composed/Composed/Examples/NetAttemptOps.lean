import Composed.Examples.NetAttemptHidden
import Composed.EffectAttemptOps

/-!
# Example: a harness that goes on after operations returned

`stranded_failed` is a failed
attempt that left a message in flight, and the bag with a hidden step that adds or takes a
message explains every log of the flaky driver under it (`flakyFifo_osim`,
`flaky_retry_ops`). That too is about `Explains`: the reach of `churn` is not finite. About
the validator: for the action `sendRecv` a failed attempt is a step of `appearsH`
(`stranded_skip`), and the bounded validator answers and does not reject
(`flaky_retry_ops_bounded`, `stranded_log_accepted`).

**From the operations alone, for any actions without loops** (`acheck_attempts_world_opsK`,
`EffectAttemptOps.lean`). Every operation of the flaky driver that returns is at most one step
of `churnH`, a message to node 0 or 1 appears or a message is taken, and its failures change
nothing (`flaky_ok_churn`, `flaky_err_churn`). So for every family of actions that send to
node 0 or 1 only and perform at most `L` operations, the validator with at most `L * k` steps
of `churnH` between entries answers and does not reject (`flaky_retry_ops_any`). Instances:
`sendRecv` (`flaky_retry_ops_sr`, the statement of `flaky_retry_ops_bounded` with the gap
`churnH`, `2 * k`; the bound `k` with `appearsH` there is by an argument about that action,
`stranded_skip`), and `swap`, an action that fails after a receive and a send returned
(`swap_failed`, `flaky_retry_ops_swap`, `swap_log_rejected`, `swap_log_accepted`).

What this costs, and the validator of a log that marks the failed attempts, which does not pay
it: `Examples/NetAttemptMarked.lean`.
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

/-! ### The validator, from the operations alone

`flaky_retry_ops_bounded` rests on `stranded_skip`, an analysis of the runs of one action.
`acheck_attempts_world_opsK` asks for the operations only. -/

/-- The network changes by one step the validator can list: a message to node 0 or node 1
appears, or a message in flight is taken. -/
def churn1 (n n' : List Nat) : Prop := (∃ d, d < 2 ∧ n' = n ++ [d]) ∨ ∃ d ∈ n, n' = n.erase d

/-- `churn1` on the network of the world, as a hidden step the validator can run. -/
def churnH : Hidden World where
  rel := Prog.World churn1
  next _ w := [(w.1, w.2 ++ [0]), (w.1, w.2 ++ [1])] ++ w.2.map fun d => (w.1, w.2.erase d)
  gave _ _ := false
  mem := Member.dec
  sound := fun {_ w w'} h => by
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨rfl, Or.inl ⟨0, by decide, rfl⟩⟩
      · cases List.mem_singleton.1 h
        exact ⟨rfl, Or.inl ⟨1, by decide, rfl⟩⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨rfl, Or.inr ⟨d, hd, rfl⟩⟩
  exact := fun {_ w w'} _ ⟨h₁, h₂⟩ => by
    rcases h₂ with ⟨d, hd, h₂⟩ | ⟨d, hd, h₂⟩
    · have hw : w' = (w.1, w.2 ++ [d]) := Prod.ext h₁.symm h₂
      refine List.mem_append_left _ ?_
      match d, hd, hw with
      | 0, _, hw => exact hw ▸ List.mem_cons_self ..
      | 1, _, hw => exact hw ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · have hw : w' = (w.1, w.2.erase d) := Prod.ext h₁.symm h₂
      exact List.mem_append_right _ (List.mem_map.2 ⟨d, hd, hw.symm⟩)
  mono := fun _ h => h
  cong := fun he hr => ⟨_, he ▸ hr, rfl⟩

/-- **Every operation of the flaky driver that returns is at most one step of `churn1`**, for
sends to node 0 or node 1. -/
theorem flaky_ok_churn : ∀ β (c : Net β), sendsIn (· < 2) β c → ∀ (s₁ s₂ : List Nat) (r : β)
    (s₁' : List Nat), s₁ = s₂ → (flakyFifo β c).Run s₁ (.ok r s₁') →
      ∃ s₂', ReachK churn1 1 s₂ s₂' ∧ s₁' = s₂' := by
  rintro β c hc n _ r n' rfl ho
  obtain ⟨_, hb, rfl⟩ := flakyFifo_hsim β c n n r n' rfl ho
  refine ⟨n', ?_, rfl⟩
  cases c with
  | send d =>
    have : r = Except.ok () ∧ n' = n ++ [d] := by
      simpa [bag, Act.run_bind, Act.modify, Act.run_det, Act.run_pure, eq_comm] using hb
    exact ReachK.step (Or.inl ⟨d, hc, this.2⟩) (ReachK.refl _ _)
  | recv =>
    simp [bag, Act.run_bind, Act.run_get, Act.run_pick, Dom.Mem, Act.run_set, Act.run_pure,
      eq_comm] at hb
    obtain ⟨a, s', ⟨rfl, rfl⟩, d, ⟨_, _, hd, rfl, rfl⟩, rfl, rfl⟩ := hb
    exact ReachK.step (Or.inr ⟨_, hd, rfl⟩) (ReachK.refl _ _)
  | pending =>
    have : ∃ a, (n = a ∧ n = n') ∧ r = !a.isEmpty := by
      simpa [bag, Act.run_bind, Act.run_get, Act.run_pure, eq_comm] using hb
    obtain ⟨_, ⟨-, h⟩, -⟩ := this
    exact h ▸ ReachK.refl _ _

/-- Its failures change nothing: no step of the model. -/
theorem flaky_err_churn : ∀ β (c : Net β), sendsIn (· < 2) β c → ∀ (s₁ s₂ : List Nat) (e : Unit)
    (s₁' : List Nat), s₁ = s₂ → (fun _ : Unit => true) e = true →
      (flakyFifo β c).Run s₁ (.err e s₁') → ∃ s₂', ReachK churn1 0 s₂ s₂' ∧ s₁' = s₂' :=
  fun β c _ s₁ s₂ e s₁' hR _ ho =>
    ⟨s₂, ReachK.refl _ _, flakyFifo_fail_keeps β c s₁ s₂ e s₁' hR ho⟩

/-- **The validator answers on every log of the flaky driver under a harness that goes on after
every failure, and does not reject it, for any actions** that send to node 0 or 1 only and
perform at most `L` operations, over a searchable model: with at most `k` failed attempts in a
row, a closure of at most `L * k` steps of `churnH` will do. From the operations alone
(`flaky_ok_churn`, `flaky_err_churn`); nothing is proved about the runs of the actions.

**The price.** A failed attempt leaves nothing in the log, so the closure runs before every
entry and `k` is chosen ahead: the model this validator checks against is the bag with up to
`L * k` messages appearing or taken at every gap. It accepts logs with no failed attempt that
the bag rejects, a delivery from an empty network and a message delivered twice
(`phantom_accepted_churn`, `dup_accepted_churn`, `Examples/NetAttemptMarked.lean`). With a
log that marks the failed attempts the closure runs at the marks only, with the bound `L` for
one attempt and no `k` (`flaky_marked_any`), and those two logs are rejected. -/
theorem flaky_retry_ops_any {Lab' : Type} {acts' : Lab' → Prog Net St Unit Unit} {L : Nat}
    (hP : ∀ l, OpsSat (sendsIn (· < 2)) (acts' l)) (hL : ∀ l, OpsLe (acts' l) L)
    (hS : Searchable (Handler.at net bag) fun l => inWorld (List Nat) (acts' l)) {k : Nat}
    {w : World} {atts : List (Attempt Lab' Wire St NetOp)} {o₁ : AState World}
    (hk : failsLe k 0 atts = true)
    (hs : Steps (AttStep (retryOps _) (Handler.at net flakyFifo) wireM netN
      (fun l => inWorld (List Nat) (acts' l)) view) (.live w) atts o₁) (n q : Nat) :
    ∃ res, acheck (churnH.closerK q (L * k)) n (Handler.at net bag) wireM netN
        (fun l => inWorld (List Nat) (acts' l)) view [w] (logOf atts) = some res ∧
      ∃ o₂, res.Has o₂ ∧ aGap (Prog.World Eq) o₁ o₂ :=
  attempts_world_opsK_answered (a := 1) (b := 0) (m := L) flakyFifo_hsim wireM netN id hP hL
    flaky_ok_churn flaky_err_churn (by omega) (by omega) (Nat.le_refl _) hS (Hd := churnH)
    (fun _ _ h => h) (fun _ _ => rfl) hk ⟨rfl, rfl⟩ hs n q

/-- `sendRecv` sends to node 1 and performs two operations. -/
theorem sendRecv_ops : OpsSat (sendsIn (· < 2)) sendRecv ∧ OpsLe sendRecv 2 :=
  ⟨⟨by show 1 < 2; decide, fun _ => ⟨trivial, fun _ => trivial⟩⟩,
    ⟨1, 1, Nat.le_refl _, fun _ => ⟨1, 0, Nat.le_refl _, fun _ => trivial, by decide⟩,
      by decide⟩⟩

/-- **The instance for `sendRecv`**: the statement of `flaky_retry_ops_bounded`, from the
operations alone, with the gap `churnH` and two hidden steps for each failed attempt. -/
theorem flaky_retry_ops_sr {k : Nat} {w : World} {atts : List (Attempt Unit Wire St NetOp)}
    {o₁ : AState World} (hk : failsLe k 0 atts = true)
    (hs : Steps (srAttempt (retryOps _)) (.live w) atts o₁) (n q : Nat) :
    ∃ res, acheck (churnH.closerK q (2 * k)) n (Handler.at net bag) wireM netN srActs view [w]
        (logOf atts) = some res ∧ ∃ o₂, res.Has o₂ ∧ aGap (Prog.World Eq) o₁ o₂ :=
  flaky_retry_ops_any (acts' := fun _ : Unit => sendRecv) (fun _ => sendRecv_ops.1)
    (fun _ => sendRecv_ops.2) sr_searchable hk hs n q

/-- The stranded run and then the line, accepted with the closure of `flaky_retry_ops_sr`,
computed. -/
theorem stranded_log_accepted_churn :
    (acheck (churnH.closerK 0 2) 0 (Handler.at net bag) wireM netN srActs view
      [(⟨none⟩, [])] (logOf [.failed (), .line ⟨(), [.sent 1, .got 1], none⟩])).map
        AEnd.isRejected = some false := by
  decide +kernel

/-! ### A second action: a failure after a receive and a send returned -/

/-- Receive a message, send one to the other node, receive again. Its last receive can fail
after a message was taken and another sent. -/
def swap : Prog Net St Unit Unit :=
  .bind (.op .recv) fun d => .bind (.op (.send (1 - d))) fun _ =>
    .bind (.op .recv) fun d' => .act (Act.set ⟨some d'⟩)

/-- `swap` and `deliver`. -/
def swActs : Bool → Prog Net St Unit Unit
  | true => swap
  | false => deliver

theorem swActs_ops : ∀ l, OpsSat (sendsIn (· < 2)) (swActs l) ∧ OpsLe (swActs l) 3
  | true => ⟨⟨trivial, fun d => ⟨by show 1 - d < 2; omega, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩,
      ⟨1, 2, Nat.le_refl _, fun _ => ⟨1, 1, Nat.le_refl _,
        fun _ => ⟨1, 0, Nat.le_refl _, fun _ => trivial, by decide⟩, by decide⟩, by decide⟩⟩
  | false => ⟨⟨trivial, fun _ => trivial⟩, ⟨1, 0, Nat.le_refl _, fun _ => trivial, by decide⟩⟩

theorem sw_searchable :
    Searchable (Handler.at net bag) fun l => inWorld (List Nat) (swActs l) where
  handlerListed := bag_listed
  handlerNoLoop := fun β c => Act.noLoop_zoom _ _ (bag_noLoop β c)
  actsListed := fun l => listed_lift _ _ (by
    cases l <;> simp [swActs, swap, deliver, Prog.Listed, Act.Listed, Act.set, Act.det])
  actsNoLoop := fun l => noLoop_lift _ _ (by
    cases l <;> simp [swActs, swap, deliver, Prog.NoLoop, Act.NoLoop, Act.set, Act.det])

/-- One attempt at `swap` or `deliver` by the flaky driver, under the harness that goes on
after every failure. -/
abbrev swAttempt : AState World → Attempt Bool Wire St NetOp → AState World → Prop :=
  AttStep (retryOps _) (Handler.at net flakyFifo) wireM netN
    (fun l => inWorld (List Nat) (swActs l)) view

/-- **The instance for `swap`**: at most three hidden steps for each failed attempt. -/
theorem flaky_retry_ops_swap {k : Nat} {w : World} {atts : List (Attempt Bool Wire St NetOp)}
    {o₁ : AState World} (hk : failsLe k 0 atts = true) (hs : Steps swAttempt (.live w) atts o₁)
    (n q : Nat) :
    ∃ res, acheck (churnH.closerK q (3 * k)) n (Handler.at net bag) wireM netN
        (fun l => inWorld (List Nat) (swActs l)) view [w] (logOf atts) = some res ∧
      ∃ o₂, res.Has o₂ ∧ aGap (Prog.World Eq) o₁ o₂ :=
  flaky_retry_ops_any (fun l => (swActs_ops l).1) (fun l => (swActs_ops l).2) sw_searchable hk
    hs n q

/-- A `swap` that failed at its last receive, after it took the message 0 and sent the
message 1: a failed attempt after two operations returned. -/
theorem swap_skip (tok : St) :
    swAttempt (.live (tok, [0])) (.failed true) (.live (tok, [1])) := by
  have h1 : RunL (Handler.at net flakyFifo) (.op Net.recv) ((tok, [0]) : World)
      [⟨Net.recv, 0⟩] (.ok 0 (tok, [])) := by
    refine RunL.op (o := Out.ok 0 (tok, [])) ?_
    refine (Act.run_zoom _ _ _ _).2 ⟨.ok 0 [], ?_, rfl⟩
    show (flakyFifo _ Net.recv).Run [0] _
    refine Act.run_pick_bind.2 ⟨true, by simp [Dom.Mem], ?_⟩
    simp only [fifo, Act.run_get_bind, ite_true]
    simp [Act.run_bind, Act.run_set, Act.run_pure]
  have h2 : RunL (Handler.at net flakyFifo) (.op (Net.send 1)) ((tok, []) : World)
      [⟨Net.send 1, Except.ok ()⟩] (.ok (Except.ok ()) (tok, [1])) := flaky_send tok
  have h3 : RunL (Handler.at net flakyFifo) (.op Net.recv) ((tok, [1]) : World) []
      (.err () (tok, [1])) := by
    refine RunL.op (o := .err () (tok, [1])) ?_
    refine (Act.run_zoom _ _ _ _).2 ⟨.err () [1], ?_, rfl⟩
    show (flakyFifo _ Net.recv).Run [1] _
    exact Act.run_pick_bind.2 ⟨false, by simp [Dom.Mem], by simp [Act.run_fail]⟩
  exact ⟨_, (), (tok, [1]), RunL.bindOk h1 (RunL.bindOk h2 (RunL.bindErr h3)), rfl, rfl⟩

theorem swap_failed (tok : St) :
    Steps swAttempt (.live (tok, [0])) [.failed true] (.live (tok, [1])) :=
  Steps.step (s₁ := .live (tok, [1])) (swap_skip tok) (Steps.refl _)

/-- The failed `swap` and then a `deliver` of the message it sent: an execution. -/
theorem swap_execution :
    Steps swAttempt (.live (⟨none⟩, [0]))
      [.failed true, .line ⟨false, [.got 1], none⟩] (.live (⟨some 1⟩, [])) := by
  have hw : WStep (Handler.at net flakyFifo) wireM (fun l => inWorld (List Nat) (swActs l)) view
      (⟨none⟩, [1]) ⟨false, [.got 1], none⟩ (⟨some 1⟩, []) :=
    step_of_lineEnds (n := 0) (by decide +kernel)
  exact Steps.step (s₁ := .live (⟨none⟩, [1])) (swap_skip ⟨none⟩) (Steps.step (s₁ := .live (⟨some 1⟩, []))
    (show swAttempt (.live (⟨none⟩, [1])) (.line ⟨false, [.got 1], none⟩)
      (.live (⟨some 1⟩, [])) from hw) (Steps.refl _))

/-- **Without hidden steps its log is rejected**: the message 1 was sent in a run that wrote
nothing. So the hypothesis on the operations that return is needed. -/
theorem swap_log_rejected :
    acheck Closer.id 0 (Handler.at net bag) wireM netN (fun l => inWorld (List Nat) (swActs l))
      view [(⟨none⟩, [0])] (logOf [.failed true, .line ⟨false, [.got 1], none⟩]) =
        some (.states []) := by
  decide +kernel

/-- With the closure of `flaky_retry_ops_swap` for one failed attempt it is accepted,
computed. -/
theorem swap_log_accepted :
    (acheck (churnH.closerK 0 3) 0 (Handler.at net bag) wireM netN
      (fun l => inWorld (List Nat) (swActs l)) view [(⟨none⟩, [0])]
      (logOf [.failed true, .line ⟨false, [.got 1], none⟩])).map AEnd.isRejected =
        some false := by
  decide +kernel

end Composed.Examples.NetEffect
