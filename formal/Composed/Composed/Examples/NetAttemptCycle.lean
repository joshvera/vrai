import Composed.Examples.NetAttemptOps
import Composed.EffectHiddenFin

/-!
# Example: failed attempts matched by a hidden cycle

`requeue` is a FIFO driver whose `recv` can time out after it moved the oldest message to the
back of the queue. It simulates the FIFO model on good outcomes (`requeue_hsim`) and its
failures are not atomic: a failed `deliver` and then a `deliver` of the message that is now
oldest is a log the FIFO model rejects (`cycle_log_rejected`).

The FIFO model with a hidden step that rotates the queue (`rotH`) matches the failures
(`requeue_gap`). A rotation is a step on a cycle: from a queue of `m` messages hidden steps
reach its rotations and come back. So the reach is finite (`rot_covers`), though the number of
failed attempts in a row is not bounded, and:

* the validator with `rotH.closerFin 0 orbits` answers on the log of every execution of
  `requeue` under `retry`, whatever the number of failed attempts in a row, and does not reject
  it (`requeue_answered`): the instance of `attempts_answered_fin`;
* a bounded closure does not settle it: with one hidden step per gap the log of an execution
  with two failed attempts in a row is rejected (`cycle_log_rejected_K1`), and the same log is
  accepted by the closure of the reach (`cycle_log_accepted`), computed.

For a hidden step of infinite reach no closer answers: `appears_no_closer`
(`NetAttemptHidden.lean`), the case `no_closer_of_infinite` is about.
-/

namespace Composed.Examples.NetEffect

open Composed.Prog

/-- The oldest message goes to the back of the queue. -/
def rot : List Nat → List Nat
  | [] => []
  | d :: rest => rest ++ [d]

theorem rot_length (n : List Nat) : (rot n).length = n.length := by
  cases n <;> simp [rot]

theorem mem_rot {n : List Nat} {x : Nat} (h : x ∈ rot n) : x ∈ n := by
  cases n with
  | nil => exact h
  | cons d rest =>
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ h
    · cases List.mem_singleton.1 h
      exact List.mem_cons_self ..

/-- A FIFO driver whose `recv` may time out after it requeued the oldest message. -/
def requeue : Handler Net (List Nat) Unit
  | _, .send d => fifo _ (.send d)
  | _, .recv => Act.bind (Act.pick (.list [true, false])) fun ok =>
      if ok then fifo _ .recv
      else Act.bind (Act.modify rot) fun _ => Act.fail ()
  | _, .pending => fifo _ .pending

/-- It simulates the FIFO model on good outcomes. -/
theorem requeue_hsim : HSim Eq requeue fifo := by
  intro β c n _ b n' hR ho
  subst hR
  refine ⟨n', ?_, rfl⟩
  cases c with
  | send d => exact ho
  | pending => exact ho
  | recv =>
    obtain ⟨ok, -, ho⟩ := Act.run_pick_bind.1 ho
    cases ok
    · simp [Act.run_bind, Act.modify, Act.run_det, Act.run_fail] at ho
    · exact ho

/-- **Every failure of `requeue` rotated the queue.** -/
theorem requeue_err {β : Type} {c : Net β} {n n' : List Nat} {e : Unit}
    (ho : (requeue β c).Run n (.err e n')) : n' = rot n := by
  cases c with
  | send d => exact (fifo_no_err (c := Net.send d) ho).elim
  | pending => exact (fifo_no_err (c := Net.pending) ho).elim
  | recv =>
    obtain ⟨ok, -, ho⟩ := Act.run_pick_bind.1 ho
    cases ok
    · simpa [Act.run_bind, Act.modify, Act.run_det, Act.run_fail, eq_comm] using ho
    · exact (fifo_no_err (c := Net.recv) ho).elim

/-- The timed-out receive. -/
theorem requeue_recv_fails (n : List Nat) : (requeue _ Net.recv).Run n (.err () (rot n)) :=
  Act.run_pick_bind.2 ⟨false, by simp [Dom.Mem],
    by simp [Act.run_bind, Act.modify, Act.run_det, Act.run_fail]⟩

/-- Its failures are not atomic. -/
theorem requeue_not_fsim : ¬ FSim (fun _ => true) Eq Eq requeue := fun hf => by
  obtain ⟨_, rfl, h⟩ := hf _ Net.recv [0, 1] [0, 1] () _ rfl rfl (requeue_recv_fails [0, 1])
  cases h

/-! ## The hidden step: the queue rotates -/

/-- One rotation of the queue. -/
def rot1 (n n' : List Nat) : Prop := n' = rot n

/-- The rotation on the network of the world, as a hidden step the validator can run. From a
queue of `m` messages it comes back after `m` steps. -/
def rotH : Hidden World where
  rel := Prog.World rot1
  next _ w := [(w.1, rot w.2)]
  gave _ _ := false
  mem := Member.dec
  sound := fun {_ w w'} h => by
    cases List.mem_singleton.1 h
    exact ⟨rfl, rfl⟩
  exact := fun {_ w w'} _ ⟨h₁, h₂⟩ =>
    List.mem_singleton.2 (Prod.ext h₁.symm h₂)
  mono := fun _ h => h
  cong := fun he hr => ⟨_, he ▸ hr, rfl⟩

/-- `requeue`'s failures are matched by hidden steps of the model. -/
theorem requeue_fsim (keep : Unit → Bool) : FSim keep Eq (Reach rot1) requeue := by
  intro β c s₁ s₂ e s₁' hR _ ho
  subst hR
  exact ⟨rot s₁, Reach.step (show rot1 s₁ (rot s₁) from rfl) (Reach.refl _), requeue_err ho⟩

/-- **Every failed attempt of `requeue` under `retry` is matched by rotations of the model's
queue.** -/
theorem requeue_gap :
    GapSim (Prog.World Eq) (Skip (retry _) (Handler.at net requeue) wacts) (Reach rotH.rel) := by
  intro w w' v hR hsk
  obtain ⟨v', ⟨h₁, h₂⟩, hR'⟩ := skip_world Reach.refl (requeue_fsim _) acts w w' v hR hsk
  have hv' : v' = (v.1, v'.2) := Prod.ext h₁.symm rfl
  exact ⟨v', hv' ▸ reach_world h₂ v.1, hR'⟩

/-! ## The reach is finite -/

/-- The lists of length `k` over `alph`. -/
def words (alph : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => alph.flatMap fun x => (words alph k).map (x :: ·)

theorem mem_words {alph : List Nat} : ∀ {l : List Nat}, (∀ x ∈ l, x ∈ alph) →
    l ∈ words alph l.length
  | [], _ => List.mem_singleton_self _
  | x :: l, h => List.mem_flatMap.2 ⟨x, h x (List.mem_cons_self ..),
      List.mem_map.2 ⟨l, mem_words fun y hy => h y (List.mem_cons_of_mem _ hy), rfl⟩⟩

/-- A list that holds the rotations of the queue of every world of the frontier: the queues of
the same length over the same messages. Only its length is used. -/
def orbits (front : List World) : List World :=
  front.flatMap fun w => (words w.2 w.2.length).map fun n => (w.1, n)

/-- **Rotations reach finitely many worlds.** -/
theorem rot_covers (front : List World) : rotH.Covers front (orbits front) := by
  have key : ∀ {w w' : World}, Reach rotH.rel w w' →
      w'.1 = w.1 ∧ w'.2.length = w.2.length ∧ ∀ x ∈ w'.2, x ∈ w.2 := by
    intro w w' hr
    induction hr with
    | refl _ => exact ⟨rfl, rfl, fun _ h => h⟩
    | step h _ ih =>
      obtain ⟨h₁, h₂⟩ := h
      obtain ⟨i₁, i₂, i₃⟩ := ih
      refine ⟨i₁.trans h₁.symm, i₂.trans ?_, fun x hx => ?_⟩
      · rw [h₂, rot_length]
      · have := i₃ x hx
        rw [h₂] at this
        exact mem_rot this
  intro w hw w' hr
  obtain ⟨k₁, k₂, k₃⟩ := key hr
  refine List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨w'.2, ?_, Prod.ext k₁.symm rfl⟩⟩
  rw [← k₂]
  exact mem_words k₃

/-! ## The validator -/

theorem fifo_listed₀ : ∀ β (c : Net β), (fifo β c).Listed := by
  intro β c
  cases c with
  | send d => simp [fifo, Act.Listed, Act.modify, Act.pure, Act.det]
  | pending => simp [fifo, Act.Listed, Act.get, Act.pure, Act.det]
  | recv =>
    refine ⟨by simp [Act.Listed, Act.get, Act.det], fun n => ?_⟩
    cases n <;> simp [Act.Listed, Act.set, Act.pure, Act.pick, Act.det]

theorem fifo_noLoop : ∀ β (c : Net β), (fifo β c).NoLoop := by
  intro β c
  cases c with
  | send d => simp [fifo, Act.NoLoop, Act.modify, Act.pure, Act.det]
  | pending => simp [fifo, Act.NoLoop, Act.get, Act.pure, Act.det]
  | recv =>
    refine ⟨by simp [Act.NoLoop, Act.get, Act.det], fun n => ?_⟩
    cases n <;> simp [Act.NoLoop, Act.set, Act.pure, Act.pick, Act.det]

/-- The FIFO model is searchable. -/
theorem fifo_searchable : Searchable (Handler.at net fifo) wacts where
  handlerListed := fun β c => Act.listed_zoom _ _ (fifo_listed₀ β c)
  handlerNoLoop := fun β c => Act.noLoop_zoom _ _ (fifo_noLoop β c)
  actsListed := wacts_listed
  actsNoLoop := bag_searchable.actsNoLoop

/-- **The validator answers on the log of every execution of `requeue` under `retry`, and does
not reject it**, with the closure of the hidden reach: the driver theorem over attempts, about
the validator, with no bound on the failed attempts in a row. Any fuel will do. -/
theorem requeue_answered {w : World} {atts : List (Attempt Lab Wire St NetOp)}
    {o₁ : AState World} (hs : Steps (netAttempt (retry _) requeue) (.live w) atts o₁) (n : Nat) :
    ∃ res, acheck (rotH.closerFin 0 orbits) n (Handler.at net fifo) wireM netN wacts view [w]
        (logOf atts) = some res ∧ ∃ o₂, res.Has o₂ ∧ aGap (Prog.World Eq) o₁ o₂ :=
  attempts_answered_fin (hsim_world requeue_hsim) wireM (fun l => psim_world Eq (acts l))
    (fun _ _ hR => hR.1) netN requeue_gap fifo_searchable Member.dec_complete rot_covers
    (fun _ => rfl) ⟨rfl, rfl⟩ hs n

/-- For this model and hidden step, safe is never rejected, for every driver and harness. -/
theorem fifo_rot_safeF_iff {τ : Type} (rc : Recover Net (St × τ) Unit) (h : Handler Net τ Unit)
    (w : St × τ) (front : List World) :
    SafeF (netAttempt rc h) (Explains (Reach rotH.rel) (Handler.at net fifo) wireM netN wacts
        view) w (· ∈ front) ↔
      ∀ atts o₁, Steps (netAttempt rc h) (.live w) atts o₁ →
        ∀ n, ∃ res, acheck (rotH.closerFin 0 orbits) n (Handler.at net fifo) wireM netN wacts
          view front (logOf atts) = some res ∧ res.isRejected = false :=
  safeF_iff_never_rejected_fin fifo_searchable Member.dec_complete rot_covers fun _ => rfl

/-! ### An execution with two failed attempts in a row -/

/-- A `deliver` that timed out: a failed attempt that rotated the queue. -/
theorem requeue_deliver_fails (tok : St) (n : List Nat) :
    netAttempt (retry _) requeue (.live (tok, n)) (.failed .deliver) (.live (tok, rot n)) := by
  have h : RunL (Handler.at (Lens.snd St (List Nat)) requeue) (.op Net.recv) ((tok, n) : World)
      [] (.err () (tok, rot n)) := by
    refine RunL.op (o := .err () (tok, rot n)) ?_
    exact (Act.run_zoom _ _ _ _).2 ⟨.err () (rot n), requeue_recv_fails n, rfl⟩
  exact ⟨[], (), (tok, rot n), RunL.bindErr h, rfl, rfl⟩

/-- Two timed-out `deliver`s, then a `deliver` of the message that is now oldest. -/
theorem cycle_execution :
    Steps (netAttempt (retry _) requeue) (.live (⟨none⟩, [0, 1, 2]))
      [.failed .deliver, .failed .deliver, .line ⟨.deliver, [.got 2], none⟩]
      (.live (⟨some 2⟩, [0, 1])) := by
  have hw : WStep (Handler.at net requeue) wireM wacts view (⟨none⟩, [2, 0, 1])
      ⟨.deliver, [.got 2], none⟩ (⟨some 2⟩, [0, 1]) :=
    step_of_lineEnds (n := 0) (by decide +kernel)
  exact Steps.step (s₁ := .live (⟨none⟩, [1, 2, 0])) (requeue_deliver_fails ⟨none⟩ [0, 1, 2])
    (Steps.step (s₁ := .live (⟨none⟩, [2, 0, 1])) (requeue_deliver_fails ⟨none⟩ [1, 2, 0])
      (Steps.step (s₁ := .live (⟨some 2⟩, [0, 1]))
        (show netAttempt (retry _) requeue (.live (⟨none⟩, [2, 0, 1]))
          (.line ⟨.deliver, [.got 2], none⟩) (.live (⟨some 2⟩, [0, 1])) from hw)
        (Steps.refl _)))

/-- The FIFO model with no hidden step rejects its log. -/
theorem cycle_log_rejected :
    acheck Closer.id 0 (Handler.at net fifo) wireM netN wacts view [(⟨none⟩, [0, 1, 2])]
      (logOf [.failed .deliver, .failed .deliver, .line ⟨.deliver, [.got 2], none⟩]) =
        some (.states []) := by
  decide +kernel

/-- **A bounded closure does not settle it**: with one rotation per gap the log is rejected
too. The bound has to follow the failed attempts in a row. -/
theorem cycle_log_rejected_K1 :
    (acheck (rotH.closerK 0 1) 0 (Handler.at net fifo) wireM netN wacts view
      [(⟨none⟩, [0, 1, 2])]
      (logOf [.failed .deliver, .failed .deliver, .line ⟨.deliver, [.got 2], none⟩])).map
        AEnd.isRejected = some true := by
  decide +kernel

/-- **The closure of the reach accepts it**, with no bound: the instance of `requeue_answered`
for `cycle_execution`, computed. -/
theorem cycle_log_accepted :
    (acheck (rotH.closerFin 0 orbits) 0 (Handler.at net fifo) wireM netN wacts view
      [(⟨none⟩, [0, 1, 2])]
      (logOf [.failed .deliver, .failed .deliver, .line ⟨.deliver, [.got 2], none⟩])).map
        AEnd.isRejected = some false := by
  decide +kernel

end Composed.Examples.NetEffect
