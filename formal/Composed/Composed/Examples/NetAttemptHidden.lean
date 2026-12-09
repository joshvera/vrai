import Composed.Examples.NetAttempt

/-!
# Example: failed attempts that are not atomic

A driver that the theorem over good runs admitted and the theorem over attempts does not, and
the two ways to make it one that is never rejected.

* `leaky` simulates the bag on good outcomes (`leaky_hsim`), and its `send` can time out after
  the message went out (`leaky_send_fails_dirty`). A harness that goes on after that failure
  (`retry`) has an execution, a failed `pass` and then an honest `deliver`
  (`leaky_execution`), whose log the bag rejects (`leaky_log_rejected`). So `leaky` is not safe
  for the initial frontier (`leaky_unsafe`), the validator does not accept every log of it
  (`leaky_some_log_rejected`), its failures are not atomic (`leaky_not_fsim`), and no relation
  makes it a simulating driver under `retry`, between states or between states and frontiers
  (`leaky_no_sim`, `leaky_no_fclosed`).
* The same driver under a harness that ends the log at every failure (`halt`) owes nothing for
  its failures (`fsim_none`): the timed-out send is a partial line (`leaky_halt_execution`),
  the bag accepts it (`leaky_halt_accepted`), and no log of it is rejected (`leaky_halt`).
* The same driver against the bag with a hidden step, a message appears in flight (`appears`):
  its failures are matched by hidden steps (`leaky_fsim_appears`), so the bag with `appears`
  between entries explains every log of it (`leaky_hidden`). This is a statement about
  `Explains`. No closer for `Reach appears` answers (`appears_no_closer`), so it says nothing
  about a validator.
* **About the validator, bounded.** The actions send to node 0 or 1 only, so a failed attempt
  of `leaky` changed nothing or is one step of `appearsH`, which has two successors
  (`leaky_skip`, from `skip_world_site` and `leaky_err`). With at most `k` failed attempts in a
  row the validator with the closure `appearsH.closerK m k` answers, with any fuel, and does
  not reject (`leaky_bounded`); for every execution some bound will do
  (`leaky_hidden_accepted`); the log the plain validator rejects is accepted with one hidden
  step (`leaky_log_accepted_hidden`).
* A harness that goes on after operations returned is in `NetAttemptOps.lean`.
-/

namespace Composed.Examples.NetEffect

open Composed.Prog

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
        (.live (⟨some 0⟩, [1])) from ⟨[], (), (⟨none⟩, [1]), leaky_pass_site.runL, rfl, rfl⟩)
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

/-- **`leaky` under `retry` is not safe** for the frontier the validator starts from: the model
does not explain every log it writes. -/
theorem leaky_unsafe :
    ¬ SafeF (netAttempt (retry _) leaky) (Explains Eq (Handler.at net bag) wireM netN wacts view)
      (⟨some 0⟩, []) (· ∈ [((⟨some 0⟩, []) : World)]) := fun hsafe => by
  have := safeF_not_rejected hsafe leaky_execution leaky_log_rejected
  cases this

/-- So the validator rejects some log of it, at some fuel (`bag_safeF_iff`; the log is
`leaky_log_rejected`). -/
theorem leaky_some_log_rejected :
    ¬ ∀ atts o₁, Steps (netAttempt (retry _) leaky) (.live (⟨some 0⟩, [])) atts o₁ →
      ∀ n, ∃ res, acheck Closer.id n (Handler.at net bag) wireM netN wacts view
        [((⟨some 0⟩, []) : World)] (logOf atts) = some res ∧ res.isRejected = false :=
  fun h => leaky_unsafe ((bag_safeF_iff (retry _) leaky _ _).2 h)

/-- **No relation makes `leaky` a simulating driver under `retry`**: whatever relates the
initial states, the simulation fails on good outcomes or on failed ones. `HSim` alone holds
(`leaky_hsim`). -/
theorem leaky_no_sim (R : List Nat → List Nat → Prop) (hR : R [] []) (hh : HSim R leaky bag) :
    ¬ FSim (fun _ => true) R Eq leaky := fun hf =>
  leaky_unsafe (sim_safeF (hsim_world hh) wireM (fun l => psim_world R (acts l))
    (fun _ _ hR => hR.1) netN Pre.eq (skip_world_eq hf acts) ⟨rfl, hR⟩
    (List.mem_singleton_self _))

/-- No relation between states and frontiers that every attempt keeps relates the initial
state to the initial frontier either (`safeF_iff`): this is the exact condition, and it fails
at the failed `pass`. -/
theorem leaky_no_fclosed (Q : World → (World → Prop) → Prop)
    (hQ : FClosed (retry _) (Handler.at net leaky) wireM netN wacts view Eq (Handler.at net bag)
      wacts view Q) : ¬ Q (⟨some 0⟩, []) (· ∈ [((⟨some 0⟩, []) : World)]) :=
  fun hq => leaky_unsafe (hQ.safeF hq)

/-! ### The same driver, with the log ended at the failure -/

/-- Under the harness that ends the log at every failure, the timed-out send is a partial
line. -/
theorem leaky_halt_execution :
    Steps (netAttempt (halt _) leaky) (.live (⟨some 0⟩, []))
      [.abort (.pass 0) [] (some (.send 1))] .aborted :=
  Steps.step (s₁ := .aborted)
    (show netAttempt (halt _) leaky (.live (⟨some 0⟩, []))
      (.abort (.pass 0) [] (some (.send 1))) .aborted from
        ⟨[], (⟨none⟩, [1]), rfl, Or.inl ⟨(), leaky_pass_site⟩⟩) (Steps.refl _)

/-- The bag accepts it: `pass 0` can arrive at its send. -/
theorem leaky_halt_accepted :
    acheck Closer.id 0 (Handler.at net bag) wireM netN wacts view [(⟨some 0⟩, [])]
      (logOf [.abort (.pass 0) [] (some (.send 1))]) = some .aborted := by
  decide +kernel

/-- **No log of `leaky` under `halt` is rejected**: `HSim` is the whole obligation when the
harness goes on after no failure. -/
theorem leaky_halt {w : World} {atts : List (Attempt Lab Wire St NetOp)} {o₁ : AState World}
    (hs : Steps (netAttempt (halt _) leaky) (.live w) atts o₁) {n : Nat} {res : AEnd World}
    (hv : acheck Closer.id n (Handler.at net bag) wireM netN wacts view [w] (logOf atts) =
      some res) : res.isRejected = false := by
  obtain ⟨o₂, hh, -⟩ := bag_attempts leaky_hsim (fsim_none Eq Eq leaky) ⟨rfl, rfl⟩ hs hv
  exact Bool.eq_false_iff.2 fun hrej => AEnd.isRejected_iff.1 hrej o₂ hh

/-! ### The same driver, against the bag with a hidden step

The timed-out send left a message in flight. A model in which a message can appear in flight
by a hidden step matches that failure, so the condition on failed attempts holds with the gap
`Reach appears` in place of `Eq`. -/

/-- A message appears in flight. -/
def appears (n n' : List Nat) : Prop := ∃ d, n' = n ++ [d]

/-- The sends of the operation are of messages in `P`. -/
def sendsIn (P : Nat → Prop) : (β : Type) → Net β → Prop
  | _, .send d => P d
  | _, _ => True

/-- **A failed operation of `leaky` changed nothing, or is a send that left its message in
flight.** -/
theorem leaky_err {P : Nat → Prop} {β : Type} {c : Net β} (hc : sendsIn P β c)
    {n n' : List Nat} {e : Unit} (ho : (leaky β c).Run n (.err e n')) :
    n' = n ∨ ∃ d, P d ∧ n' = n ++ [d] := by
  cases c with
  | send d =>
    obtain ⟨ok, -, ho⟩ := Act.run_pick_bind.1 ho
    cases ok
    · have : n' = n ++ [d] := by
        simpa [Act.run_bind, Act.modify, Act.run_det, Act.run_fail, eq_comm] using ho
      exact Or.inr ⟨d, hc, this⟩
    · simp [bag, Act.run_bind, Act.modify, Act.run_det, Act.run_pure] at ho
  | pending => exact (fifo_no_err (c := Net.pending) ho).elim
  | recv =>
    obtain ⟨_, rfl, h⟩ := totalFifo_fsim (fun _ => true) _ Net.recv n n e n' rfl rfl ho
    exact Or.inl h

/-- **`leaky`'s failures are matched by hidden steps of the model**: the simulation on failed
outcomes, with `G₂ := Reach appears`. With `G₂ := Eq` it fails (`leaky_not_fsim`). -/
theorem leaky_fsim_appears (keep : Unit → Bool) : FSim keep Eq (Reach appears) leaky := by
  intro β c s₁ s₂ e s₁' hR hk ho
  subst hR
  rcases leaky_err (P := fun _ => True) (by cases c <;> trivial) ho with rfl | ⟨d, -, rfl⟩
  · exact ⟨_, Reach.refl _, rfl⟩
  · exact ⟨_, Reach.step ⟨d, rfl⟩ (Reach.refl _), rfl⟩

/-- **The driver theorem over attempts, with failures matched by hidden steps.** The bag with
`appears` between entries explains the log of every execution of `leaky` under `retry`, and
stands where the driver does. -/
theorem leaky_hidden {w : World} {atts : List (Attempt Lab Wire St NetOp)} {o₁ : AState World}
    (hs : Steps (netAttempt (retry _) leaky) (.live w) atts o₁) :
    ∃ o₂, HSteps (aGap (Prog.World (Reach appears)))
        (AStep (Handler.at net bag) wireM netN wacts view) (.live w) (logOf atts) o₂ ∧
      aGap (Prog.World Eq) o₁ o₂ :=
  attempts_sim (hsim_world leaky_hsim) wireM (fun l => psim_world Eq (acts l))
    (fun _ _ hR => hR.1) netN (pre_world (pre_reach appears))
    (skip_world Reach.refl (leaky_fsim_appears _) acts) ⟨rfl, rfl⟩ hs

/-! ### The validator: a bounded number of hidden steps

No closer for the gap `Reach appears` answers on a frontier that is not empty: the gap reaches
states with networks of every length, and a closer lists them (`appears_no_closer`). So about
the validator the statement is for a bounded gap, and for a hidden step with finitely many
successors: a message to node 0 or node 1 appears (`appearsH`). The actions send no other
message, so every failed attempt of `leaky` is such a step or none (`leaky_skip`). -/

/-- **No closer for `Reach appears` in the world says ok on a frontier that is not empty.** The
validator with such a closer never answers, so a statement about its answers would be empty. -/
theorem appears_no_closer (C : Closer World (Prog.World (Reach appears))) {w : World}
    {front : List World} (hw : w ∈ front) : C.ok front = false := by
  cases hok : C.ok front with
  | false => rfl
  | true =>
    exfalso
    have reach : ∀ k, Reach appears w.2 (w.2 ++ List.replicate k 0) := by
      intro k
      induction k with
      | zero => simpa using Reach.refl _
      | succ k ih =>
        refine Reach.trans ih (Reach.step ⟨0, ?_⟩ (Reach.refl _))
        simp [List.replicate_succ', List.append_assoc]
    have bound : ∀ (L : List World), ∃ B, ∀ x ∈ L, x.2.length ≤ B := by
      intro L
      induction L with
      | nil => exact ⟨0, fun _ h => nomatch h⟩
      | cons a L ih =>
        obtain ⟨B, hB⟩ := ih
        refine ⟨max B a.2.length, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Nat.le_max_right _ _
        · exact Nat.le_trans (hB x hx) (Nat.le_max_left _ _)
    obtain ⟨B, hB⟩ := bound (C.list front)
    have hm := C.exact' hok hw
      (show Prog.World (Reach appears) w (w.1, w.2 ++ List.replicate (B + 1) 0)
        from ⟨rfl, reach (B + 1)⟩)
    have := hB _ hm
    simp at this
    omega

/-- A message to node 0 or to node 1 appears in flight: a hidden step the validator can run. -/
def appearsH : Hidden World where
  rel w w' := w'.1 = w.1 ∧ ∃ d, d < 2 ∧ w'.2 = w.2 ++ [d]
  next _ w := [(w.1, w.2 ++ [0]), (w.1, w.2 ++ [1])]
  gave _ _ := false
  mem := Member.dec
  sound := fun {_ w w'} h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨rfl, 0, by decide, rfl⟩
    · cases List.mem_singleton.1 h
      exact ⟨rfl, 1, by decide, rfl⟩
  exact := fun {_ w w'} _ ⟨h₁, d, hd, h₂⟩ => by
    have hw : w' = (w.1, w.2 ++ [d]) := Prod.ext h₁ h₂
    match d, hd, hw with
    | 0, _, hw => exact hw ▸ List.mem_cons_self ..
    | 1, _, hw => exact hw ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)
  mono := fun _ h => h
  cong := fun he hr => ⟨_, he ▸ hr, rfl⟩

/-- Its steps are steps of `appears` on the network. -/
theorem appearsH_appears {w w' : World} (h : appearsH.rel w w') :
    Prog.World appears w w' :=
  let ⟨h₁, d, _, h₂⟩ := h
  ⟨h₁.symm, d, h₂⟩

/-- The actions send to node 0 or node 1 only. -/
theorem acts_sendsIn : ∀ l, OpsSat (sendsIn (· < 2)) (acts l) := by
  intro l
  cases l with
  | pass i =>
    refine ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨?_, fun r => ?_⟩⟩⟩⟩
    · show 1 - i < 2
      omega
    · rcases r with _ | ⟨⟨⟩⟩ <;> exact trivial
  | deliver => exact ⟨trivial, fun _ => trivial⟩

/-- **Every failed attempt of `leaky` under `retry` leaves the world as it was, or with one
more message to node 0 or node 1 in flight** (`skip_world_site`: it is one failed operation of
the action). -/
theorem leaky_skip {w w' : World} (h : Skip (retry _) (Handler.at net leaky) wacts w w') :
    w' = w ∨ appearsH.rel w w' := by
  rcases skip_world_site (acts := acts) acts_sendsIn h with rfl | ⟨e, β, c, -, hc, h₁, ho⟩
  · exact Or.inl rfl
  · rcases leaky_err hc ho with h₂ | ⟨d, hd, h₂⟩
    · exact Or.inl (Prod.ext h₁ h₂)
    · exact Or.inr ⟨h₁, d, hd, h₂⟩

/-- A failed attempt that changed nothing or made one step of `appearsH` is matched by at most
one step of `appearsH` of the model, from the same world. -/
theorem gapSim_appearsH {skip : World → World → Prop}
    (h : ∀ w w', skip w w' → w' = w ∨ appearsH.rel w w') :
    GapSim (Prog.World Eq) skip (ReachK appearsH.rel 1) := by
  rintro w w' v ⟨h₁, h₂⟩ hsk
  have hwv : w = v := Prod.ext h₁ h₂
  subst hwv
  rcases h w w' hsk with rfl | hr
  · exact ⟨_, ReachK.refl _ _, rfl, rfl⟩
  · exact ⟨w', ReachK.step hr (ReachK.refl _ _), rfl, rfl⟩

/-- **The validator answers on every log of `leaky` under `retry`, and does not reject it**,
with a closure of at most `k` hidden steps for an execution with at most `k` failed attempts in
a row: the driver theorem over attempts, about the validator. Any fuel will do. -/
theorem leaky_bounded {k : Nat} {w : World} {atts : List (Attempt Lab Wire St NetOp)}
    {o₁ : AState World} (hk : failsLe k 0 atts = true)
    (hs : Steps (netAttempt (retry _) leaky) (.live w) atts o₁) (n m : Nat) :
    ∃ res, acheck (appearsH.closerK m k) n (Handler.at net bag) wireM netN wacts view [w]
        (logOf atts) = some res ∧ ∃ o₂, res.Has o₂ ∧ aGap (Prog.World Eq) o₁ o₂ := by
  obtain ⟨res, hres⟩ := acheck_answers_closerK (N := netN) (view := view) (n := n)
    bag_searchable (Hd := appearsH) (fun _ _ => rfl) m k (logOf atts) [w]
  exact ⟨res, hres, acheck_attemptsK (hsim_world leaky_hsim) wireM
    (fun l => psim_world Eq (acts l)) (fun _ _ hR => hR.1) netN
    (gapSim_appearsH fun _ _ => leaky_skip) (by omega) _ hk ⟨rfl, rfl⟩ hs hres⟩

/-- So every log of `leaky` under `retry` is accepted by the validator with some bound on the
hidden steps: the number of its attempts will do. -/
theorem leaky_hidden_accepted {w : World} {atts : List (Attempt Lab Wire St NetOp)}
    {o₁ : AState World} (hs : Steps (netAttempt (retry _) leaky) (.live w) atts o₁)
    (n m : Nat) :
    ∃ res, acheck (appearsH.closerK m atts.length) n (Handler.at net bag) wireM netN wacts view
        [w] (logOf atts) = some res ∧ res.isRejected = false := by
  obtain ⟨res, hres, o₂, hh, -⟩ := leaky_bounded (k := atts.length) (failsLe_length atts 0 (by omega)) hs n m
  exact ⟨res, hres, Bool.eq_false_iff.2 fun hrej => AEnd.isRejected_iff.1 hrej o₂ hh⟩

/-- The log the plain validator rejects (`leaky_log_rejected`) is accepted with one hidden step
per gap: the instance of `leaky_bounded` for `leaky_execution`, computed. -/
theorem leaky_log_accepted_hidden :
    (acheck (appearsH.closerK 0 1) 0 (Handler.at net bag) wireM netN wacts view
      [(⟨some 0⟩, [])] (logOf [.failed (.pass 0), .line ⟨.deliver, [.got 1], none⟩])).map
        AEnd.isRejected = some false := by
  decide +kernel

end Composed.Examples.NetEffect
