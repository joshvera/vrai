import Composed.EffectReplay
import Composed.EffectKeyed
import Composed.EffectHidden
import Composed.EffectAbort
import Composed.EffectSubstHidden

/-!
# Example: one proof, two networks, a driver theorem, replayed logs

The token-passing system of `Examples/Net.lean`, with the network as a user effect `Net`. The
workload (`pass`, `deliver`, `drain`) runs over its own state `St`, which holds only the token;
the network's messages in flight are the handler's state `List Nat`. The two meet in the world
`St × List Nat` (`inWorld`, `Handler.at`), so the workload cannot read or write the network: it
asks with `pending` instead.

* The network has a specification (`contract`) and two handlers: `bag`, which delivers any
  message in flight, and `fifo`, which delivers the oldest. Both refine the contract, so the
  invariant is proved once (`pass_inv`, `deliver_inv`, `drain_inv`) and holds under either
  handler (`pass_safe`, `deliver_safe`, `drain_safe`).
* `Refines` is safety only. `bag_covers_fifo` and `fifo_not_covers_bag` say which handler keeps
  the other's behaviours.
* `bag_driver`: a log written by a network driver that simulates the bag network is never
  rejected by the bag model (`verdict_accepts`); `bag_driver_accepted`: it is accepted with
  enough fuel (`driver_accepted`). `fifo_driver` is a FIFO network; `flakyFifo_driver` is one
  whose harness may also fail, which ends no line and so needs no counterpart in the model.
* The limits of the line format: `no_line` (an op followed by a blocked op) and `stranded` (a
  harness failure after a logged op) are runs no line describes. `stranded` failed at the
  receive (`stranded_site`), and has an **abort line** with reason `harness` and that operation
  (`stranded_abort`), accepted from any simulating driver (`bag_driver_aborted`), also when the
  harness fails after the last op (`abort_at_end`) or is stopped before an op
  (`sendRecv_cancelled`); the log ends there, as a verdict (`entry_after_abort`). An abort line
  with no operation is accepted only with the attempted operation, as the entry for a first
  operation that failed and may have changed the implementation (`zero_op_harness_end`,
  `zero_op_no_at_rejected`). Two events have no abort line by design: an action with no
  operation whose harness failed before the line (`idle_harness_rejected`; the first-operation
  rule applies, `idle_rollback`) and a stop between operations that does not name the next one
  (`mid_action_no_at`). The reasons `workload` and `notEnabled` are reports, never accepted.
  The validator says whether a report is an error of the model: `workload_fault`,
  `sendBoom_fault` (the model fails, under a driver whose operations can fail),
  `sendBoom_harness_at_end`, `recv2_notEnabled` (the model blocks after an op, against the
  commit rule), `harness_blocks_flagged` (the same error, reported on an accepted `harness`
  line), and `sendRecv_notEnabled` (the model is enabled: an error of the driver).
* `NotEnabled` has a driver obligation, `NESim`. Without it the verdict depends on the word
  the harness writes (`label_dependence`). A polling driver meets it (`pollFifo_nesim`), and
  its `NotEnabled` after an op is a model error whenever the validator answers
  (`recv2_poll_fault`); `bag_driver_conforming`: a driver that meets `HSim` and `NESim` is
  never rejected at a failed run. With hidden steps the obligation asks the driver to wait
  (`wiPoll_nesim`, `wiPoll_not_nesim_hid`).
* After a failed first op that changed nothing the workload's state is put back and the log
  goes on (`flaky_rollback`, `log_continues`); with hidden steps before operations the state is
  a gap away (`rollback_needs_gap`, `flaky_rollback_hid`). `countFifo` is a driver with its own
  state.
* Hidden steps: with `deliver` hidden, a log of two passes is accepted only through the closure
  (`hidden_log`), `bag_driver_hidden` is the driver theorem, and `hidden_abort` closes the
  frontier before an abort line. A hidden retransmission has unbounded reach: the unbounded
  verdict never answers and the bounded one rejects (`dup_rejected`).
* Hidden steps inside an action: a network with a wire and an inbox, and a hidden move between
  them. A send, a move and a receive in one line are rejected when the frontier is closed
  between lines only (`wi_rejected_between`) and accepted when it is closed before every op
  (`wi_accepted`). A move between an action's last op and the line's observation is rejected
  unless the frontier is also closed before the observation (`obs_after_hidden_rejected`,
  `obs_after_hidden_accepted`). `wi_driver_hidden` is the driver theorem and
  `wi_driver_hidden_accepted` its form with fuel; `flush_sim` is a driver whose one background
  step is any number of the model's, `move2_sim` one whose step is at most two, which the
  bounded verdict covers. `wi_abort`, `wi_notEnabled`: abort lines with hidden steps inside
  actions; `wi_driver_hidden_aborted`, `wi_driver_hidden_abort_found`: the driver theorem for
  them, and its form with fuel.
* One network per node (`Keyed Nat Net`): `keyed_bag_driver`, with the unkeyed obligation
  `HSim R h bag`, and the per-node frame `kdeliver_frame`. Keyed worlds have no decidable
  equality; the hidden-step verdict runs on them with `Member.never` (`keyed_hidden_log`,
  `keyed_bag_driver_hidden`), and so does the abort check (`keyed_bag_driver_aborted`). With a
  test up to the nodes in use (`KEq`, `khid`) the closure keeps one world per class
  (`keyed_dedup`, `keyed_closure_pairwise`) and the unbounded verdict answers where hidden steps
  do not terminate
  (`keyed_ring_saturates`, `keyed_ring_driver`).
* The commit rule excludes `no_line` and names `stranded` as the only other ending:
  `EffectCommit.lean` (`committed_extends`, `driver_commit`) and `Examples/NetCommit.lean`.
* `wire_log` replays a three-line log under `bag`.
* Errors are results: `send` returns `Except NetErr Unit`, and the workload handles a dropped
  send by keeping the token. A lossy network (`lossy`) refines the same contract, so the same
  proofs cover it, and its dropped sends replay as ordinary, well-ended lines.
-/

namespace Composed.Examples.NetEffect

open Composed.Prog

/-- The workload's state: who holds the token. -/
structure St where
  tok : Option Nat
  deriving DecidableEq

/-- What a network operation can report as its result. -/
inductive NetErr where
  | dropped
  deriving DecidableEq

/-- The network's signature. A send may be dropped; the sender is told, as a result. -/
inductive Net : Type → Type where
  | send (dst : Nat) : Net (Except NetErr Unit)
  | recv : Net Nat
  | pending : Net Bool

/-- The contract, over the messages in flight: `send` adds its message, or reports it dropped and
changes nothing; `recv` may return any message in flight, and removes it; `pending` says whether
any is in flight. -/
def contract : OpSpec Net (List Nat) Unit
  | _, .send d, Q, _, n => Q (.ok ()) (n ++ [d]) ∧ ∀ e, Q (.error e) n
  | _, .recv, Q, _, n => ∀ d, d ∈ n → Q d (n.erase d)
  | _, .pending, Q, _, n => Q (!n.isEmpty) n

/-- Any message in flight can be delivered. -/
def bag : Handler Net (List Nat) Unit
  | _, .send d => Act.bind (Act.modify fun n => n ++ [d]) fun _ => Act.pure (.ok ())
  | _, .recv => Act.bind Act.get fun n =>
      Act.bind (Act.pick (.list n)) fun d =>
      Act.bind (Act.set (n.erase d)) fun _ => Act.pure d
  | _, .pending => Act.bind Act.get fun n => Act.pure (!n.isEmpty)

/-- Only the oldest message in flight can be delivered. -/
def fifo : Handler Net (List Nat) Unit
  | _, .send d => Act.bind (Act.modify fun n => n ++ [d]) fun _ => Act.pure (.ok ())
  | _, .recv => Act.bind Act.get fun n =>
      match n with
      | [] => Act.pick (.list [])
      | d :: rest => Act.bind (Act.set rest) fun _ => Act.pure d
  | _, .pending => Act.bind Act.get fun n => Act.pure (!n.isEmpty)

theorem bag_refines : Refines bag contract := by
  intro β c Q Er n h
  cases c with
  | send d => simpa only [bag, contract, Act.wlp_bind, Act.wlp_modify, Act.wlp_pure] using h.1
  | recv =>
    simp only [bag, Act.wlp_bind, Act.wlp_get, Act.wlp_pick, Dom.mem_list, Act.wlp_set,
      Act.wlp_pure]
    exact h
  | pending => simpa only [bag, contract, Act.wlp_bind, Act.wlp_get, Act.wlp_pure] using h

theorem fifo_refines : Refines fifo contract := by
  intro β c Q Er n h
  cases c with
  | send d => simpa only [fifo, contract, Act.wlp_bind, Act.wlp_modify, Act.wlp_pure] using h.1
  | recv =>
    cases n with
    | nil => simp [fifo]
    | cons d rest =>
      simp only [fifo, Act.wlp_bind, Act.wlp_get, Act.wlp_set, Act.wlp_pure]
      have := h d (List.mem_cons_self ..)
      simpa using this
  | pending => simpa only [fifo, contract, Act.wlp_bind, Act.wlp_get, Act.wlp_pure] using h

/-- A network that may drop a send, and says so. -/
def lossy : Handler Net (List Nat) Unit
  | _, .send d => Act.bind (Act.pick (.list [true, false])) fun ok =>
      if ok then bag _ (.send d) else Act.pure (.error .dropped)
  | _, .recv => bag _ .recv
  | _, .pending => bag _ .pending

theorem lossy_refines : Refines lossy contract := by
  intro β c Q Er n h
  cases c with
  | send d =>
    simp only [lossy, Act.wlp_bind, Act.wlp_pick, Dom.mem_list]
    intro ok hok
    cases ok
    · simpa only [Bool.false_eq_true, ↓reduceIte, Act.wlp_pure] using h.2 .dropped
    · exact bag_refines _ (.send d) Q Er n h
  | recv => exact bag_refines _ .recv Q Er n h
  | pending => exact bag_refines _ .pending Q Er n h

/-! ## The workload -/

/-- Node `i` gives up the token and sends it to the other node; if the send is dropped, node `i`
keeps the token. -/
def pass (i : Nat) : Prog Net St Unit Unit :=
  .bind (.act Act.get) fun s =>
  .bind (.act (Act.assume (s.tok = some i))) fun _ =>
  .bind (.act (Act.set ⟨none⟩)) fun _ =>
  .bind (.op (.send (1 - i))) fun
    | .ok () => .act (Act.pure ())
    | .error _ => .act (Act.set ⟨some i⟩)

/-- A message is delivered, and its destination holds the token. -/
def deliver : Prog Net St Unit Unit :=
  .bind (.op .recv) fun d =>
  .act (Act.set ⟨some d⟩)

/-- Deliver until nothing is in flight: a loop that asks the network, not its state. -/
def drain : Prog Net St Unit Unit :=
  .loop (fun _ =>
    .bind (.op .pending) fun b =>
    if b then .bind deliver fun _ => .act (Act.pure (.inl ()))
    else .act (Act.pure (.inr ()))) ()

/-! ## One proof, any refining network -/

/-- The world: the workload's state and the network's. -/
abbrev World := St × List Nat

/-- The network, placed in the world. -/
abbrev net : Lens World (List Nat) := Lens.snd St (List Nat)

/-- Every node named, held or in flight, is node 0 or node 1. -/
def Inv (w : World) : Prop := (∀ t, w.1.tok = some t → t < 2) ∧ ∀ d, d ∈ w.2 → d < 2

/-- The specification the workload is proved against. -/
abbrev spec : OpSpec Net World Unit := OpSpec.at net contract

theorem pass_inv (i : Nat) (w : World) (hw : Inv w) :
    Prog.wlp spec (inWorld (List Nat) (pass i)) (fun _ => Inv) (fun _ _ => False) w := by
  obtain ⟨⟨tok⟩, n⟩ := w
  obtain ⟨ht, hn⟩ := hw
  simp only [pass, Prog.lift]
  simp only [Prog.wlp, Act.wlp_zoom, Act.wlp_get, Act.wlp_assume, Act.wlp_set]
  simp only [Lens.fst]
  intro htok
  refine ⟨_, _, ?_, fun _ _ h => h, fun _ _ h => h⟩
  simp only [spec, OpSpec.at, contract, Lens.snd]
  refine ⟨?_, fun _ => ?_⟩
  · simp only [Prog.lift, Prog.wlp, Act.wlp_zoom, Act.wlp_pure, Inv]
    refine ⟨fun t ht => (nomatch ht), fun d hd => ?_⟩
    rcases List.mem_append.1 hd with hd | hd
    · exact hn d hd
    · simp only [List.mem_singleton] at hd; omega
  · simp only [Prog.lift, Prog.wlp, Act.wlp_zoom, Act.wlp_set]
    simp only [Inv]
    refine ⟨fun t h' => ?_, hn⟩
    cases h'
    exact ht i htok

theorem deliver_inv (w : World) (hw : Inv w) :
    Prog.wlp spec (inWorld (List Nat) deliver) (fun _ => Inv) (fun _ _ => False) w := by
  obtain ⟨⟨tok⟩, n⟩ := w
  obtain ⟨_, hn⟩ := hw
  simp only [deliver, Prog.lift, Prog.wlp]
  refine ⟨_, _, ?_, fun _ _ h => h, fun _ _ h => h⟩
  simp only [spec, OpSpec.at, contract, Lens.snd]
  intro d hd
  simp only [Act.wlp_zoom, Act.wlp_set]
  simp only [Lens.fst, Inv]
  refine ⟨fun t ht => ?_, fun d' hd' => hn d' (List.mem_of_mem_erase hd')⟩
  cases ht
  exact hn d hd

theorem drain_inv (w : World) (hw : Inv w) :
    Prog.wlp spec (inWorld (List Nat) drain) (fun _ => Inv) (fun _ _ => False) w := by
  refine ⟨fun _ => Inv, hw, fun _ w' hI => ?_⟩
  simp only [Prog.lift, Prog.wlp]
  refine ⟨_, _, ?_, fun _ _ h => h, fun _ _ h => h⟩
  simp only [spec, OpSpec.at, contract, Lens.snd]
  split
  · simp only [Prog.lift, Prog.wlp, Act.wlp_zoom, Act.wlp_pure, Act.sumPost]
    exact deliver_inv _ hI
  · simp only [Prog.lift]
    simp only [Prog.wlp, Act.wlp_zoom, Act.wlp_pure, Act.sumPost]
    simpa [Lens.fst] using hI

/-- **One proof, any refining network.** -/
theorem pass_safe {h : Handler Net (List Nat) Unit} (hr : Refines h contract) (i : Nat) :
    Act.Triple Inv (handle (Handler.at net h) (inWorld (List Nat) (pass i))) (fun _ => Inv)
      (fun _ _ => False) :=
  fun w hw => soundness (Handler.refines_at net hr) _ _ _ w (pass_inv i w hw)

theorem deliver_safe {h : Handler Net (List Nat) Unit} (hr : Refines h contract) :
    Act.Triple Inv (handle (Handler.at net h) (inWorld (List Nat) deliver)) (fun _ => Inv)
      (fun _ _ => False) :=
  fun w hw => soundness (Handler.refines_at net hr) _ _ _ w (deliver_inv w hw)

theorem drain_safe {h : Handler Net (List Nat) Unit} (hr : Refines h contract) :
    Act.Triple Inv (handle (Handler.at net h) (inWorld (List Nat) drain)) (fun _ => Inv)
      (fun _ _ => False) :=
  fun w hw => soundness (Handler.refines_at net hr) _ _ _ w (drain_inv w hw)

example (i : Nat) := pass_safe bag_refines i
example := drain_safe fifo_refines

/-! ## Which network keeps which behaviours -/

theorem fifo_within_bag : Within fifo bag := by
  intro β c n o ho
  cases c with
  | send d => exact ho
  | pending => exact ho
  | recv =>
    simp only [fifo, Act.run_get_bind] at ho
    cases n with
    | nil => simp [Act.run_pick, Dom.Mem] at ho
    | cons d rest =>
      have ho' : o = .ok d rest := by
        simpa [Act.run_bind, Act.run_set, Act.run_pure] using ho
      subst ho'
      simp only [bag, Act.run_get_bind]
      refine Act.run_pick_bind.2 ⟨d, List.mem_cons_self .., ?_⟩
      simp [Act.run_bind, Act.run_set, Act.run_pure]

theorem bag_covers_fifo : Covers bag fifo :=
  fun β c n _ _ ho => fifo_within_bag β c n _ ho

theorem fifo_not_covers_bag : ¬ Covers fifo bag := by
  intro hc
  have hb : (bag _ .recv).Run [0, 1] (.ok 1 [0]) := by
    simp only [bag, Act.run_get_bind]
    refine Act.run_pick_bind.2 ⟨1, by simp [Dom.Mem], ?_⟩
    simp [Act.run_bind, Act.run_set, Act.run_pure]
  have := hc _ .recv _ _ _ hb
  simp only [fifo, Act.run_get_bind] at this
  simp [Act.run_bind, Act.run_set, Act.run_pure] at this

/-! ## The driver theorem, instantiated -/

/-- What a network driver writes per operation. -/
inductive Wire where
  | sent (d : Nat)
  | got (d : Nat)
  | pending (b : Bool)
  | dropped (d : Nat)
  deriving DecidableEq

def wireM : Matcher Net Wire where
  enc := fun
    | ⟨.send d, .ok ()⟩ => .sent d
    | ⟨.send d, .error .dropped⟩ => .dropped d
    | ⟨.recv, d⟩ => .got d
    | ⟨.pending, b⟩ => .pending b
  enc_inj := by
    rintro ⟨c, x⟩ ⟨c', x'⟩ he
    cases c <;> cases c' <;> rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases x' with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
      simp_all

/-- The labelled actions: pass from node `i`, or deliver. -/
inductive Lab where
  | pass (i : Nat)
  | deliver
  deriving DecidableEq

def acts : Lab → Prog Net St Unit Unit
  | .pass i => pass i
  | .deliver => deliver

/-- The actions in the world. -/
abbrev wacts (l : Lab) : Prog Net World Unit Unit := inWorld (List Nat) (acts l)

/-- What a log line may observe: the workload's state (who holds the token). -/
abbrev view (w : World) : St := w.1

/-- The actions and view of a driver whose network has its own state `τ`. -/
abbrev dacts (τ : Type) (l : Lab) : Prog Net (St × τ) Unit Unit := inWorld τ (acts l)

/-- **A log written by a network driver that simulates the bag model is never rejected.** The
driver has its own state `τ`, related to the messages in flight by any `R`; the simulation is
the whole obligation, and the frame comes from the world. -/
theorem bag_driver {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) {w w' : St × τ} {v : World} (hR : Prog.World R w v)
    {lines : List (Line Lab Wire St)}
    (hs : Steps (WStep (Handler.at (Lens.snd St τ) h) wireM (dacts τ) (·.1)) w lines w')
    {n : Nat} {ends : List World}
    (hv : verdict n (Handler.at net bag) wireM wacts view [v] lines = some ends) :
    ∃ v' ∈ ends, Prog.World R w' v' :=
  verdict_accepts (hsim_world hh) wireM (fun l => psim_world R (acts l)) (fun _ _ hR => hR.1)
    hR hs hv

/-- The case of a driver over the model's own state, related by equality. -/
theorem bag_driver_eq {h : Handler Net (List Nat) Unit} (hh : HSim Eq h bag) {w w' : World}
    {lines : List (Line Lab Wire St)}
    (hs : Steps (WStep (Handler.at net h) wireM wacts view) w lines w') {n : Nat}
    {ends : List World}
    (hv : verdict n (Handler.at net bag) wireM wacts view [w] lines = some ends) :
    w' ∈ ends := by
  obtain ⟨w₂, hw₂, hR⟩ := bag_driver hh ⟨rfl, rfl⟩ hs hv
  exact (Prod.ext hR.1 hR.2 : w' = w₂) ▸ hw₂

/-- A FIFO network as the driver: `fifo_within_bag` is the obligation. -/
theorem fifo_driver {w w' : World} {lines : List (Line Lab Wire St)}
    (hs : Steps (WStep (Handler.at net fifo) wireM wacts view) w lines w') {n : Nat}
    {ends : List World}
    (hv : verdict n (Handler.at net bag) wireM wacts view [w] lines = some ends) :
    w' ∈ ends :=
  bag_driver_eq (hsim_of_within fifo_within_bag) hs hv

/-- A FIFO driver whose harness may fail a `recv`. The model has no such outcome, and it need
not: a failure ends no line, so the simulation is on good outcomes only. -/
def flakyFifo : Handler Net (List Nat) Unit
  | _, .send d => fifo _ (.send d)
  | _, .recv => Act.bind (Act.pick (.list [true, false])) fun ok =>
      if ok then fifo _ .recv else Act.fail ()
  | _, .pending => fifo _ .pending

theorem flakyFifo_hsim : HSim Eq flakyFifo bag := by
  intro β c n _ b n' hR ho
  subst hR
  refine ⟨n', ?_, rfl⟩
  cases c with
  | send d => exact fifo_within_bag _ _ _ _ ho
  | pending => exact fifo_within_bag _ _ _ _ ho
  | recv =>
    obtain ⟨ok, -, ho⟩ := Act.run_pick_bind.1 ho
    cases ok
    · simp [Act.run_fail] at ho
    · exact fifo_within_bag _ _ _ _ ho

theorem flakyFifo_driver {w w' : World} {lines : List (Line Lab Wire St)}
    (hs : Steps (WStep (Handler.at net flakyFifo) wireM wacts view) w lines w') {n : Nat}
    {ends : List World}
    (hv : verdict n (Handler.at net bag) wireM wacts view [w] lines = some ends) :
    w' ∈ ends :=
  bag_driver_eq flakyFifo_hsim hs hv

/-- A driver with its own state: a FIFO queue and a private count of deliveries. -/
def countFifo : Handler Net (Nat × List Nat) Unit
  | _, .send d => Act.zoom (Lens.snd Nat (List Nat)) (fifo _ (.send d))
  | _, .recv => Act.bind (Act.zoom (Lens.snd Nat (List Nat)) (fifo _ .recv)) fun d =>
      Act.bind (Act.modify fun s => (s.1 + 1, s.2)) fun _ => Act.pure d
  | _, .pending => Act.zoom (Lens.snd Nat (List Nat)) (fifo _ .pending)

/-- It simulates the bag through "my queue is the model's messages in flight". -/
theorem countFifo_hsim :
    HSim (fun (s : Nat × List Nat) (n : List Nat) => s.2 = n) countFifo bag := by
  have key : ∀ {β : Type} (c : Net β) (k : Nat) (q : List Nat) (b : β) (s' : Nat × List Nat),
      (Act.zoom (Lens.snd Nat (List Nat)) (fifo _ c)).Run (k, q) (.ok b s') →
        (bag _ c).Run q (.ok b s'.2) ∧ s'.1 = k := by
    intro β c k q b s' ho
    obtain ⟨o, ho', he⟩ := (Act.run_zoom _ _ _ _).1 ho
    cases o with
    | err _ _ => cases he
    | ok b' t =>
      simp only [Out.mapState, Out.ok.injEq, Lens.snd] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨fifo_within_bag _ _ _ _ ho', rfl⟩
  rintro β c ⟨k, q⟩ n b s' rfl ho
  cases c with
  | send d => exact ⟨s'.2, (key _ k q b s' ho).1, rfl⟩
  | pending => exact ⟨s'.2, (key _ k q b s' ho).1, rfl⟩
  | recv =>
    rcases Act.run_bind.1 ho with ⟨d, s₁, h₁, h₂⟩ | ⟨e, s₁, h₁, he⟩
    · have hb := (key _ k q d s₁ h₁).1
      have : (Out.ok b s' : Out (Nat × List Nat) Unit Nat) = .ok d (s₁.1 + 1, s₁.2) := by
        simpa [Act.run_bind, Act.modify, Act.run_det, Act.run_pure] using h₂
      cases this
      exact ⟨s₁.2, hb, rfl⟩
    · cases he

theorem bag_listed₀ : ∀ β (c : Net β), (bag β c).Listed := by
  intro β c
  cases c <;> simp [bag, Act.Listed, Act.modify, Act.pure, Act.get, Act.set, Act.pick, Act.det]

theorem bag_listed : ∀ β (c : Net β), (Handler.at net bag β c).Listed :=
  fun β c => Act.listed_zoom _ _ (bag_listed₀ β c)

theorem wacts_listed : ∀ l, Listed (wacts l) := by
  intro l
  refine listed_lift _ _ ?_
  cases l <;> simp [acts, pass, deliver, Prog.Listed, Act.Listed, Act.get, Act.set, Act.pure,
    Act.assume, Act.pick, Act.det]
  intro _ r
  rcases r with _ | ⟨⟨⟩⟩ <;> simp [Prog.Listed, Act.Listed]

/-- **A log written by a network driver that simulates the bag model is accepted**: with enough
fuel the validator lists an end state related to the driver's. -/
theorem bag_driver_accepted {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) {w w' : St × τ} {v : World} (hR : Prog.World R w v)
    {lines : List (Line Lab Wire St)}
    (hs : Steps (WStep (Handler.at (Lens.snd St τ) h) wireM (dacts τ) (·.1)) w lines w') :
    ∃ n, ∃ v' ∈ checkLines n (Handler.at net bag) wireM wacts view [v] lines,
      Prog.World R w' v' :=
  driver_accepted (hsim_world hh) wireM (fun l => psim_world R (acts l)) (fun _ _ hR => hR.1)
    bag_listed wacts_listed hR hs

/-- The counting FIFO's logs are accepted, from related worlds. -/
example {w w' : St × (Nat × List Nat)} {v : World}
    (hR : Prog.World (fun s n => s.2 = n) w v) {lines : List (Line Lab Wire St)}
    (hs : Steps (WStep (Handler.at (Lens.snd St _) countFifo) wireM (dacts _) (·.1)) w lines w') :
    ∃ n, ∃ v' ∈ checkLines n (Handler.at net bag) wireM wacts view [v] lines,
      Prog.World (fun s n => s.2 = n) w' v' :=
  bag_driver_accepted countFifo_hsim hR hs

/-- So are the flaky FIFO's, which shares the model's state. -/
example {w w' : World} {lines : List (Line Lab Wire St)}
    (hs : Steps (WStep (Handler.at net flakyFifo) wireM wacts view) w lines w') :
    ∃ n, w' ∈ checkLines n (Handler.at net bag) wireM wacts view [w] lines := by
  obtain ⟨n, v', hv', hR⟩ := bag_driver_accepted flakyFifo_hsim ⟨rfl, rfl⟩ hs
  exact ⟨n, (Prod.ext hR.1 hR.2 : w' = v') ▸ hv'⟩

/-! ## Replaying wire logs -/

/-- Node 0 passes, node 1 is delivered the token, node 1 passes. Under `bag` the delivery could
pick any message in flight; the log names it, so only that branch goes on. -/
def log : List (Line Lab Wire St) :=
  [⟨.pass 0, [.sent 1], none⟩, ⟨.deliver, [.got 1], some ⟨some 1⟩⟩,
   ⟨.pass 1, [.sent 0], none⟩]

/-- **The log is a behaviour of the model under `bag`, and it ends only here.** -/
theorem wire_log (w' : World) :
    Steps (WStep (Handler.at net bag) wireM wacts view) (⟨some 0⟩, []) log w' ↔
      w' = (⟨none⟩, [0]) := by
  have hv : verdict 0 (Handler.at net bag) wireM wacts view [(⟨some 0⟩, [])] log =
      some [(⟨none⟩, [0])] := by
    decide +kernel
  rw [← List.mem_singleton, verdict_exact hv]
  simp

/-- A log that claims node 0 was delivered is rejected, and the rejection is a verdict. -/
example : verdict 0 (Handler.at net bag) wireM wacts view [(⟨some 0⟩, [])]
    [⟨.pass 0, [.sent 1], none⟩, ⟨.deliver, [.got 0], none⟩] = some [] := by
  decide +kernel

/-- So is a line whose observed state disagrees with the model's. -/
example : verdict 0 (Handler.at net bag) wireM wacts view [(⟨some 0⟩, [])]
    [⟨.pass 0, [.sent 1], some ⟨some 0⟩⟩] = some [] := by
  decide +kernel

/-- A dropped send is a result the model handles: the line ends well, with node 0 still holding
the token and nothing in flight. -/
example : verdict 0 (Handler.at net lossy) wireM wacts view [(⟨some 0⟩, [])]
    [⟨.pass 0, [.dropped 1], some ⟨some 0⟩⟩] = some [(⟨some 0⟩, [])] := by
  decide +kernel

/-- The same network may deliver the send instead. -/
example : verdict 0 (Handler.at net lossy) wireM wacts view [(⟨some 0⟩, [])]
    [⟨.pass 0, [.sent 1], none⟩] = some [(⟨none⟩, [1])] := by
  decide +kernel

/-- `bag` never drops, so it rejects the dropped line. -/
example : verdict 0 (Handler.at net bag) wireM wacts view [(⟨some 0⟩, [])]
    [⟨.pass 0, [.dropped 1], none⟩] = some [] := by
  decide +kernel

/-- A model failure is never a line: a line must end in the model's ordinary results. -/
def boom : Prog Net St Unit Unit :=
  .bind (.act (Act.set ⟨none⟩)) fun _ => .act (Act.fail ())

example : verdict 0 (Handler.at net bag) wireM (fun _ : Unit => inWorld (List Nat) boom) view
    [(⟨some 0⟩, [])] [⟨(), [], none⟩] = some [] := by
  decide +kernel

/-! The limits of the line format. A line is an action that ran to a good end. Two runs fit no
line: an action whose later op blocks after an earlier op ran (the surface's commit rule makes
the checker report it), and a harness failure after a logged op (the log ends there). -/

/-- Two receives: the first moves the network, the second may have nothing to deliver. -/
def recv2 : Prog Net St Unit Unit :=
  .bind (.op .recv) fun _ => .bind (.op .recv) fun d => .act (Act.set ⟨some d⟩)

/-- The first receive runs under `bag` and moves the network... -/
theorem first_op_runs : (bag _ .recv).Run [1] (.ok 1 []) := by
  simp only [bag, Act.run_get_bind]
  refine Act.run_pick_bind.2 ⟨1, by simp [Dom.Mem], ?_⟩
  simp [Act.run_bind, Act.run_set, Act.run_pure]

/-- ...and no line describes `recv2` from one message in flight: any ops, any observation, any
end state. -/
theorem no_line (tok : St) (ln : Line Unit Wire St) (w' : World) :
    ¬ WStep (Handler.at net bag) wireM (fun _ : Unit => inWorld (List Nat) recv2) view
      (tok, [1]) ln w' := by
  intro hw
  obtain ⟨tr, a, hr⟩ := wStep_lStep hw
  have h := run_of_runL hr
  simp [recv2, Prog.lift, handle, Handler.at, Act.run_bind, Act.run_zoom, bag,
    Act.run_pick, Act.run_set, Act.run_pure, Act.run_get, Dom.Mem,
    Out.mapState, Lens.snd, Lens.fst] at h
  obtain ⟨_, _, b, ⟨o', ⟨n, _, ⟨rfl, rfl⟩, d, ⟨_, _, hd, rfl, rfl⟩, rfl⟩, he⟩,
    _, _, _, ⟨_, ⟨n', _, ⟨rfl, rfl⟩, _, ⟨_, _, hd', _⟩, _⟩, _⟩, _⟩ := h
  simp only [List.mem_singleton] at hd
  subst hd
  simp at he
  obtain ⟨_, _, rfl⟩ := he
  simp at hd'

/-- The validator's view of it: the one-receive line is rejected. -/
theorem recv2_rejected : verdict 0 (Handler.at net bag) wireM
    (fun _ : Unit => inWorld (List Nat) recv2) view [(⟨none⟩, [1])] [⟨(), [.got 1], none⟩] =
      some [] := by
  decide +kernel

/-- Send, then a receive the flaky harness fails: the send was logged, the network holds the
message, and the run ends in `ε`, so it is no line. -/
def sendRecv : Prog Net St Unit Unit :=
  .bind (.op (.send 1)) fun _ => .bind (.op .recv) fun d => .act (Act.set ⟨some d⟩)

/-- The send, as the flaky driver runs it. -/
theorem flaky_send (tok : St) :
    RunL (Handler.at net flakyFifo) (.op (Net.send 1)) (tok, [])
      [⟨Net.send 1, Except.ok ()⟩] (Out.ok (Except.ok ()) (tok, [1])) := by
  refine RunL.op (o := Out.ok (Except.ok ()) (tok, [1])) ?_
  refine (Act.run_zoom _ _ _ _).2 ⟨Out.ok (Except.ok ()) [1], ?_, rfl⟩
  simp [flakyFifo, fifo, Act.run_bind, Act.modify, Act.run_det, Act.run_pure, Lens.snd]

theorem stranded (tok : St) :
    RunL (Handler.at net flakyFifo) (inWorld (List Nat) sendRecv) (tok, [])
      [⟨Net.send 1, Except.ok ()⟩] (.err () (tok, [1])) := by
  have h2 : RunL (Handler.at net flakyFifo) (.op Net.recv) (tok, [1]) [] (.err () (tok, [1])) := by
    refine RunL.op (o := .err () (tok, [1])) ?_
    refine (Act.run_zoom _ _ _ _).2 ⟨.err () [1], ?_, rfl⟩
    show (flakyFifo _ Net.recv).Run [1] _
    exact Act.run_pick_bind.2 ⟨false, by simp [Dom.Mem], by simp [Act.run_fail]⟩
  exact RunL.bindOk (flaky_send tok) (RunL.bindErr h2)

/-! ### Abort lines -/

/-- The names of the network's operations, as an abort line writes the attempted one. -/
inductive NetOp where
  | send (d : Nat)
  | recv
  | pending
  deriving DecidableEq

def netN : OpName Net NetOp where
  nm := fun
    | .send d => .send d
    | .recv => .recv
    | .pending => .pending
  dec := fun
    | .send d => some ⟨_, Net.send d⟩
    | .recv => some ⟨_, Net.recv⟩
    | .pending => some ⟨_, Net.pending⟩
  dec_nm := by intro β c; cases c <;> rfl

/-- The same run, with the place it failed: at the receive. -/
theorem stranded_site (tok : St) :
    ErrL netN (Handler.at net flakyFifo) (inWorld (List Nat) sendRecv) (tok, [])
      [⟨Net.send 1, Except.ok ()⟩] (.op .recv) () (tok, [1]) := by
  have h2 : ErrL netN (Handler.at net flakyFifo) (.op Net.recv) (tok, [1]) [] (.op .recv) ()
      (tok, [1]) := by
    refine ErrL.op ?_
    refine (Act.run_zoom _ _ _ _).2 ⟨.err () [1], ?_, rfl⟩
    show (flakyFifo _ Net.recv).Run [1] _
    exact Act.run_pick_bind.2 ⟨false, by simp [Dom.Mem], by simp [Act.run_fail]⟩
  exact ErrL.bindOk (flaky_send tok) (ErrL.bindErr h2)

/-- `sendRecv`, as a family of one action in the model's world. -/
abbrev srActs : Unit → Prog Net World Unit Unit := fun _ => inWorld (List Nat) sendRecv

/-- **The abort line for it.** The bag model accepts "`sendRecv` sent 1, then the harness
failed at the receive": from the failed run and `flakyFifo_hsim` alone. Nothing is assumed about
which of the driver's operations can fail. -/
theorem stranded_abort (tok : St) :
    Aborts (Handler.at net bag) wireM netN srActs (tok, []) () .harness [.sent 1]
      (some .recv) :=
  aborts_harness_sim (hsim_world flakyFifo_hsim) wireM netN (fun _ => psim_world Eq sendRecv)
    (s₂ := (tok, [])) ⟨rfl, rfl⟩ (stranded_site tok)

/-- The validator's view of it: the abort line is accepted; an abort line that claims a
different send, or a different attempted operation, is rejected. -/
example : acheck Closer.id 0 (Handler.at net bag) wireM netN srActs view [(⟨none⟩, [])]
    [.abort () .harness [.sent 1] (some .recv)] = some (.ended true false) := by
  decide +kernel

example : acheck Closer.id 0 (Handler.at net bag) wireM netN srActs view [(⟨none⟩, [])]
    [.abort () .harness [.sent 0] (some .recv)] = some (.ended false false) := by
  decide +kernel

example : acheck Closer.id 0 (Handler.at net bag) wireM netN srActs view [(⟨none⟩, [])]
    [.abort () .harness [.sent 1] (some (.send 1))] = some (.ended false false) := by
  decide +kernel

/-- **A harness failure after the last operation is an abort line** with no attempted
operation: both operations returned, and the harness failed before the line was written. -/
theorem abort_at_end : acheck Closer.id 0 (Handler.at net bag) wireM netN srActs view
    [(⟨none⟩, [])] [.abort () .harness [.sent 1, .got 1] none] = some (.ended true false) := by
  decide +kernel

/-- **Nothing is accepted after an abort line**, and that is a verdict: the same line, with an
entry after it, is rejected. -/
theorem entry_after_abort : acheck Closer.id 0 (Handler.at net bag) wireM netN srActs view
    [(⟨none⟩, [])]
    [.abort () .harness [.sent 1] (some .recv), .line ⟨(), [.sent 1, .got 1], none⟩] =
      some (.states []) := by
  decide +kernel

/-- **An abort line with no operation and an attempted operation** says that the action's
first operation failed and may have changed the implementation: the log ends there, marked. It
is accepted when the model can arrive at that operation with no operation performed. (If the
failed operation changed nothing, no line is written, the workload's state is put back and the
log goes on: `flaky_rollback`, `log_continues`.) -/
theorem zero_op_harness_end : acheck Closer.id 0 (Handler.at net bag) wireM netN wacts view
    [(⟨some 0⟩, [])]
    [.line ⟨.pass 0, [.sent 1], none⟩, .abort .deliver .harness [] (some .recv)] =
      some (.ended true false) := by
  decide +kernel

/-- It is not a free end marker: the attempted operation must be the model's first one, and the
action's own guards before it must hold. `deliver` does not start with a send; node 1 does not
hold the token, so `pass 1` does not reach its send; node 0 does. -/
example : acheck Closer.id 0 (Handler.at net bag) wireM netN wacts view [(⟨some 0⟩, [])]
    [.abort .deliver .harness [] (some (.send 1))] = some (.ended false false) := by
  decide +kernel

example : acheck Closer.id 0 (Handler.at net bag) wireM netN wacts view [(⟨some 0⟩, [])]
    [.abort (.pass 1) .harness [] (some (.send 0))] = some (.ended false false) := by
  decide +kernel

example : acheck Closer.id 0 (Handler.at net bag) wireM netN wacts view [(⟨some 0⟩, [])]
    [.abort (.pass 0) .harness [] (some (.send 1))] = some (.ended true false) := by
  decide +kernel

/-- **An abort line with no operation and no attempted operation is rejected**: it says
nothing. -/
theorem zero_op_no_at_rejected : acheck Closer.id 0 (Handler.at net bag) wireM netN wacts view
    [(⟨some 0⟩, [])] [.abort .deliver .harness [] none] = some (.ended false false) := by
  decide +kernel

/-- An action with no operation. -/
def idle : Prog Net St Unit Unit := .act (Act.pure ())

/-- **An action with no operation, whose harness failed before it wrote the line, has no abort
line**: the only one that could carry it is rejected. The rule is the first-operation rule... -/
theorem idle_harness_rejected : acheck Closer.id 0 (Handler.at net bag) wireM netN
    (fun _ : Unit => inWorld (List Nat) idle) view [(⟨none⟩, [])]
    [.abort () .harness [] none] = some (.ended false false) := by
  decide +kernel

/-- **A stop between two operations with the next one not named has no abort line**: `at`
absent means the action ran to its end, and `sendRecv` does not end after its send. A runner
stops at an operation (`harness` with `at`, `acheck_cancel`) or in its own step-layer code
(`workload`); every failed run is one or the other (`errL_iff`). -/
theorem mid_action_no_at : acheck Closer.id 0 (Handler.at net bag) wireM netN srActs view
    [(⟨none⟩, [])] [.abort () .harness [.sent 1] none] = some (.ended false false) := by
  decide +kernel

/-- **A cancellation honoured before an operation**: the runner sent 1 and was stopped when it
was about to receive. The entry is the one for a harness failure at the receive, and the model
accepts it (`aborts_cut_sim`). -/
theorem sendRecv_cancelled (tok : St) :
    Aborts (Handler.at net bag) wireM netN srActs (tok, []) () .harness [.sent 1]
      (some .recv) :=
  aborts_cut_sim (hsim_world flakyFifo_hsim) wireM netN (fun _ => psim_world Eq sendRecv)
    (s₂ := (tok, [])) (s₁' := (tok, [1])) ⟨rfl, rfl⟩
    (RunL.bindOk (runL_cut_some (flaky_send tok))
      (runL_then_ret (runL_cut_op Net.recv rfl _) rfl))

/-- `sendRecv` has no failure of its own under the bag, so a report of one is rejected: the
driver failed where the model cannot. -/
example : acheck Closer.id 0 (Handler.at net bag) wireM netN srActs view [(⟨none⟩, [])]
    [.abort () .workload [.sent 1] none] = some (.ended false false) := by
  decide +kernel

/-- A workload that fails after a send. It is not a legal model: errors are results. -/
def sendBoom : Prog Net St Unit Unit :=
  .bind (.op (.send 1)) fun _ => .act (Act.fail ())

abbrev sbActs : Unit → Prog Net World Unit Unit := fun _ => inWorld (List Nat) sendBoom

/-- **Reason `workload` is never accepted.** Here the model itself fails after the send, and the
validator reports that: an error of the model, not an abort. -/
theorem workload_fault : acheck Closer.id 0 (Handler.at net bag) wireM netN sbActs view
    [(⟨none⟩, [])] [.abort () .workload [.sent 1] none] = some (.ended false true) := by
  decide +kernel

/-- A failure of the model before any operation is reported in the same way. -/
example : acheck Closer.id 0 (Handler.at net bag) wireM netN
    (fun _ : Unit => inWorld (List Nat) boom) view [(⟨none⟩, [])]
    [.abort () .workload [] none] = some (.ended false true) := by
  decide +kernel

/-- **A harness that fails after the last operation of an action whose model then fails.** The
harness wrote "`sendBoom` sent 1, and the harness failed after it". The model cannot end well
after the send, so the line is not accepted; the model fails there, and that is what the
validator reports. -/
theorem sendBoom_harness_at_end : acheck Closer.id 0 (Handler.at net bag) wireM netN sbActs view
    [(⟨none⟩, [])] [.abort () .harness [.sent 1] none] = some (.ended false true) := by
  decide +kernel

/-- `sendBoom` under the flaky driver, whose operations can fail: the run fails in the
step-layer part after the send. -/
theorem sendBoom_site (tok : St) :
    ErrL netN (Handler.at net flakyFifo) (inWorld (List Nat) sendBoom) (tok, [])
      [⟨Net.send 1, Except.ok ()⟩] .part () (tok, [1]) := by
  refine ErrL.bindOk (flaky_send tok) (ErrL.act ?_)
  exact (Act.run_zoom _ _ _ _).2 ⟨.err () tok, by simp [Act.run_fail, Lens.fst], rfl⟩

/-- **A failure of the workload under a driver whose operations can fail is a failure of the
model**: no hypothesis that the driver's operations never fail. -/
theorem sendBoom_fault (tok : St) :
    Fault (Handler.at net bag) wireM netN sbActs (tok, []) () .workload [.sent 1] none :=
  fault_workload_sim (hsim_world flakyFifo_hsim) wireM netN (fun _ => psim_world Eq sendBoom)
    (s₂ := (tok, [])) ⟨rfl, rfl⟩ (sendBoom_site tok) none

/-- ...and the validator finds the model's failing run, with enough fuel. -/
example (tok : St) : ∃ n, ∃ t₂ ∈ checkLines n (Handler.at net bag) wireM sbActs view
    [((tok, []) : World)] [], Prog.World Eq ((tok, []) : World) t₂ ∧
      errFound n (Handler.at net bag) wireM (sbActs ()) t₂ [.sent 1] = true :=
  adriver_fault_found (hsim_world flakyFifo_hsim) wireM netN
    (fun _ => psim_world Eq sendBoom) (fun _ _ hR => hR.1) bag_listed
    (fun _ => listed_lift _ _ (by simp [sendBoom, Prog.Listed, Act.Listed, Act.fail, Act.det]))
    (s₂ := (tok, [])) (lab := ()) ⟨rfl, rfl⟩ (Steps.refl _) (sendBoom_site tok)

/-- `recv2` from one message in flight has no line (`no_line`), because the model blocks after
an operation: the first receive runs (`first_op_runs`) and the second has no outcome. That is a
violation of the commit rule by the model; `recv2` is not a legal model. -/
theorem recv2_blocks (o : Out (List Nat) Unit Nat) : ¬ (bag _ .recv).Run [] o := by
  simp [bag, Act.run_get_bind, Act.run_pick_bind, Dom.Mem]

/-- **`NotEnabled` after an operation, where the model blocks, is reported as an error of the
model.** The line names the attempted operation, and the validator finds that the model has no
outcome for it there. -/
theorem recv2_notEnabled : acheck Closer.id 0 (Handler.at net bag) wireM netN
    (fun _ : Unit => inWorld (List Nat) recv2) view [(⟨none⟩, [1])]
    [.abort () .notEnabled [.got 1] (some .recv)] = some (.ended false true) := by
  decide +kernel

/-- **`NotEnabled` after an operation, where the model is enabled, is rejected**: an error of
the driver. After the send, the bag can deliver. The attempted operation on the line is what
tells the two apart. -/
theorem sendRecv_notEnabled : acheck Closer.id 0 (Handler.at net bag) wireM netN srActs view
    [(⟨none⟩, [])] [.abort () .notEnabled [.sent 1] (some .recv)] =
      some (.ended false false) := by
  decide +kernel

/-- **A model that blocks at the operation the harness failed at is reported under `harness`
too.** The line is accepted, since the model can perform the receive and arrive at the second
one, and the verdict also carries the model's error: the model has no outcome there. -/
theorem harness_blocks_flagged : acheck Closer.id 0 (Handler.at net bag) wireM netN
    (fun _ : Unit => inWorld (List Nat) recv2) view [(⟨none⟩, [1])]
    [.abort () .harness [.got 1] (some .recv)] = some (.ended true true) := by
  decide +kernel

/-- **`NotEnabled` on the first operation is no abort line and no report**: the action did not
happen, no line is written, and the log goes on (`log_continues`). -/
theorem first_op_notEnabled : acheck Closer.id 0 (Handler.at net bag) wireM netN wacts view
    [(⟨some 0⟩, [])] [.abort .deliver .notEnabled [] (some .recv)] =
      some (.ended false false) := by
  decide +kernel

/-- An abort line is not a free truncation: the model must be able to perform the logged
operations and arrive at the attempted one. Node 1 does not hold the token, so `pass 1` cannot
have sent. -/
example : acheck Closer.id 0 (Handler.at net bag) wireM netN wacts view [(⟨some 0⟩, [])]
    [.abort (.pass 1) .harness [.sent 0] none] = some (.ended false false) := by
  decide +kernel

/-- **The log ends at the abort line**: after it no entry is accepted, whatever it is. -/
example {o o' : AState World} {pre rest : List (ALine Lab Wire St NetOp)} {l : Lab} {r : Reason}
    {ops : List Wire} {a : Option NetOp}
    (hs : Steps (AStep (Handler.at net bag) wireM netN wacts view) o
      (pre ++ .abort l r ops a :: rest) o') : rest = [] ∧ o'.ended :=
  abort_ends hs

/-- **Only a harness failure is accepted**, at a named operation or after at least one: as a
verdict of the validator, for any log. -/
example {front : List World} {pre rest : List (ALine Lab Wire St NetOp)} {l : Lab} {r : Reason}
    {ops : List Wire} {a : Option NetOp} {n : Nat} {res : AEnd World}
    (hv : acheck Closer.id n (Handler.at net bag) wireM netN wacts view front
      (pre ++ .abort l r ops a :: rest) = some res) (hab : res.isAborted = true) :
    r = .harness ∧ (a = none → ops ≠ []) ∧ rest = [] :=
  acheck_only_harness hv hab

/-- **A network driver that simulates the bag writes only aborted logs the bag model accepts**:
its lines, then an abort line with reason `harness` for a run that failed at an operation after
one that returned. The obligation is `bag_driver`'s; the hypothesis is the driver's failed
run. -/
theorem bag_driver_aborted {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) {w t t' : St × τ} {v : World} (hR : Prog.World R w v)
    {lines : List (Line Lab Wire St)}
    (hs : Steps (WStep (Handler.at (Lens.snd St τ) h) wireM (dacts τ) (·.1)) w lines t)
    {l : Lab} {tr : List (Event Net)} {a : NetOp} {e : Unit}
    (hr : ErrL netN (Handler.at (Lens.snd St τ) h) (dacts τ l) t tr (.op a) e t')
    {n : Nat} {res : AEnd World}
    (hv : acheck Closer.id n (Handler.at net bag) wireM netN wacts view [v]
      (lines.map .line ++ [.abort l .harness (tr.map wireM.enc) (some a)]) = some res) :
    res.isAborted = true :=
  acheck_harness (hsim_world hh) wireM netN (fun l => psim_world R (acts l)) (fun _ _ hR => hR.1)
    (gapSim_eq _) Closer.id hR (hsteps_eq.2 hs) hr hv

/-! ### `NotEnabled`: the driver's obligation -/

/-- **Without an obligation on `NotEnabled`, the verdict depends on the word the harness
writes, not on its run.** The flaky driver simulates the bag, and its run of `sendRecv` failed
at the receive. Written with `harness` the log is accepted; written with `not_enabled` it is
rejected. Nothing in the run or in `HSim` says which word is right. What is missing is `NESim`,
which the flaky driver does not meet if its failure is read as `NotEnabled`. -/
theorem label_dependence (tok : St) :
    HSim Eq flakyFifo bag ∧
    ErrL netN (Handler.at net flakyFifo) (inWorld (List Nat) sendRecv) (tok, [])
      [⟨Net.send 1, Except.ok ()⟩] (.op .recv) () (tok, [1]) ∧
    acheck Closer.id 0 (Handler.at net bag) wireM netN srActs view [(⟨none⟩, [])]
      [.abort () .harness [.sent 1] (some .recv)] = some (.ended true false) ∧
    acheck Closer.id 0 (Handler.at net bag) wireM netN srActs view [(⟨none⟩, [])]
      [.abort () .notEnabled [.sent 1] (some .recv)] = some (.ended false false) ∧
    ¬ NESim (fun _ => true) Eq flakyFifo bag := by
  refine ⟨flakyFifo_hsim, stranded_site tok, by decide +kernel, sendRecv_notEnabled, ?_⟩
  intro h
  exact h _ Net.recv [1] [1] () [1] rfl
    (Act.run_pick_bind.2 ⟨false, by simp [Dom.Mem], by simp [Act.run_fail]⟩) rfl _ first_op_runs

/-- A FIFO driver whose `recv` does not block: with nothing to deliver it fails, and every
failure of it is `NotEnabled`. -/
def pollFifo : Handler Net (List Nat) Unit
  | _, .send d => fifo _ (.send d)
  | _, .recv => Act.bind Act.get fun n =>
      match n with
      | [] => Act.fail ()
      | d :: rest => Act.bind (Act.set rest) fun _ => Act.pure d
  | _, .pending => fifo _ .pending

theorem pollFifo_hsim : HSim Eq pollFifo bag := by
  intro β c n _ b n' hR ho
  subst hR
  refine ⟨n', fifo_within_bag _ _ _ _ ?_, rfl⟩
  cases c with
  | send d => exact ho
  | pending => exact ho
  | recv =>
    cases n with
    | nil => simp [pollFifo, Act.run_get_bind, Act.run_fail] at ho
    | cons d rest =>
      simp only [pollFifo, fifo, Act.run_get_bind] at ho ⊢
      exact ho

/-- **The polling driver meets the obligation**: it answers `NotEnabled` only with nothing in
flight, where the bag has no delivery. -/
theorem pollFifo_nesim : NESim (fun _ => true) Eq pollFifo bag := by
  intro β c n _ e n' hR ho _ o ho₂
  subst hR
  cases c with
  | send d =>
    simp [pollFifo, fifo, Act.run_bind, Act.modify, Act.run_det, Act.run_pure] at ho
  | pending =>
    simp [pollFifo, fifo, Act.run_bind, Act.run_get, Act.run_pure] at ho
  | recv =>
    cases n with
    | nil => exact recv2_blocks o ho₂
    | cons d rest =>
      simp only [pollFifo, Act.run_get_bind] at ho
      simp [Act.run_bind, Act.run_set, Act.run_pure] at ho

/-- `recv2` under the polling driver, from one message in flight: the first receive returns,
the second answers `NotEnabled`. -/
theorem recv2_poll_site (tok : St) :
    ErrL netN (Handler.at net pollFifo) (inWorld (List Nat) recv2) (tok, [1])
      [⟨Net.recv, 1⟩] (.op .recv) () (tok, []) := by
  have h1 : RunL (Handler.at net pollFifo) (.op Net.recv) (tok, [1]) [⟨Net.recv, 1⟩]
      (.ok 1 (tok, [])) := by
    refine RunL.op (o := .ok 1 (tok, [])) ?_
    refine (Act.run_zoom _ _ _ _).2 ⟨.ok 1 [], ?_, rfl⟩
    show (pollFifo _ Net.recv).Run [1] _
    simp only [pollFifo, Act.run_get_bind]
    simp [Act.run_bind, Act.run_set, Act.run_pure]
  have h2 : ErrL netN (Handler.at net pollFifo) (.op Net.recv) (tok, []) [] (.op .recv) ()
      (tok, []) := by
    refine ErrL.op ?_
    refine (Act.run_zoom _ _ _ _).2 ⟨.err () [], ?_, rfl⟩
    show (pollFifo _ Net.recv).Run [] _
    simp [pollFifo, Act.run_get_bind, Act.run_fail]
  exact ErrL.bindOk h1 (ErrL.bindErr h2)

/-- **`NotEnabled` after an operation, written by a conforming driver, is a model error**
(`acheck_notEnabled`): whenever the validator answers, it reports the commit-rule violation of
`recv2`. The verdict is `recv2_notEnabled`'s; here it follows from the driver's run and its two
obligations. -/
theorem recv2_poll_fault (tok : St) {n : Nat} {res : AEnd World}
    (hv : acheck Closer.id n (Handler.at net bag) wireM netN
      (fun _ : Unit => inWorld (List Nat) recv2) view [(tok, [1])]
      [.abort () .notEnabled [.got 1] (some .recv)] = some res) : res.isFault = true :=
  acheck_notEnabled (hsim_world pollFifo_hsim) wireM netN (fun _ => psim_world Eq recv2)
    (fun _ _ hR => hR.1) (gapSim_eq _) Closer.id (nesim_world pollFifo_nesim)
    (s₁ := (tok, [1])) (lines := []) ⟨rfl, rfl⟩ (HSteps.done rfl) (recv2_poll_site tok) rfl
    (by simp) hv

/-- **A conforming network driver is never rejected at a failed run** (`acheck_conforming`):
it simulates the bag and answers `NotEnabled` only where the bag has no outcome. Whatever
failed, the entry it writes is accepted or reports an error of the model. -/
theorem bag_driver_conforming {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) {ne : Unit → Bool} (hne : NESim ne R h bag) {w t t' : St × τ}
    {v : World} (hR : Prog.World R w v) {lines : List (Line Lab Wire St)}
    (hs : Steps (WStep (Handler.at (Lens.snd St τ) h) wireM (dacts τ) (·.1)) w lines t)
    {l : Lab} {tr : List (Event Net)} {st : Site NetOp} {e : Unit}
    (hr : ErrL netN (Handler.at (Lens.snd St τ) h) (dacts τ l) t tr st e t')
    (h0 : ∀ a, st = .op a → ne e = true → tr ≠ []) {n : Nat} {res : AEnd World}
    (hv : acheck Closer.id n (Handler.at net bag) wireM netN wacts view [v]
      (lines.map .line ++ [.abort l (failReason ne e st) (tr.map wireM.enc) st.tried]) =
        some res) : res.isRejected = false :=
  acheck_conforming (hsim_world hh) wireM netN (fun l => psim_world R (acts l))
    (fun _ _ hR => hR.1) (gapSim_eq _) Closer.id (nesim_world hne) hR (hsteps_eq.2 hs) hr h0 hv

/-- A failed operation of the flaky driver changes nothing. -/
theorem flakyFifo_fail_keeps : ∀ β (c : Net β) (t₁ t₂ : List Nat) (e : Unit) (t₁' : List Nat),
    t₁ = t₂ → (flakyFifo β c).Run t₁ (.err e t₁') → t₁' = t₂ := by
  rintro β c t₁ _ e t₁' rfl ho
  cases c with
  | send d =>
    simp [flakyFifo, fifo, Act.run_bind, Act.modify, Act.run_det, Act.run_pure] at ho
  | pending =>
    simp [flakyFifo, fifo, Act.run_bind, Act.run_get, Act.run_pure] at ho
  | recv =>
    obtain ⟨ok, -, ho⟩ := Act.run_pick_bind.1 ho
    cases ok
    · simp [Act.run_fail] at ho
      exact ho
    · simp only [fifo, Act.run_get_bind, ite_true] at ho
      split at ho
      · simp [Act.run_pick, Dom.Mem] at ho
      · simp [Act.run_bind, Act.run_set, Act.run_pure] at ho

/-- **A failed first operation that changed nothing.** Whatever the action wrote to the
workload's state before its first operation, once that state is put back the driver's world is
the model's world before the action: no line is written and the log goes on. -/
theorem flaky_rollback {w : World} {l : Lab} {o : Out World Unit Unit}
    (hr : RunL (Handler.at net flakyFifo) (wacts l) w [] o) :
    Prog.World Eq (w.1, o.state.2) w :=
  rollback_related flakyFifo_fail_keeps ⟨rfl, rfl⟩ hr

/-- The same for an action with no operation whose harness failed before it wrote the line:
the workload's state is put back, no line is written, and the log goes on. -/
theorem idle_rollback {w : World} {o : Out World Unit Unit}
    (hr : RunL (Handler.at net flakyFifo) (inWorld (List Nat) idle) w [] o) :
    Prog.World Eq (w.1, o.state.2) w :=
  rollback_related flakyFifo_fail_keeps ⟨rfl, rfl⟩ hr

/-- A handler whose every operation fails and changes nothing. -/
def failAll : Handler Net Nat Unit := fun _ _ => Act.fail ()

/-- **With hidden steps before operations, a failed first operation that itself changes nothing
still leaves the state one gap away.** So `rollback_related` does not hold under
`Handler.hid`... -/
theorem rollback_needs_gap :
    RunL (Handler.hid (fun s t : Nat => t = s + 1) failAll) (.op Net.recv) 0 [] (.err () 1) :=
  RunL.op (o := .err () 1) (run_hid.2 ⟨1, rfl, by simp [failAll, Act.run_fail]⟩)

/-- **...and what holds is the relation after a gap of the model** (`rollback_related_hid`):
for the flaky driver with any reflexive, transitive gap on the network before its operations. -/
theorem flaky_rollback_hid {G : List Nat → List Nat → Prop} (hP : Pre G) {w : World} {l : Lab}
    {o : Out World Unit Unit}
    (hr : RunL (Handler.at net (Handler.hid G flakyFifo)) (wacts l) w [] o) :
    ∃ t, G w.2 t ∧ Prog.World Eq (w.1, o.state.2) (w.1, t) :=
  rollback_related_hid hP (gapSim_refl G) flakyFifo_fail_keeps ⟨rfl, rfl⟩ hr

/-- A failed **first** op is different: nothing was logged and the world is unchanged... -/
theorem failed_first_op (tok : St) :
    RunL (Handler.at net flakyFifo) (wacts .deliver) (tok, [1]) [] (.err () (tok, [1])) := by
  have h2 : RunL (Handler.at net flakyFifo) (.op Net.recv) (tok, [1]) [] (.err () (tok, [1])) := by
    refine RunL.op (o := .err () (tok, [1])) ?_
    refine (Act.run_zoom _ _ _ _).2 ⟨.err () [1], ?_, rfl⟩
    show (flakyFifo _ Net.recv).Run [1] _
    exact Act.run_pick_bind.2 ⟨false, by simp [Dom.Mem], by simp [Act.run_fail]⟩
  exact RunL.bindErr h2

/-- ...so the driver retries from the same state and writes a line... -/
theorem retry_line (tok : St) :
    WStep (Handler.at net flakyFifo) wireM wacts view (tok, [1]) ⟨.deliver, [.got 1], none⟩
      (⟨some 1⟩, []) := by
  have h1 : RunL (Handler.at net flakyFifo) (.op Net.recv) (tok, [1]) [⟨Net.recv, 1⟩]
      (.ok 1 (tok, [])) := by
    refine RunL.op (o := .ok 1 (tok, [])) ?_
    refine (Act.run_zoom _ _ _ _).2 ⟨.ok 1 [], ?_, rfl⟩
    show (flakyFifo _ Net.recv).Run [1] _
    refine Act.run_pick_bind.2 ⟨true, by simp [Dom.Mem], ?_⟩
    simp only [fifo, Act.run_get_bind, ite_true]
    simp [Act.run_bind, Act.run_set, Act.run_pure]
  have h2 : RunL (Handler.at net flakyFifo)
      (.act (Act.zoom (Lens.fst St (List Nat)) (Act.set ⟨some 1⟩))) (tok, []) []
      (.ok () (⟨some 1⟩, [])) := by
    refine RunL.act ((Act.run_zoom _ _ _ _).2 ⟨.ok () ⟨some 1⟩, ?_, rfl⟩)
    simp [Act.run_set]
  exact ⟨[⟨Net.recv, 1⟩], (), rfl, RunL.bindOk h1 h2, rfl⟩

/-- ...and **the log goes on**: the failed attempt is invisible to `Steps`, and the bag model
accepts the line. -/
theorem log_continues (tok : St) :
    ∃ n, ((⟨some 1⟩, []) : World) ∈
      checkLines n (Handler.at net bag) wireM wacts view [(tok, [1])]
        [⟨.deliver, [.got 1], none⟩] := by
  obtain ⟨n, v', hv', hR⟩ := bag_driver_accepted flakyFifo_hsim ⟨rfl, rfl⟩
    (Steps.step (retry_line tok) (Steps.refl _))
  exact ⟨n, (Prod.ext hR.1 hR.2 : ((⟨some 1⟩, []) : World) = v') ▸ hv'⟩

/-- `drain` is a loop: with too little fuel the verdict is "gave up", not a rejection. -/
example : verdict 1 (Handler.at net bag) wireM (fun _ : Unit => inWorld (List Nat) drain) view
    [(⟨none⟩, [1])] [⟨(), [.pending true, .got 1, .pending false], none⟩] = none := by
  decide +kernel

example : verdict 2 (Handler.at net bag) wireM (fun _ : Unit => inWorld (List Nat) drain) view
    [(⟨none⟩, [1])] [⟨(), [.pending true, .got 1, .pending false], none⟩] =
      some [(⟨some 1⟩, [])] := by
  decide +kernel

/-! ## Hidden steps -/

/-- The bag model with `deliver` hidden: the implementation delivers without writing a line. -/
abbrev hiddenDeliver : Hidden World :=
  Hidden.ofActs Member.dec (Handler.at net bag) wacts [.deliver]

/-- **A log whose delivery was not logged is accepted through the closure.** Node 0 passes, the
token is delivered to node 1 by a hidden step, node 1 passes; after the last line the token may
or may not have been delivered. -/
theorem hidden_log : hverdict hiddenDeliver 0 1 (Handler.at net bag) wireM wacts view
    [(⟨some 0⟩, [])] [⟨.pass 0, [.sent 1], none⟩, ⟨.pass 1, [.sent 0], none⟩] =
      some [(⟨none⟩, [0]), (⟨some 0⟩, [])] := by
  decide +kernel

/-- Without hidden steps the same log is rejected. -/
example : verdict 0 (Handler.at net bag) wireM wacts view
    [(⟨some 0⟩, [])] [⟨.pass 0, [.sent 1], none⟩, ⟨.pass 1, [.sent 0], none⟩] = some [] := by
  decide +kernel

/-- With too small a closure bound the answer is "gave up", not a rejection. -/
example : hverdict hiddenDeliver 0 0 (Handler.at net bag) wireM wacts view
    [(⟨some 0⟩, [])] [⟨.pass 0, [.sent 1], none⟩, ⟨.pass 1, [.sent 0], none⟩] = none := by
  decide +kernel

/-- **The driver theorem with hidden steps, for the bag.** A driver that simulates the bag, and
runs the actions `labs` without logging them, writes only logs the bag model accepts when it
hides the same actions. -/
theorem bag_driver_hidden {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) (labs : List Lab) {w w' : St × τ} {v : World} (hR : Prog.World R w v)
    {lines : List (Line Lab Wire St)}
    (hs : HSteps
      (Reach (Hidden.ofActs Member.never (Handler.at (Lens.snd St τ) h) (dacts τ) labs).rel)
      (WStep (Handler.at (Lens.snd St τ) h) wireM (dacts τ) (·.1)) w lines w')
    {n k : Nat} {ends : List World}
    (hv : hverdict (Hidden.ofActs Member.dec (Handler.at net bag) wacts labs) n k
      (Handler.at net bag) wireM wacts view [v] lines = some ends) :
    ∃ v' ∈ ends, Prog.World R w' v' :=
  hverdict_accepts (hsim_world hh) wireM (fun l => psim_world R (acts l)) (fun _ _ hR => hR.1)
    (hiddenSim_ofActs (hsim_world hh) (fun l => psim_world R (acts l)) _ _ labs) hR hs hv

/-- Hidden steps before an abort line: node 0 passes, the delivery is hidden, `pass 1` sends,
and the harness fails before it writes the line. Without the closure the abort line is
rejected. -/
theorem hidden_abort : acheck (hiddenDeliver.closer 0 1) 0 (Handler.at net bag) wireM netN wacts
    view [(⟨some 0⟩, [])]
    [.line ⟨.pass 0, [.sent 1], none⟩, .abort (.pass 1) .harness [.sent 0] none] =
      some (.ended true false) := by
  decide +kernel

example : acheck Closer.id 0 (Handler.at net bag) wireM netN wacts view
    [(⟨some 0⟩, [])]
    [.line ⟨.pass 0, [.sent 1], none⟩, .abort (.pass 1) .harness [.sent 0] none] =
      some (.ended false false) := by
  decide +kernel

/-- The closure keeps each state once (`close_nodup`, for `Member.dec`). -/
example (n k : Nat) (front : List World) : (hiddenDeliver.close n k front).Nodup :=
  Hidden.close_nodup _ Member.dec_complete n k front

/-! ### Unbounded hidden reach: the bounded verdict -/

/-- A hidden retransmission: a copy of message 1 appears in flight. Its reach is unbounded. -/
abbrev hiddenDup : Hidden World := Hidden.ofActs Member.dec (Handler.at net bag)
  (fun _ : Unit => inWorld (List Nat) (.bind (.op (.send 1)) fun _ => .act (Act.pure ()))) [()]

/-- The unbounded verdict never answers here: no bound saturates the closure. -/
example : hverdict hiddenDup 5 5 (Handler.at net bag) wireM wacts view [(⟨none⟩, [1])] [] =
    none := by
  decide +kernel

/-- **The bounded verdict rejects.** With at most two hidden steps per gap, no behaviour
delivers 0. -/
theorem dup_rejected : hverdictK hiddenDup 0 2 (Handler.at net bag) wireM wacts view
    [(⟨none⟩, [1])] [⟨.deliver, [.got 0], none⟩] = some [] := by
  decide +kernel

/-- What the rejection means (`hverdictK_exact`). -/
example (w' : World) : ¬ HSteps (ReachK hiddenDup.rel 2)
    (WStep (Handler.at net bag) wireM wacts view) (⟨none⟩, [1]) [⟨.deliver, [.got 0], none⟩]
      w' := by
  intro hs
  have := (hverdictK_exact dup_rejected w').2 ⟨_, List.mem_singleton_self _, hs⟩
  exact absurd this List.not_mem_nil

/-- And it accepts: two deliveries of 1 from one message in flight need one retransmission. -/
example : (hverdictK hiddenDup 0 1 (Handler.at net bag) wireM wacts view
    [(⟨none⟩, [1])] [⟨.deliver, [.got 1], none⟩, ⟨.deliver, [.got 1], none⟩]).map
      (·.isEmpty) = some false := by
  decide +kernel

/-- Without the retransmission the same log is rejected. -/
example : verdict 0 (Handler.at net bag) wireM wacts view
    [(⟨none⟩, [1])] [⟨.deliver, [.got 1], none⟩, ⟨.deliver, [.got 1], none⟩] = some [] := by
  decide +kernel

/-! ### Hidden steps inside an action: a wire and an inbox -/

/-- A network in two parts: messages on the wire, and messages in the inbox. -/
abbrev WI := List Nat × List Nat

/-- `send` puts a message on the wire; `recv` takes the oldest message from the inbox. -/
def wi : Handler Net WI Unit
  | _, .send d => Act.bind (Act.modify fun s => (s.1 ++ [d], s.2)) fun _ => Act.pure (.ok ())
  | _, .recv => Act.bind Act.get fun s =>
      match s.2 with
      | [] => Act.pick (.list [])
      | d :: rest => Act.bind (Act.set (s.1, rest)) fun _ => Act.pure d
  | _, .pending => Act.bind Act.get fun s => Act.pure (!s.2.isEmpty)

/-- The background step: the oldest message on the wire moves to the inbox. -/
def moveAct : Act WI Unit Unit := Act.bind Act.get fun s =>
  match s.1 with
  | [] => Act.pick (.list [])
  | d :: rest => Act.set (rest, s.2 ++ [d])

/-- The world of the wire-and-inbox network. -/
abbrev WIW := St × WI

abbrev wiH : Handler Net WIW Unit := Handler.at (Lens.snd St WI) wi

/-- The move, as a hidden step: it writes no line. -/
abbrev hmove : Hidden WIW := Hidden.ofActs Member.dec wiH
  (fun _ : Unit => (.act (Act.zoom (Lens.snd St WI) moveAct) : Prog Net WIW Unit Unit)) [()]

/-- `sendRecv` over the wire-and-inbox network. -/
abbrev srW : Unit → Prog Net WIW Unit Unit := fun _ => inWorld WI sendRecv

/-- The implementation runs `sendRecv` as: send 1, move, receive 1. The move happens between
the two operations of one line. **With hidden steps between lines only, the log of this
conforming run is rejected...** -/
theorem wi_rejected_between : hverdict hmove 0 2 wiH wireM srW (·.1) [(⟨none⟩, ([], []))]
    [⟨(), [.sent 1, .got 1], none⟩] = some [] := by
  decide +kernel

/-- **...and with the frontier closed before every operation it is accepted.** -/
theorem wi_accepted : hverdictIn hmove 0 2 wiH wireM srW (·.1) [(⟨none⟩, ([], []))]
    [⟨(), [.sent 1, .got 1], none⟩] = some [(⟨some 1⟩, ([], []))] := by
  decide +kernel

/-- One send, as an action. -/
def send1 : Prog Net St Unit Unit := .bind (.op (.send 1)) fun _ => .act (Act.pure ())

abbrev s1W : Unit → Prog Net WIW Unit Unit := fun _ => inWorld WI send1

/-- An observation of the inbox. -/
abbrev inboxView (w : WIW) : List Nat := w.2.2

/-- **A hidden step between an action's last operation and its line's observation.** The
implementation sends 1, the move happens, and the line records the inbox as `[1]`. A validator
that closes the frontier before every operation and between lines, and takes the observation
at the action's end, rejects this conforming log... -/
theorem obs_after_hidden_rejected :
    gverdict (hmove.closer 0 2) 0 ((hmove.closer 0 2).handler wiH) wireM s1W inboxView
      [(⟨none⟩, ([], []))] [⟨(), [.sent 1], some [1]⟩] = some [] := by
  decide +kernel

/-- **...and `hverdictIn`, which also closes before the observation, accepts it**, as it does
the line that observed the inbox before the move. -/
theorem obs_after_hidden_accepted : hverdictIn hmove 0 2 wiH wireM s1W inboxView
    [(⟨none⟩, ([], []))] [⟨(), [.sent 1], some [1]⟩] = some [(⟨none⟩, ([], [1]))] := by
  decide +kernel

example : hverdictIn hmove 0 2 wiH wireM s1W inboxView
    [(⟨none⟩, ([], []))] [⟨(), [.sent 1], some []⟩] =
      some [(⟨none⟩, ([1], [])), (⟨none⟩, ([], [1]))] := by
  decide +kernel

/-- What the acceptance means (`hverdictIn_exact`): a behaviour with a gap before the
observation. -/
example : ∃ s ∈ [((⟨none⟩, ([], [])) : WIW)],
    HSteps (Reach hmove.rel) (WStepIn (Reach hmove.rel) wiH wireM s1W inboxView) s
      [⟨(), [.sent 1], some [1]⟩] (⟨none⟩, ([], [1])) :=
  (hverdictIn_exact obs_after_hidden_accepted _).1 (List.mem_singleton_self _)

/-- **Abort lines with hidden steps inside actions** (`acheck_exact_in`). `sendRecv` sent 1 and
the harness failed at the receive: accepted. -/
theorem wi_abort : acheck (hmove.closer 0 2) 0 ((hmove.closer 0 2).handler wiH) wireM netN
    ((hmove.closer 0 2).acts srW) (·.1) [(⟨none⟩, ([], []))]
    [.abort () .harness [.sent 1] (some .recv)] = some (.ended true false) := by
  decide +kernel

/-- A report that the receive was not enabled after the send: with the hidden move the model can
receive, so the report is rejected, an error of the driver. Without hidden steps the model
blocks there, and the same report is an error of the model. -/
theorem wi_notEnabled : acheck (hmove.closer 0 2) 0 ((hmove.closer 0 2).handler wiH) wireM netN
    ((hmove.closer 0 2).acts srW) (·.1) [(⟨none⟩, ([], []))]
    [.abort () .notEnabled [.sent 1] (some .recv)] = some (.ended false false) := by
  decide +kernel

example : acheck Closer.id 0 wiH wireM netN srW (·.1) [(⟨none⟩, ([], []))]
    [.abort () .notEnabled [.sent 1] (some .recv)] = some (.ended false true) := by
  decide +kernel

/-- What `wi_abort` means: the abort line is accepted against the behaviours with hidden moves
before every operation. -/
example : ∃ s ∈ [((⟨none⟩, ([], [])) : WIW)],
    HSteps (aGap (Reach hmove.rel)) (AStepIn (Reach hmove.rel) wiH wireM netN srW (·.1))
      (.live s) [.abort () .harness [.sent 1] (some .recv)] .aborted :=
  (acheck_exact_in _ (fun _ => Reach.refl _) wi_abort _).1 rfl

/-- **The driver theorem with hidden steps inside actions, for the wire and inbox.** A driver
whose network simulates `wi`, and whose background steps `H₁` are each matched by zero or more
moves of the model, writes only logs the model accepts, wherever its background steps fall:
before any operation, or between lines. -/
theorem wi_driver_hidden {τ : Type} {R : τ → WI → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h wi) {H₁ : St × τ → St × τ → Prop}
    (hH : HiddenSim (Prog.World R) H₁ hmove.rel) {w w' : St × τ} {v : WIW}
    (hR : Prog.World R w v) {lines : List (Line Unit Wire St)}
    (hs : HSteps (Reach H₁)
      (WStepIn (Reach H₁) (Handler.at (Lens.snd St τ) h) wireM
        (fun _ => inWorld τ sendRecv) (·.1)) w lines w')
    {n k : Nat} {ends : List WIW}
    (hv : hverdictIn hmove n k wiH wireM srW (·.1) [v] lines = some ends) :
    ∃ v' ∈ ends, Prog.World R w' v' :=
  hverdictIn_accepts (hsim_world hh) wireM (fun _ => psim_world R sendRecv)
    (fun _ _ hR => hR.1) hH hR hs hv

/-- One move of the model. -/
theorem move_step (tok : St) (d : Nat) (rest inbox : List Nat) :
    hmove.rel (tok, (d :: rest, inbox)) (tok, (rest, inbox ++ [d])) := by
  refine ⟨(), List.mem_singleton_self _, (), ?_⟩
  refine (Act.run_zoom _ _ _ _).2 ⟨.ok () (rest, inbox ++ [d]), ?_, rfl⟩
  simp [moveAct, Act.run_get_bind, Act.run_set, Lens.snd]

/-- A driver whose background step flushes the whole wire into the inbox at once. -/
def flush (w w' : WIW) : Prop := w' = (w.1, ([], w.2.2 ++ w.2.1))

/-- One flush is as many moves as there are messages on the wire: `HiddenSim` with more than
one model step per driver step. -/
theorem flush_sim : HiddenSim (Prog.World Eq) flush hmove.rel := by
  rintro ⟨tok, wire, inbox⟩ _ ⟨tok₂, s₂⟩ ⟨rfl, rfl⟩ rfl
  refine ⟨_, ?_, rfl, rfl⟩
  show Reach hmove.rel (tok, (wire, inbox)) (tok, ([], inbox ++ wire))
  induction wire generalizing inbox with
  | nil => rw [List.append_nil]; exact Reach.refl _
  | cons d rest ih =>
    have := ih (inbox ++ [d])
    rw [List.append_assoc] at this
    exact Reach.step (move_step tok d rest inbox) this

/-- So the flushing driver's logs are never rejected. -/
example {w w' : WIW} {lines : List (Line Unit Wire St)}
    (hs : HSteps (Reach flush) (WStepIn (Reach flush) wiH wireM srW (·.1)) w lines w')
    {n k : Nat} {ends : List WIW}
    (hv : hverdictIn hmove n k wiH wireM srW (·.1) [w] lines = some ends) : w' ∈ ends := by
  obtain ⟨v', hv', hR⟩ := wi_driver_hidden (hsim_of_within fun _ _ _ _ h => h) flush_sim
    ⟨rfl, rfl⟩ hs hv
  exact (Prod.ext hR.1 hR.2 : w' = v') ▸ hv'

/-- **The flushing driver, fairly** (`EffectSubstHidden.lean`). For any workload `M` over the
network: a behaviour of `M` on the wire and inbox with the flush as hidden step, in which every
fair label is served whenever the model could take it after moves of its own (`ModelCanH`), has
a fair behaviour of `M` with single moves as hidden steps that shows the same workload states up
to stuttering. `flush_sim` matches one flush by several moves, so this is
`hidden_modelCanH_subst`, the fair substitution for `HiddenSim`; the one for `HiddenSim1` does
not apply. -/
theorem flush_fair_subst {ρ Lab V : Type} (M : EModel Net ρ Unit Lab) {I : WIW → Prop}
    {v : ρ × WIW → V} {wf sf : Lab → Prop} (hl : ∀ l, wf l ∨ sf l → l ∈ M.labels)
    {b₁ : TypedTLA.Behavior (ρ × WIW)} (hb : M.HBehavior wiH I flush b₁)
    (hwf : ∀ l, wf l →
      M.Served wiH v (M.ModelCanH (Prog.World Eq) wiH hmove.rel v l) l b₁)
    (hsf : ∀ l, sf l →
      M.SServed wiH v (M.ModelCanH (Prog.World Eq) wiH hmove.rel v l) l b₁) :
    ∃ b₂ : TypedTLA.Behavior (ρ × WIW), M.HFair wiH I hmove.rel v wf sf b₂ ∧
      ∃ f, Leslie.StutterExpands f (fun n => (b₂ n).1) (fun k => (b₁ k).1) ∧
        ∀ k, b₁ k = b₂ (f k) := by
  obtain ⟨b₂, hb₂, f, hx, hR⟩ := EModel.hidden_modelCanH_subst M
    (hsim_world (hsim_of_within fun _ _ _ _ h => h)) flush_sim hl
    (fun t h => ⟨t, h, rfl, rfl⟩)
    (fun w₁ w₂ hR => congrArg v (Prod.ext hR.1 (Prod.ext hR.2.1 hR.2.2))) hb hwf hsf
  exact ⟨b₂, hb₂, f, hx, fun k => Prod.ext (hR k).1 (Prod.ext (hR k).2.1 (hR k).2.2)⟩

theorem wi_listed : ∀ β (c : Net β), (wiH β c).Listed := by
  intro β c
  refine Act.listed_zoom _ _ ?_
  cases c with
  | send d => simp [wi, Act.Listed, Act.modify, Act.pure, Act.det]
  | pending => simp [wi, Act.Listed, Act.get, Act.pure, Act.det]
  | recv =>
    refine ⟨Act.listed_det, fun s => ?_⟩
    rcases s with ⟨wire, _ | ⟨d, rest⟩⟩ <;>
      simp [Act.Listed, Act.set, Act.pure, Act.pick, Act.det]

theorem srW_listed : ∀ l, Listed (srW l) := by
  intro _
  refine listed_lift _ _ ?_
  simp [sendRecv, Prog.Listed, Act.Listed, Act.set, Act.det]

theorem hmove_complete : hmove.Complete := by
  refine Hidden.complete_ofActs wi_listed fun _ => Act.listed_zoom _ _ ⟨Act.listed_det, fun s => ?_⟩
  rcases s with ⟨_ | ⟨d, rest⟩, inbox⟩ <;> simp [Act.Listed, Act.set, Act.pick, Act.det]

/-- **The log is accepted with enough fuel, with hidden steps inside actions**
(`hdriverIn_accepted`): for some loop fuel and closure bound the validator lists an end state
related to the driver's. -/
theorem wi_driver_hidden_accepted {τ : Type} {R : τ → WI → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h wi) {H₁ : St × τ → St × τ → Prop}
    (hH : HiddenSim (Prog.World R) H₁ hmove.rel) {w w' : St × τ} {v : WIW}
    (hR : Prog.World R w v) {lines : List (Line Unit Wire St)}
    (hs : HSteps (Reach H₁)
      (WStepIn (Reach H₁) (Handler.at (Lens.snd St τ) h) wireM
        (fun _ => inWorld τ sendRecv) (·.1)) w lines w') :
    ∃ n k, ∃ v' ∈ gcheckLines (hmove.closer n k) n ((hmove.closer n k).handler wiH) wireM
      ((hmove.closer n k).acts srW) (·.1) [v] lines, Prog.World R w' v' :=
  hdriverIn_accepted (hsim_world hh) wireM (fun _ => psim_world R sendRecv)
    (fun _ _ hR => hR.1) hH wi_listed srW_listed hmove_complete hR hs

/-- **The driver theorem for an aborted log with hidden steps inside the aborted action**
(`acheck_harness_in`): the driver's lines, then a run of `sendRecv` with background steps
before its operations that failed at an operation. Whenever the validator answers, the log is
accepted as aborted. -/
theorem wi_driver_hidden_aborted {τ : Type} {R : τ → WI → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h wi) {H₁ : St × τ → St × τ → Prop}
    (hH : HiddenSim (Prog.World R) H₁ hmove.rel) {w t t' : St × τ} {v : WIW}
    (hR : Prog.World R w v) {lines : List (Line Unit Wire St)}
    (hs : HSteps (Reach H₁)
      (WStepIn (Reach H₁) (Handler.at (Lens.snd St τ) h) wireM
        (fun _ => inWorld τ sendRecv) (·.1)) w lines t)
    {tr : List (Event Net)} {a : NetOp} {e : Unit}
    (hr : ErrL netN (Handler.hid (Reach H₁) (Handler.at (Lens.snd St τ) h))
      (inWorld τ sendRecv) t tr (.op a) e t')
    {n k : Nat} {res : AEnd WIW}
    (hv : acheck (hmove.closer n k) n ((hmove.closer n k).handler wiH) wireM netN
      ((hmove.closer n k).acts srW) (·.1) [v]
      (lines.map .line ++ [.abort () .harness (tr.map wireM.enc) (some a)]) = some res) :
    res.isAborted = true :=
  acheck_harness_in (hsim_world hh) wireM netN (fun _ => psim_world R sendRecv)
    (fun _ _ hR => hR.1) (reach_sim hH) (hmove.closer n k) (fun _ => Reach.refl _) hR hs
    (lab := ()) hr hv

/-- **...and with enough fuel the validator finds the stopped run** (`adriverIn_accepted`). -/
theorem wi_driver_hidden_abort_found {τ : Type} {R : τ → WI → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h wi) {H₁ : St × τ → St × τ → Prop}
    (hH : HiddenSim (Prog.World R) H₁ hmove.rel) {w t t' : St × τ} {v : WIW}
    (hR : Prog.World R w v) {lines : List (Line Unit Wire St)}
    (hs : HSteps (Reach H₁)
      (WStepIn (Reach H₁) (Handler.at (Lens.snd St τ) h) wireM
        (fun _ => inWorld τ sendRecv) (·.1)) w lines t)
    {tr : List (Event Net)} {a : NetOp} {e : Unit}
    (hr : ErrL netN (Handler.hid (Reach H₁) (Handler.at (Lens.snd St τ) h))
      (inWorld τ sendRecv) t tr (.op a) e t') :
    ∃ n k, ∃ t₂ ∈ gcheckLines (hmove.closer n k) n ((hmove.closer n k).handler wiH) wireM
        ((hmove.closer n k).acts srW) (·.1) [v] lines, Prog.World R t t₂ ∧
      ∃ t₂', t₂' ∈ lineEnds n ((hmove.closer n k).handler wiH) wireM
        (stopP (netN.is a) ((hmove.closer n k).acts srW ())) (fun _ => true) t₂
        (tr.map wireM.enc) :=
  adriverIn_accepted (hsim_world hh) wireM netN (fun _ => psim_world R sendRecv)
    (fun _ _ hR => hR.1) hH wi_listed srW_listed hmove_complete hR hs (lab := ()) hr

/-- A wire-and-inbox driver whose `recv` does not wait: with an empty inbox at that instant it
answers `NotEnabled`. -/
def wiPoll : Handler Net WI Unit
  | _, .send d => wi _ (.send d)
  | _, .recv => Act.bind Act.get fun s =>
      match s.2 with
      | [] => Act.fail ()
      | d :: rest => Act.bind (Act.set (s.1, rest)) fun _ => Act.pure d
  | _, .pending => wi _ .pending

/-- The move, as a relation on the network's state. -/
def moveRel (s t : WI) : Prop := moveAct.Run s (.ok () t)

/-- With no hidden steps it meets the obligation: an empty inbox is where `wi` blocks. -/
theorem wiPoll_nesim : NESim (fun _ => true) Eq wiPoll wi := by
  intro β c s _ e s' hR ho _ o ho₂
  subst hR
  obtain ⟨wire, inbox⟩ := s
  cases c with
  | send d =>
    simp [wiPoll, wi, Act.run_bind, Act.modify, Act.run_det, Act.run_pure] at ho
  | pending =>
    simp [wiPoll, wi, Act.run_bind, Act.run_get, Act.run_pure] at ho
  | recv =>
    cases inbox with
    | nil => simp [wi, Act.run_get_bind, Act.run_pick, Dom.Mem] at ho₂
    | cons d rest =>
      simp only [wiPoll, Act.run_get_bind] at ho
      simp [Act.run_bind, Act.run_set, Act.run_pure] at ho

/-- **With hidden moves it does not**: with 1 on the wire and an empty inbox the driver answers
`NotEnabled`, and the model, after a move, can receive. So under hidden steps the obligation
asks the driver to wait: `NotEnabled` only where no hidden steps of the model enable the
operation. A driver that polls and gives up must write `harness` (`wi_abort`); if it writes
`not_enabled` it is rejected (`wi_notEnabled`). -/
theorem wiPoll_not_nesim_hid :
    ¬ NESim (fun _ => true) Eq (Handler.hid (Reach moveRel) wiPoll)
      (Handler.hid (Reach moveRel) wi) := by
  intro h
  refine h _ Net.recv ([1], []) ([1], []) () ([1], []) rfl
    (run_hid.2 ⟨([1], []), Reach.refl _, ?_⟩) rfl (.ok 1 ([], []))
    (run_hid.2 ⟨([], [1]), Reach.step ?_ (Reach.refl _), ?_⟩)
  · simp [wiPoll, Act.run_get_bind, Act.run_fail]
  · simp [moveRel, moveAct, Act.run_get_bind, Act.run_set]
  · simp only [wi, Act.run_get_bind]
    simp [Act.run_bind, Act.run_set, Act.run_pure]

/-- A driver whose background step moves one message or two. -/
def move2 (w w' : WIW) : Prop := hmove.rel w w' ∨ ∃ u, hmove.rel w u ∧ hmove.rel u w'

/-- One step of it is at most two moves of the model: a simulation with a multiplier. -/
theorem move2_sim : GapSim (Prog.World Eq) move2 (ReachK hmove.rel 2) := by
  rintro ⟨tok, s⟩ w' ⟨tok₂, s₂⟩ ⟨rfl, rfl⟩ hm
  refine ⟨w', ?_, rfl, rfl⟩
  rcases hm with hm | ⟨u, h₁, h₂⟩
  · exact ReachK.step hm (ReachK.refl _ _)
  · exact ReachK.step h₁ (ReachK.step h₂ (ReachK.refl _ _))

/-- **The bounded verdict covers it**: a log with at most `k` background steps per gap is
checked with at most `2 * k` moves of the model per gap (`hverdictKIn_accepts_mul`). `flush`
moves any number of messages in one step, so no multiplier bounds it: it is covered by the
unbounded verdict only. -/
example {w w' : WIW} {lines : List (Line Unit Wire St)} {k : Nat}
    (hs : HSteps (ReachK move2 k) (WStepIn (ReachK move2 k) wiH wireM srW (·.1)) w lines w')
    {n : Nat} {ends : List WIW}
    (hv : hverdictKIn hmove n (2 * k) wiH wireM srW (·.1) [w] lines = some ends) : w' ∈ ends := by
  obtain ⟨v', hv', hR⟩ := hverdictKIn_accepts_mul (hsim_self wiH) wireM (fun l => psim_refl (srW l))
    (fun _ _ hR => congrArg Prod.fst hR)
    (fun s₁ s₁' s₂ (hR : s₁ = s₂) hm => by
      obtain ⟨t, ht, he⟩ := move2_sim s₁ s₁' s₂ ⟨congrArg Prod.fst hR, congrArg Prod.snd hR⟩ hm
      exact ⟨t, ht, Prod.ext he.1 he.2⟩) rfl hs hv
  exact hR ▸ hv'

/-! ## One network per node -/

/-- One `Net` per node: node `k` receives from its own network. -/
abbrev KNet := Keyed Nat Net

/-- Node `i` gives up the token and sends it on the other node's network. -/
def kpass (i : Nat) : Prog KNet St Unit Unit :=
  .bind (.act Act.get) fun s =>
  .bind (.act (Act.assume (s.tok = some i))) fun _ =>
  .bind (.act (Act.set ⟨none⟩)) fun _ =>
  .bind (.op ((1 - i, Net.send (1 - i)) : KNet _)) fun
    | .ok () => .act (Act.pure ())
    | .error _ => .act (Act.set ⟨some i⟩)

/-- Node `k` is delivered a message from its own network. -/
def kdeliver (k : Nat) : Prog KNet St Unit Unit :=
  .bind (.op ((k, Net.recv) : KNet _)) fun d => .act (Act.set ⟨some d⟩)

inductive KLab where
  | pass (i : Nat)
  | deliver (k : Nat)
  deriving DecidableEq

def kacts : KLab → Prog KNet St Unit Unit
  | .pass i => kpass i
  | .deliver k => kdeliver k

/-- The keyed world: the workload's state and one network per node. -/
abbrev KW (τ : Type) := St × (Nat → τ)

/-- The keyed actions in a keyed world. -/
abbrev kwacts (τ : Type) (l : KLab) : Prog KNet (KW τ) Unit Unit := inWorld (Nat → τ) (kacts l)

/-- Keyed wire entries: the node, and what `wireM` writes. -/
abbrev kwireM : Matcher KNet (Nat × Wire) := Matcher.keyed wireM

/-- **The keyed driver theorem for the bag.** The obligation is `bag_driver`'s, `HSim R h bag`
for one network; with one driver network per node, every log is one the model with one bag per
node does not reject. -/
theorem keyed_bag_driver {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) {w w' : KW τ} {v : KW (List Nat)} (hR : KWorld R w v)
    {lines : List (Line KLab (Nat × Wire) St)}
    (hs : Steps (WStep (keyedWorld St h) kwireM (kwacts τ) (·.1)) w lines w') {n : Nat}
    {ends : List (KW (List Nat))}
    (hv : verdict n (keyedWorld St bag) kwireM (kwacts (List Nat)) (·.1) [v] lines = some ends) :
    ∃ v' ∈ ends, KWorld R w' v' :=
  keyed_verdict_accepts hh kwireM kacts id hR hs hv

theorem kacts_listed : ∀ l, Listed (kacts l) := by
  intro l
  cases l <;> simp [kacts, kpass, kdeliver, Prog.Listed, Act.Listed, Act.get, Act.set, Act.pure,
    Act.assume, Act.pick, Act.det]
  intro _ r
  rcases r with _ | ⟨⟨⟩⟩ <;> simp [Prog.Listed, Act.Listed]

/-- ...and accepts it, with enough fuel. -/
theorem keyed_bag_driver_accepted {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) {w w' : KW τ} {v : KW (List Nat)} (hR : KWorld R w v)
    {lines : List (Line KLab (Nat × Wire) St)}
    (hs : Steps (WStep (keyedWorld St h) kwireM (kwacts τ) (·.1)) w lines w') :
    ∃ n, ∃ v' ∈ checkLines n (keyedWorld St bag) kwireM (kwacts (List Nat)) (·.1) [v] lines,
      KWorld R w' v' :=
  keyed_driver_accepted hh kwireM kacts id bag_listed₀ kacts_listed hR hs

/-- One FIFO per node is such a driver, from `fifo_within_bag` alone. -/
example {w w' : KW (List Nat)} {lines : List (Line KLab (Nat × Wire) St)}
    (hs : Steps (WStep (keyedWorld St fifo) kwireM (kwacts (List Nat)) (·.1)) w lines w') :
    ∃ n, ∃ v' ∈ checkLines n (keyedWorld St bag) kwireM (kwacts (List Nat)) (·.1) [w] lines,
      KWorld Eq w' v' :=
  keyed_bag_driver_accepted (hsim_of_within fifo_within_bag) ⟨rfl, fun _ => rfl⟩ hs

/-- **The per-node frame**: a delivery at node `k`, good or failed, under any network handler,
leaves every other node's network as it was. -/
theorem kdeliver_frame {τ : Type} (h : Handler Net τ Unit) (k : Nat) {w : KW τ}
    {tr : List (Event KNet)} {o : Out (KW τ) Unit Unit}
    (hr : RunL (keyedWorld St h) (kwacts τ (.deliver k)) w tr o) {j : Nat} (hj : j ≠ k) :
    o.state.2 j = w.2 j :=
  keyed_frame_prog (P := (· = k)) (x := kdeliver k) ⟨rfl, fun _ => trivial⟩ hr hj

/-- A keyed log, replayed: node 0 passes on node 1's network, node 1 is delivered. The networks
are a function, so the end states are shown at nodes 0 and 1. -/
example : (verdict 0 (keyedWorld St bag) kwireM (kwacts (List Nat)) (·.1)
    [(⟨some 0⟩, fun _ => [])]
    [⟨.pass 0, [(1, .sent 1)], none⟩, ⟨.deliver 1, [(1, .got 1)], some ⟨some 1⟩⟩]).map
      (·.map fun w => (w.1, w.2 0, w.2 1)) = some [(⟨some 1⟩, [], [])] := by
  decide +kernel

/-- A delivery at node 0, whose network is empty, is rejected. -/
example : (verdict 0 (keyedWorld St bag) kwireM (kwacts (List Nat)) (·.1)
    [(⟨some 0⟩, fun _ => [])]
    [⟨.pass 0, [(1, .sent 1)], none⟩, ⟨.deliver 0, [(0, .got 1)], none⟩]).map
      (·.map fun w => (w.1, w.2 0, w.2 1)) = some [] := by
  decide +kernel

/-! ### Keyed instances with hidden steps and with abort lines -/

/-- One bag per node, with the delivery at node 1 hidden. A keyed world has no decidable
equality (the networks are a function); `Member.never` needs none, because deliveries
terminate. -/
abbrev khiddenDeliver : Hidden (KW (List Nat)) :=
  Hidden.ofActs Member.never (keyedWorld St bag) (kwacts (List Nat)) [.deliver 1]

/-- **The hidden-step verdict on a keyed world.** Node 0 passes on node 1's network, node 1 is
delivered the token by a hidden step and passes on node 0's network. `Member.never` finds no
repeat, so the one end state is listed twice: once by the closure before the end of the action
and once by the closure after the line. `keyed_ring_saturates` is the same world with a test up
to the nodes in use. -/
theorem keyed_hidden_log : (hverdictIn khiddenDeliver 0 2 (keyedWorld St bag) kwireM
    (kwacts (List Nat)) (·.1) [(⟨some 0⟩, fun _ => [])]
    [⟨.pass 0, [(1, .sent 1)], none⟩, ⟨.pass 1, [(0, .sent 0)], none⟩]).map
      (·.map fun w => (w.1, w.2 0, w.2 1)) = some [(⟨none⟩, [0], []), (⟨none⟩, [0], [])] := by
  decide +kernel

/-- Without the hidden delivery the log is rejected. -/
example : (verdict 0 (keyedWorld St bag) kwireM (kwacts (List Nat)) (·.1)
    [(⟨some 0⟩, fun _ => [])]
    [⟨.pass 0, [(1, .sent 1)], none⟩, ⟨.pass 1, [(0, .sent 0)], none⟩]).map
      (·.map fun w => (w.1, w.2 0, w.2 1)) = some [] := by
  decide +kernel

/-- **The driver theorem, keyed, with hidden steps inside actions.** The obligation is still
`HSim R h bag` for one network. -/
theorem keyed_bag_driver_hidden {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) (labs : List KLab) {w w' : KW τ} {v : KW (List Nat)}
    (hR : KWorld R w v) {lines : List (Line KLab (Nat × Wire) St)}
    (hs : HSteps (Reach (Hidden.ofActs Member.never (keyedWorld St h) (kwacts τ) labs).rel)
      (WStepIn (Reach (Hidden.ofActs Member.never (keyedWorld St h) (kwacts τ) labs).rel)
        (keyedWorld St h) kwireM (kwacts τ) (·.1)) w lines w')
    {n k : Nat} {ends : List (KW (List Nat))}
    (hv : hverdictIn (Hidden.ofActs Member.never (keyedWorld St bag) (kwacts (List Nat)) labs)
      n k (keyedWorld St bag) kwireM (kwacts (List Nat)) (·.1) [v] lines = some ends) :
    ∃ v' ∈ ends, KWorld R w' v' :=
  hverdictIn_accepts (hsim_keyed_world hh) kwireM (fun l => psim_world _ (kacts l))
    (fun _ _ hR => hR.1)
    (hiddenSim_ofActs (hsim_keyed_world hh) (fun l => psim_world _ (kacts l)) _ _ labs)
    hR hs hv

/-- The names of keyed operations: the node, and the operation. -/
abbrev knetN : OpName KNet (Nat × NetOp) := netN.keyed

/-- **The driver theorem, keyed, for aborted logs.** -/
theorem keyed_bag_driver_aborted {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) {w t t' : KW τ} {v : KW (List Nat)} (hR : KWorld R w v)
    {lines : List (Line KLab (Nat × Wire) St)}
    (hs : Steps (WStep (keyedWorld St h) kwireM (kwacts τ) (·.1)) w lines t)
    {l : KLab} {tr : List (Event KNet)} {a : Nat × NetOp} {e : Unit}
    (hr : ErrL knetN (keyedWorld St h) (kwacts τ l) t tr (.op a) e t')
    {n : Nat} {res : AEnd (KW (List Nat))}
    (hv : acheck Closer.id n (keyedWorld St bag) kwireM knetN (kwacts (List Nat)) (·.1) [v]
      (lines.map .line ++ [.abort l .harness (tr.map kwireM.enc) (some a)]) = some res) :
    res.isAborted = true :=
  acheck_harness (hsim_keyed_world hh) kwireM knetN (fun l => psim_world _ (kacts l))
    (fun _ _ hR => hR.1) (gapSim_eq _) Closer.id hR (hsteps_eq.2 hs) hr hv

/-- A keyed aborted log, checked: node 0 passes on node 1's network, node 1 is delivered the
token, and the harness fails before it writes the line. A report that the delivery at node 0,
whose network is empty, was not enabled is the action not happening: it is no abort line. -/
example : (acheck Closer.id 0 (keyedWorld St bag) kwireM knetN (kwacts (List Nat)) (·.1)
    [(⟨some 0⟩, fun _ => [])]
    [.line ⟨.pass 0, [(1, .sent 1)], none⟩,
     .abort (.deliver 1) .harness [(1, .got 1)] none]).map (·.isAborted) = some true := by
  decide +kernel

example : (acheck Closer.id 0 (keyedWorld St bag) kwireM knetN (kwacts (List Nat)) (·.1)
    [(⟨some 0⟩, fun _ => [])]
    [.line ⟨.pass 0, [(1, .sent 1)], none⟩,
     .abort (.deliver 0) .notEnabled [] (some (0, .recv))]).map (·.isRejected) = some true := by
  decide +kernel

/-! ### Keyed worlds, with one state kept per class -/

/-- The nodes in use. -/
abbrev nodes : List Nat := [0, 1]

/-- Two keyed worlds stand for each other: the same workload state, and the same network at
each node in use. It is decidable, where equality of keyed worlds is not. -/
abbrev KEq : KW (List Nat) → KW (List Nat) → Prop :=
  Prog.World fun f g => ∀ k ∈ nodes, f k = g k

instance : DecidableRel KEq := fun w v =>
  inferInstanceAs (Decidable (w.1 = v.1 ∧ ∀ k ∈ nodes, w.2 k = v.2 k))

theorem kEq_pre : Pre KEq :=
  ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩,
   fun h₁ h₂ => ⟨h₁.1.trans h₂.1, fun k hk => (h₁.2 k hk).trans (h₂.2 k hk)⟩⟩

/-- One bag per node in use; an operation at another node has no outcome. -/
abbrev konBag : Handler KNet (KW (List Nat)) Unit :=
  Handler.at (Lens.snd St (Nat → List Nat)) (Handler.keyedOn nodes bag)

/-- The model respects `KEq`. -/
theorem konBag_hsim : HSim KEq konBag konBag := hsim_world (hsim_keyedOn (hsim_self bag) nodes)

/-- Hidden keyed actions, with the membership test up to `KEq`. -/
abbrev khid (labs : List KLab) : Hidden (KW (List Nat)) KEq :=
  Hidden.ofActsUp (Member.ofRel KEq kEq_pre) konBag (kwacts (List Nat)) labs
    fun he hr => hiddenSim1_actsRel konBag_hsim (fun l => psim_world _ (kacts l)) _ he hr

/-- The same hidden actions with the test that finds nothing. -/
abbrev khidN (labs : List KLab) : Hidden (KW (List Nat)) :=
  Hidden.ofActs Member.never konBag (kwacts (List Nat)) labs

/-- **Keyed worlds deduplicate.** Hidden deliveries at two nodes with three messages each, six
rounds: 1957 entries with `Member.never`, 145 with the test up to `KEq`. -/
theorem keyed_dedup :
    ((khidN [.deliver 0, .deliver 1]).close 0 6 [(⟨none⟩, fun _ => [0, 1, 2])]).length = 1957 ∧
    ((khid [.deliver 0, .deliver 1]).close 0 6 [(⟨none⟩, fun _ => [0, 1, 2])]).length = 145 := by
  decide +kernel

/-- **One world per class**: no two worlds the closure up to `KEq` lists are equivalent
(`close_pairwise`). -/
theorem keyed_closure_pairwise (labs : List KLab) (n k : Nat) (front : List (KW (List Nat))) :
    ((khid labs).close n k front).Pairwise (fun w v => ¬ KEq w v) :=
  Hidden.close_pairwise _ (Member.ofRel_completeUp kEq_pre)
    (fun _ _ h => ⟨h.1.symm, fun k hk => (h.2 k hk).symm⟩) n k front

/-- The whole token ring, hidden: pass and delivery at both nodes. Its hidden steps do not
terminate, and its reach has four classes. -/
abbrev ring : List KLab := [.pass 0, .deliver 1, .pass 1, .deliver 0]

/-- With `Member.never` the closure never saturates, so the unbounded verdict does not
answer... -/
example : hverdict (khidN ring) 0 8 konBag kwireM (kwacts (List Nat)) (·.1)
    [(⟨some 0⟩, fun _ => [])] [] = none := by
  decide +kernel

/-- **...and with the test up to `KEq` it saturates**: the unbounded verdict answers on a keyed
world whose hidden steps do not terminate. -/
theorem keyed_ring_saturates : (hverdict (khid ring) 0 4 konBag kwireM (kwacts (List Nat)) (·.1)
    [(⟨some 0⟩, fun _ => [])] []).map (·.map fun w => (w.1, w.2 0, w.2 1)) =
      some [(⟨some 0⟩, [], []), (⟨none⟩, [], [1]), (⟨some 1⟩, [], []), (⟨none⟩, [0], [])] := by
  decide +kernel

/-- A logged pass by node 1, with the ring hidden around it and inside it. -/
example : (hverdictIn (khid ring) 0 4 konBag kwireM (kwacts (List Nat)) (·.1)
    [(⟨some 0⟩, fun _ => [])] [⟨.pass 1, [(0, .sent 0)], none⟩]).map
      (·.map fun w => (w.1, w.2 0, w.2 1)) =
      some [(⟨none⟩, [0], []), (⟨some 0⟩, [], []), (⟨none⟩, [], [1]), (⟨some 1⟩, [], [])] := by
  decide +kernel

/-- **The driver theorem for it** (`hverdictIn_accepts_up`): a driver with one network per node
in use that simulates the bag, and hides the same actions, writes only logs the validator does
not reject; its end state is related to a world that a listed end state stands for. The
obligation is still `HSim R h bag` for one network. -/
theorem keyed_ring_driver {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) (labs : List KLab) {w w' : KW τ} {v : KW (List Nat)}
    (hR : Prog.World (fun (f : Nat → τ) (g : Nat → List Nat) => ∀ k ∈ nodes, R (f k) (g k)) w v)
    {lines : List (Line KLab (Nat × Wire) St)}
    (hs : HSteps
      (Reach (actsRel (Handler.at (Lens.snd St (Nat → τ)) (Handler.keyedOn nodes h)) (kwacts τ)
        labs))
      (WStepIn
        (Reach (actsRel (Handler.at (Lens.snd St (Nat → τ)) (Handler.keyedOn nodes h))
          (kwacts τ) labs))
        (Handler.at (Lens.snd St (Nat → τ)) (Handler.keyedOn nodes h)) kwireM (kwacts τ) (·.1))
      w lines w')
    {n k : Nat} {ends : List (KW (List Nat))}
    (hv : hverdictIn (khid labs) n k konBag kwireM (kwacts (List Nat)) (·.1) [v] lines =
      some ends) :
    ∃ u ∈ ends, ∃ v', Prog.World (fun (f : Nat → τ) (g : Nat → List Nat) =>
      ∀ k ∈ nodes, R (f k) (g k)) w' v' ∧ KEq v' u :=
  hverdictIn_accepts_up (hsim_world (hsim_keyedOn hh nodes)) kwireM
    (fun l => psim_world _ (kacts l)) (fun _ _ hR => hR.1)
    (fun _ _ _ hR hr => by
      obtain ⟨t, ht, hR'⟩ := hiddenSim1_actsRel (hsim_world (hsim_keyedOn hh nodes))
        (fun l => psim_world _ (kacts l)) labs hR hr
      exact ⟨t, Reach.step ht (Reach.refl _), hR'⟩)
    konBag_hsim (fun l => psim_world _ (kacts l)) (fun _ _ he => he.1) hR hs hv

end Composed.Examples.NetEffect
