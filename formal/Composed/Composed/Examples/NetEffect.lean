import Composed.EffectReplay
import Composed.EffectKeyed
import Composed.EffectHidden
import Composed.EffectAbort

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
  harness failure after a logged op) are runs no line describes; an **abort line** describes
  both (`recv2_abort`, `stranded_abort`), the bag model accepts it from any simulating driver
  (`bag_driver_aborted`), and the log ends there. After a failed first op the log goes on
  (`log_continues`). `countFifo` is a driver with its own state.
* Hidden steps: with `deliver` hidden, a log of two passes is accepted only through the closure
  (`hidden_log`), and `bag_driver_hidden` is the driver theorem.
* One network per node (`Keyed Nat Net`): `keyed_bag_driver`, with the unkeyed obligation
  `HSim R h bag`, and the per-node frame `kdeliver_frame`.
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

theorem stranded (tok : St) :
    RunL (Handler.at net flakyFifo) (inWorld (List Nat) sendRecv) (tok, [])
      [⟨Net.send 1, Except.ok ()⟩] (.err () (tok, [1])) := by
  have h1 : RunL (Handler.at net flakyFifo) (.op (Net.send 1)) (tok, [])
      [⟨Net.send 1, Except.ok ()⟩] (Out.ok (Except.ok ()) (tok, [1])) := by
    refine RunL.op (o := Out.ok (Except.ok ()) (tok, [1])) ?_
    refine (Act.run_zoom _ _ _ _).2 ⟨Out.ok (Except.ok ()) [1], ?_, rfl⟩
    simp [flakyFifo, fifo, Act.run_bind, Act.modify, Act.run_det, Act.run_pure, Lens.snd]
  have h2 : RunL (Handler.at net flakyFifo) (.op Net.recv) (tok, [1]) [] (.err () (tok, [1])) := by
    refine RunL.op (o := .err () (tok, [1])) ?_
    refine (Act.run_zoom _ _ _ _).2 ⟨.err () [1], ?_, rfl⟩
    show (flakyFifo _ Net.recv).Run [1] _
    exact Act.run_pick_bind.2 ⟨false, by simp [Dom.Mem], by simp [Act.run_fail]⟩
  exact RunL.bindOk h1 (RunL.bindErr h2)

/-- **The abort line for it.** The bag model, with harness failures allowed, accepts "`sendRecv`
sent 1, then failed": the driver theorem for aborted logs, from `flakyFifo_hsim` alone. -/
theorem stranded_abort (tok : St) :
    Aborts () (Handler.at net bag) wireM (fun _ : Unit => inWorld (List Nat) sendRecv)
      (tok, []) () [.sent 1] :=
  aborts_sim () (hsim_world flakyFifo_hsim) wireM (fun _ => psim_world Eq sendRecv)
    (s₂ := (tok, [])) ⟨rfl, rfl⟩ (stranded tok)

/-- The validator's view of it: the abort line is accepted, and an abort line that claims a
different send is rejected. -/
example : averdict 0 () (Handler.at net bag) wireM
    (fun _ : Unit => inWorld (List Nat) sendRecv) view [(⟨none⟩, [])] [] () [.sent 1] =
      some true := by
  decide +kernel

example : averdict 0 () (Handler.at net bag) wireM
    (fun _ : Unit => inWorld (List Nat) sendRecv) view [(⟨none⟩, [])] [] () [.sent 0] =
      some false := by
  decide +kernel

/-- `recv2` from one message in flight has no line (`no_line`); it has an abort line: one
receive, then the second was not enabled, which the driver reports as a failure. -/
theorem recv2_abort : averdict 0 () (Handler.at net bag) wireM
    (fun _ : Unit => inWorld (List Nat) recv2) view [(⟨none⟩, [1])] [] () [.got 1] =
      some true := by
  decide +kernel

/-- **The log ends at the abort line**: after it no entry is accepted, whatever it is. -/
example {o o' : Option World} {pre rest : List (ALine Lab Wire St)} {l : Lab} {ops : List Wire}
    (hs : Steps (AStep () (Handler.at net bag) wireM wacts view) o (pre ++ .abort l ops :: rest)
      o') : rest = [] ∧ o' = none :=
  abort_ends hs

/-- **A network driver that simulates the bag writes only aborted logs the bag model accepts**:
its lines, then an abort line for a run of an action that failed, in the harness or in the
workload. The obligation is `bag_driver`'s. -/
theorem bag_driver_aborted {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) {w t t' : St × τ} {v : World} (hR : Prog.World R w v)
    {lines : List (Line Lab Wire St)}
    (hs : Steps (WStep (Handler.at (Lens.snd St τ) h) wireM (dacts τ) (·.1)) w lines t)
    {l : Lab} {tr : List (Event Net)}
    (hr : RunL (Handler.at (Lens.snd St τ) h) (dacts τ l) t tr (.err () t'))
    {n : Nat} {b : Bool}
    (hv : averdict n () (Handler.at net bag) wireM wacts view [v] lines l (tr.map wireM.enc) =
      some b) : b = true :=
  averdict_accepts () (hsim_world hh) wireM (fun l => psim_world R (acts l))
    (fun _ _ hR => hR.1) hR hs hr hv

/-- A pass, then a delivery the harness fails at its first op, written as an abort line with no
ops. (The driver may also write nothing and go on: `log_continues`.) -/
example : averdict 0 () (Handler.at net bag) wireM wacts view [(⟨some 0⟩, [])]
    [⟨.pass 0, [.sent 1], none⟩] .deliver [] = some true := by
  decide +kernel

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
abbrev hiddenDeliver : Hidden World := Hidden.ofActs (Handler.at net bag) wacts [.deliver]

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
    (hs : HSteps (Hidden.ofActs (Handler.at (Lens.snd St τ) h) (dacts τ) labs).rel
      (WStep (Handler.at (Lens.snd St τ) h) wireM (dacts τ) (·.1)) w lines w')
    {n k : Nat} {ends : List World}
    (hv : hverdict (Hidden.ofActs (Handler.at net bag) wacts labs) n k (Handler.at net bag)
      wireM wacts view [v] lines = some ends) :
    ∃ v' ∈ ends, Prog.World R w' v' :=
  hverdict_accepts (hsim_world hh) wireM (fun l => psim_world R (acts l)) (fun _ _ hR => hR.1)
    (hiddenSim_ofActs (hsim_world hh) (fun l => psim_world R (acts l)) labs) hR hs hv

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

end Composed.Examples.NetEffect
