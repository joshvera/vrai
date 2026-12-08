import Composed.EffectReplay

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
* `bag_driver`: a network driver that simulates the bag network writes only logs the bag model
  accepts (`verdict_accepts`). `fifo_driver` is a FIFO network; `flakyFifo_driver` is one whose
  harness may also fail, which ends no line and so needs no counterpart in the model.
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
  simp only [pass, Prog.lift, Act.liftAct_lens]
  simp only [Prog.wlp, Act.wlp_zoom, Act.wlp_get, Act.wlp_assume, Act.wlp_set]
  simp only [Lens.fst]
  intro htok
  refine ⟨_, _, ?_, fun _ _ h => h, fun _ _ h => h⟩
  simp only [spec, OpSpec.at, contract, Lens.snd]
  refine ⟨?_, fun _ => ?_⟩
  · simp only [Prog.lift, Prog.wlp, Act.liftAct_lens, Act.wlp_zoom, Act.wlp_pure, Inv]
    refine ⟨fun t ht => (nomatch ht), fun d hd => ?_⟩
    rcases List.mem_append.1 hd with hd | hd
    · exact hn d hd
    · simp only [List.mem_singleton] at hd; omega
  · simp only [Prog.lift, Prog.wlp, Act.liftAct_lens, Act.wlp_zoom, Act.wlp_set]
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
  simp only [Act.liftAct_lens]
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
  · simp only [Prog.lift, Prog.wlp, Act.liftAct_lens, Act.wlp_zoom, Act.wlp_pure, Act.sumPost]
    exact deliver_inv _ hI
  · simp only [Prog.lift, Act.liftAct_lens]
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
  | sendFailed (d : Nat)
  | recvFailed
  | pendingFailed
  deriving DecidableEq

def wireM : Matcher Net Unit Wire where
  enc := fun
    | ⟨.send d, .ok (.ok ())⟩ => .sent d
    | ⟨.send d, .ok (.error .dropped)⟩ => .dropped d
    | ⟨.recv, .ok d⟩ => .got d
    | ⟨.pending, .ok b⟩ => .pending b
    | ⟨.send d, .error ()⟩ => .sendFailed d
    | ⟨.recv, .error ()⟩ => .recvFailed
    | ⟨.pending, .error ()⟩ => .pendingFailed
  enc_inj := by
    rintro ⟨c, x⟩ ⟨c', x'⟩ he
    cases c <;> cases c' <;> rcases x with _ | (⟨⟩ | ⟨⟩) <;> rcases x' with _ | (⟨⟩ | ⟨⟩) <;>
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

/-- **A network driver that simulates the bag model writes only logs the model accepts.** The
simulation is the whole obligation; the frame comes from the world. -/
theorem bag_driver {h : Handler Net (List Nat) Unit} (hh : HSim Eq h bag) {w w' : World}
    {lines : List (Line Lab Wire St)}
    (hs : Steps (WStep (Handler.at net h) wireM wacts view) w lines w') {n : Nat}
    {ends : List World}
    (hv : verdict n (Handler.at net bag) wireM wacts view [w] lines = some ends) :
    w' ∈ ends := by
  obtain ⟨w₂, hw₂, hR⟩ := verdict_accepts (hsim_world hh) wireM
    (fun l => psim_world Eq (acts l)) (fun _ _ hR => hR.1) ⟨rfl, rfl⟩ hs hv
  have : w' = w₂ := Prod.ext hR.1 hR.2
  subst this
  exact hw₂

/-- A FIFO network as the driver: `fifo_within_bag` is the obligation. -/
theorem fifo_driver {w w' : World} {lines : List (Line Lab Wire St)}
    (hs : Steps (WStep (Handler.at net fifo) wireM wacts view) w lines w') {n : Nat}
    {ends : List World}
    (hv : verdict n (Handler.at net bag) wireM wacts view [w] lines = some ends) :
    w' ∈ ends :=
  bag_driver (hsim_of_within fifo_within_bag) hs hv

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
  bag_driver flakyFifo_hsim hs hv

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

/-- A failure, logged or not, is not a good end: a line must end in the model's ordinary
results. -/
example : verdict 0 (Handler.at net bag) wireM wacts view [(⟨some 0⟩, [])]
    [⟨.pass 0, [.sendFailed 1], none⟩] = some [] := by
  decide +kernel

/-- A model failure that no operation logs is not a good end. -/
def boom : Prog Net St Unit Unit :=
  .bind (.act (Act.set ⟨none⟩)) fun _ => .act (Act.fail ())

example : verdict 0 (Handler.at net bag) wireM (fun _ : Unit => inWorld (List Nat) boom) view
    [(⟨some 0⟩, [])] [⟨(), [], none⟩] = some [] := by
  decide +kernel

/-- `drain` is a loop: with too little fuel the verdict is "gave up", not a rejection. -/
example : verdict 1 (Handler.at net bag) wireM (fun _ : Unit => inWorld (List Nat) drain) view
    [(⟨none⟩, [1])] [⟨(), [.pending true, .got 1, .pending false], none⟩] = none := by
  decide +kernel

example : verdict 2 (Handler.at net bag) wireM (fun _ : Unit => inWorld (List Nat) drain) view
    [(⟨none⟩, [1])] [⟨(), [.pending true, .got 1, .pending false], none⟩] =
      some [(⟨some 1⟩, [])] := by
  decide +kernel

end Composed.Examples.NetEffect
