import Composed.EffectReplay

/-!
# Example: one proof, two network handlers, one replayed log

The token-passing system of `Examples/Net.lean`, with the network as a user effect `Net` that
has a specification (`contract`) and two handlers: `bag`, which delivers any message in flight,
and `fifo`, which delivers the oldest. Both refine the contract (`bag_refines`,
`fifo_refines`), so the invariant is proved once, against the contract, and holds under either
handler (`pass_safe`, `deliver_safe`, `drain_safe`; `drain` is a loop). A driver for a real
network is a third handler of the same signature; it is checked against the model by its logged
operations, not by proof: `wire_log` replays a three-line log under `bag`, and a lossy
network's failed send is accepted as a logged error.
-/

namespace Composed.Examples.NetEffect

open Composed.Prog

structure St where
  tok : Option Nat
  net : List Nat
  deriving DecidableEq

/-- The network's signature. -/
inductive Net : Type → Type where
  | send (dst : Nat) : Net Unit
  | recv : Net Nat

/-- The contract: `send` adds its message; `recv` may return any message in flight, and
removes it. -/
def contract : OpSpec Net St Unit
  | _, .send d, Q, _, s => Q () { s with net := s.net ++ [d] }
  | _, .recv, Q, _, s => ∀ d, d ∈ s.net → Q d { s with net := s.net.erase d }

/-- Any message in flight can be delivered. -/
def bag : Handler Net St Unit
  | _, .send d => Act.modify fun s => { s with net := s.net ++ [d] }
  | _, .recv => Act.bind Act.get fun s =>
      Act.bind (Act.pick (.list s.net)) fun d =>
      Act.bind (Act.set { s with net := s.net.erase d }) fun _ => Act.pure d

/-- Only the oldest message in flight can be delivered. -/
def fifo : Handler Net St Unit
  | _, .send d => Act.modify fun s => { s with net := s.net ++ [d] }
  | _, .recv => Act.bind Act.get fun s =>
      match s.net with
      | [] => Act.pick (.list [])
      | d :: rest => Act.bind (Act.set { s with net := rest }) fun _ => Act.pure d

theorem bag_refines : Refines bag contract := by
  intro β c Q Er s h
  cases c with
  | send d => simpa only [bag, contract, Act.wlp_modify] using h
  | recv =>
    simp only [bag, Act.wlp_bind, Act.wlp_get, Act.wlp_pick, Dom.mem_list, Act.wlp_set,
      Act.wlp_pure]
    exact h

theorem fifo_refines : Refines fifo contract := by
  intro β c Q Er s h
  cases c with
  | send d => simpa only [fifo, contract, Act.wlp_modify] using h
  | recv =>
    obtain ⟨tok, net⟩ := s
    cases net with
    | nil => simp [fifo]
    | cons d rest =>
      simp only [fifo, Act.wlp_bind, Act.wlp_get, Act.wlp_set, Act.wlp_pure]
      have := h d (List.mem_cons_self ..)
      simpa using this

/-- Node `i` gives up the token and sends it to the other node. -/
def pass (i : Nat) : Prog Net St Unit Unit :=
  .bind (.act Act.get) fun s =>
  .bind (.act (Act.assume (s.tok = some i))) fun _ =>
  .bind (.act (Act.modify fun s => { s with tok := none })) fun _ =>
  .op (.send (1 - i))

/-- A message is delivered, and its destination holds the token. -/
def deliver : Prog Net St Unit Unit :=
  .bind (.op .recv) fun d =>
  .act (Act.modify fun s => { s with tok := some d })

/-- Deliver until nothing is in flight: a loop. -/
def drain : Prog Net St Unit Unit :=
  .loop (fun _ =>
    .bind (.act Act.get) fun s =>
    if s.net = [] then .act (Act.pure (.inr ()))
    else .bind deliver fun _ => .act (Act.pure (.inl ()))) ()

/-- Every node named, held or in flight, is node 0 or node 1. -/
def Inv (s : St) : Prop := (∀ t, s.tok = some t → t < 2) ∧ ∀ d, d ∈ s.net → d < 2

theorem pass_inv (i : Nat) (s : St) (hs : Inv s) :
    Prog.wlp contract (pass i) (fun _ => Inv) (fun _ _ => False) s := by
  obtain ⟨tok, net⟩ := s
  obtain ⟨_, hn⟩ := hs
  simp only [pass, Prog.wlp, Act.wlp_get, Act.wlp_assume, Act.wlp_modify, contract, Inv]
  intro _
  refine ⟨fun t ht => (nomatch ht), fun d hd => ?_⟩
  rcases List.mem_append.1 hd with hd | hd
  · exact hn d hd
  · simp only [List.mem_singleton] at hd; omega

theorem deliver_inv (s : St) (hs : Inv s) :
    Prog.wlp contract deliver (fun _ => Inv) (fun _ _ => False) s := by
  obtain ⟨tok, net⟩ := s
  obtain ⟨_, hn⟩ := hs
  simp only [deliver, Prog.wlp, contract, Act.wlp_modify, Inv]
  intro d hd
  refine ⟨fun t ht => ?_, fun d' hd' => hn d' (List.mem_of_mem_erase hd')⟩
  cases ht
  exact hn d hd

theorem drain_inv (s : St) (hs : Inv s) :
    Prog.wlp contract drain (fun _ => Inv) (fun _ _ => False) s := by
  refine ⟨fun _ => Inv, hs, fun _ s' hI => ?_⟩
  simp only [Prog.wlp, Act.wlp_get]
  split
  · simpa [Prog.wlp, Act.sumPost] using hI
  · simp only [Prog.wlp, Act.wlp_pure, Act.sumPost]
    exact deliver_inv s' hI

/-- **One proof, any refining handler.** -/
theorem pass_safe {h : Handler Net St Unit} (hr : Refines h contract) (i : Nat) :
    Act.Triple Inv (handle h (pass i)) (fun _ => Inv) (fun _ _ => False) :=
  fun s hs => soundness hr _ _ _ s (pass_inv i s hs)

theorem deliver_safe {h : Handler Net St Unit} (hr : Refines h contract) :
    Act.Triple Inv (handle h deliver) (fun _ => Inv) (fun _ _ => False) :=
  fun s hs => soundness hr _ _ _ s (deliver_inv s hs)

theorem drain_safe {h : Handler Net St Unit} (hr : Refines h contract) :
    Act.Triple Inv (handle h drain) (fun _ => Inv) (fun _ _ => False) :=
  fun s hs => soundness hr _ _ _ s (drain_inv s hs)

example (i : Nat) : Act.Triple Inv (handle bag (pass i)) (fun _ => Inv) (fun _ _ => False) :=
  pass_safe bag_refines i
example : Act.Triple Inv (handle fifo drain) (fun _ => Inv) (fun _ _ => False) :=
  drain_safe fifo_refines

/-! ## Replaying a wire log -/

/-- What a network driver writes per operation. -/
inductive Wire where
  | sent (d : Nat)
  | got (d : Nat)
  | sendFailed (d : Nat)
  | recvFailed
  deriving DecidableEq

def wireM : Matcher Net Unit Wire where
  enc := fun
    | ⟨.send d, .ok ()⟩ => .sent d
    | ⟨.recv, .ok d⟩ => .got d
    | ⟨.send d, .error ()⟩ => .sendFailed d
    | ⟨.recv, .error ()⟩ => .recvFailed
  test := fun
    | _, .send d, w, .ok () => w == .sent d
    | _, .recv, w, .ok d => w == .got d
    | _, .send d, w, .error () => w == .sendFailed d
    | _, .recv, w, .error () => w == .recvFailed
  test_iff := by
    intro β c w x
    cases c <;> cases x <;> simp [beq_iff_eq]
  enc_inj := by
    rintro ⟨c, x⟩ ⟨c', x'⟩ he
    cases c <;> cases c' <;> cases x <;> cases x' <;> simp_all

/-- The labelled actions: pass from node `i`, or deliver. -/
inductive Lab where
  | pass (i : Nat)
  | deliver
  deriving DecidableEq

def acts : Lab → Prog Net St Unit Unit
  | .pass i => pass i
  | .deliver => deliver

/-- Node 0 passes, node 1 is delivered the token, node 1 passes. Under `bag` the delivery could
pick any message in flight; the log names it, so only that branch goes on to the next line. -/
def log : List (Lab × List Wire) :=
  [(.pass 0, [.sent 1]), (.deliver, [.got 1]), (.pass 1, [.sent 0])]

/-- **The log is a behaviour of the model under `bag`, and it ends only here.** -/
theorem wire_log (s' : St) :
    Steps (WStep bag wireM acts) ⟨some 0, []⟩ log s' ↔ s' = ⟨none, [0]⟩ := by
  have hv : verdict 0 bag wireM acts [⟨some 0, []⟩] log = some [⟨none, [0]⟩] := by
    decide +kernel
  rw [← List.mem_singleton, verdict_exact hv]
  simp

/-- A log that claims node 0 was delivered is rejected, and the rejection is a verdict. -/
example : verdict 0 bag wireM acts [⟨some 0, []⟩]
    [(.pass 0, [.sent 1]), (.deliver, [.got 0])] = some [] := by
  decide +kernel

/-- A network that may lose a send by failing it. -/
def lossy : Handler Net St Unit
  | _, .send d => Act.bind (Act.pick (.list [true, false])) fun ok =>
      if ok then Act.modify fun s => { s with net := s.net ++ [d] } else Act.fail ()
  | _, .recv => bag _ .recv

/-- A failed send is a logged event: the line is accepted and ends where the error was raised
(the token already given up, nothing in flight). -/
example : verdict 0 lossy wireM acts [⟨some 0, []⟩] [(.pass 0, [.sendFailed 1])] =
    some [⟨none, []⟩] := by
  decide +kernel

/-- `drain` is a loop: with too little fuel the verdict is "gave up", not a rejection. -/
example : verdict 1 bag wireM (fun _ : Unit => drain) [⟨none, [1]⟩] [((), [.got 1])] = none := by
  decide +kernel

example : verdict 2 bag wireM (fun _ : Unit => drain) [⟨none, [1]⟩] [((), [.got 1])] =
    some [⟨some 1, []⟩] := by
  decide +kernel

end Composed.Examples.NetEffect
