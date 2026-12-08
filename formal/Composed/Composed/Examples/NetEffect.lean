import Composed.Effects

/-!
# Example: one proof, two network handlers

The token-passing system of `Examples/Net.lean`, with the network as a user effect `Net` that
has a specification (`contract`) and two handlers: `bag`, which delivers any message in flight,
and `fifo`, which delivers the oldest. Both refine the contract (`bag_refines`,
`fifo_refines`), so the invariant is proved once, against the contract, and holds under either
handler (`pass_safe`, `deliver_safe`). A driver for a real network is a third handler of the
same signature; it is checked against the model by its logged operations (`Prog.run_handle`),
not by proof.
-/

namespace Composed.Examples.NetEffect

open Composed.Prog

structure St where
  tok : Option Nat
  net : List Nat

/-- The network's signature. -/
inductive Net : Type → Type where
  | send (dst : Nat) : Net Unit
  | recv : Net Nat

/-- The contract: `send` adds its message; `recv` may return any message in flight, and
removes it. -/
def contract : {β : Type} → Net β → (β → St → Prop) → (Unit → St → Prop) → St → Prop
  | _, .send d, Q, _, s => Q () { s with net := s.net ++ [d] }
  | _, .recv, Q, _, s => ∀ d, d ∈ s.net → Q d { s with net := s.net.erase d }

/-- Any message in flight can be delivered. -/
def bag : {β : Type} → Net β → Act St Unit β
  | _, .send d => Act.modify fun s => { s with net := s.net ++ [d] }
  | _, .recv => .get fun s => .choose s.net fun d => .set { s with net := s.net.erase d } (.pure d)

/-- Only the oldest message in flight can be delivered. -/
def fifo : {β : Type} → Net β → Act St Unit β
  | _, .send d => Act.modify fun s => { s with net := s.net ++ [d] }
  | _, .recv => .get fun s =>
      match s.net with
      | [] => Act.oneOf []
      | d :: rest => .set { s with net := rest } (.pure d)

theorem bag_refines : Refines (@bag) (@contract) := by
  intro β c Q Er s h
  cases c with
  | send d => simpa only [bag, contract, Act.wp_modify] using h
  | recv =>
    simp only [bag, Act.wp_get, Act.wp_choose, Act.wp_set, Act.wp_pure]
    exact h

theorem fifo_refines : Refines (@fifo) (@contract) := by
  intro β c Q Er s h
  cases c with
  | send d => simpa only [fifo, contract, Act.wp_modify] using h
  | recv =>
    obtain ⟨tok, net⟩ := s
    cases net with
    | nil => simp [fifo, Act.oneOf]
    | cons d rest =>
      simp only [fifo, Act.wp_get, Act.wp_set, Act.wp_pure]
      have := h d (List.mem_cons_self ..)
      simpa using this

/-- Node `i` gives up the token and sends it to the other node. -/
def pass (i : Nat) : Prog Net St Unit Unit :=
  .base Act.read fun s =>
  .base (Act.assume (s.tok = some i)) fun _ =>
  .base (Act.modify fun s => { s with tok := none }) fun _ =>
  .op (.send (1 - i)) .ret

/-- A message is delivered, and its destination holds the token. -/
def deliver : Prog Net St Unit Unit :=
  .op .recv fun d =>
  .base (Act.modify fun s => { s with tok := some d }) .ret

/-- Every node named, held or in flight, is node 0 or node 1. -/
def Inv (s : St) : Prop := (∀ t, s.tok = some t → t < 2) ∧ ∀ d, d ∈ s.net → d < 2

theorem pass_inv (i : Nat) :
    Prog.Triple (@contract) Inv (pass i) (fun _ => Inv) (fun _ _ => False) := by
  rintro ⟨tok, net⟩ ⟨_, hn⟩
  simp only [pass, Prog.wp, Act.read, Act.wp_get, Act.wp_pure, Act.wp_assume, Act.wp_modify,
    contract, Inv]
  intro _
  refine ⟨fun t ht => (nomatch ht), fun d hd => ?_⟩
  rcases List.mem_append.1 hd with hd | hd
  · exact hn d hd
  · simp only [List.mem_singleton] at hd; omega

theorem deliver_inv :
    Prog.Triple (@contract) Inv deliver (fun _ => Inv) (fun _ _ => False) := by
  rintro ⟨tok, net⟩ ⟨_, hn⟩
  simp only [deliver, Prog.wp, contract, Act.wp_modify, Inv]
  intro d hd
  refine ⟨fun t ht => ?_, fun d' hd' => hn d' (List.mem_of_mem_erase hd')⟩
  cases ht
  exact hn d hd

/-- **One proof, any refining handler.** -/
theorem pass_safe {h : Handler Net St Unit} (hr : Refines h (@contract)) (i : Nat) :
    Act.Triple Inv (handle h (pass i)) (fun _ => Inv) (fun _ _ => False) :=
  triple_handle hr (pass_inv i)

theorem deliver_safe {h : Handler Net St Unit} (hr : Refines h (@contract)) :
    Act.Triple Inv (handle h deliver) (fun _ => Inv) (fun _ _ => False) :=
  triple_handle hr deliver_inv

example (i : Nat) : Act.Triple Inv (handle (@bag) (pass i)) (fun _ => Inv) (fun _ _ => False) :=
  pass_safe bag_refines i
example : Act.Triple Inv (handle (@fifo) deliver) (fun _ => Inv) (fun _ _ => False) :=
  deliver_safe fifo_refines

end Composed.Examples.NetEffect
