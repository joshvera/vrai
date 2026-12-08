import Composed.System

/-!
# Example: a token passed over a network effect

Two nodes pass a token. The network is a user effect `NetOp` with `send` and `recv`; its
handler desugars both to state and choice, so the actions are ordinary `Act` programs and every
theorem of the step layer applies to them. The effect's operations are the boundary a driver
would perform or a log line would record.

* Safety (`safe`): there is always exactly one token, held or in flight, and no action fails.
  It is proved by one Hoare triple per action and `Spec.inv_rule`.
* Liveness (`delivered`): under weak fairness of `deliver`, a token in flight is eventually
  held: `tok = none ~> tok ≠ none`.
-/

namespace Composed.Examples.Net

open TypedTLA

structure St where
  tok : Option Nat
  net : List Nat

/-- The network effect's signature. -/
inductive NetOp : Type → Type where
  | send (dst : Nat) : NetOp Unit
  | recv : NetOp Nat

/-- The handler: `send` appends to the network, `recv` takes any message out of it. -/
def handle : {β : Type} → NetOp β → Act St Unit β
  | _, .send d => Act.modify fun s => { s with net := s.net ++ [d] }
  | _, .recv =>
      Act.bind Act.get fun s => Act.bind (Act.pick (.list s.net)) fun d =>
        Act.bind (Act.set { s with net := s.net.erase d }) fun _ => Act.pure d

/-- Node `i` gives up the token and sends it to the other node. -/
def pass (i : Nat) : Act St Unit Unit :=
  Act.bind Act.get fun s => Act.bind (Act.assume (s.tok = some i)) fun _ =>
    Act.bind (Act.set { s with tok := none }) fun _ => handle (.send (1 - i))

/-- A message is delivered and its destination holds the token. -/
def deliver : Act St Unit Unit :=
  Act.bind (handle .recv) fun d => Act.modify fun s => { s with tok := some d }

def spec : Spec St Unit where
  init s := s.tok = some 0 ∧ s.net = []
  actions := [pass 0, pass 1, deliver]

/-- Exactly one token: held with an empty network, or in flight alone. -/
def Inv (s : St) : Prop :=
  (s.tok ≠ none ∧ s.net = []) ∨ (s.tok = none ∧ ∃ m, s.net = [m])

theorem init_inv : ∀ s, spec.init s → Inv s := by
  rintro s ⟨h1, h2⟩
  exact Or.inl ⟨by rw [h1]; simp, h2⟩

theorem pass_inv (i : Nat) : Act.Triple Inv (pass i) (fun _ => Inv) (fun _ _ => False) := by
  intro s hs
  simp only [pass, handle, Act.wlp_get, Act.wlp_bind, Act.wlp_assume, Act.wlp_set,
    Act.wlp_modify]
  intro ht
  rcases hs with ⟨_, hn⟩ | ⟨hn, _⟩
  · exact Or.inr ⟨rfl, 1 - i, by simp [hn]⟩
  · simp [hn] at ht

theorem deliver_inv : Act.Triple Inv deliver (fun _ => Inv) (fun _ _ => False) := by
  intro s hs
  simp only [deliver, handle, Act.wlp_bind, Act.wlp_get, Act.wlp_pick, Dom.mem_list,
    Act.wlp_set, Act.wlp_pure, Act.wlp_modify]
  intro d hd
  rcases hs with ⟨_, hn⟩ | ⟨_, m, hn⟩
  · rw [hn] at hd; simp at hd
  · rw [hn, List.mem_singleton] at hd
    subst hd
    exact Or.inl ⟨by simp, by simp [hn]⟩

theorem actions_inv :
    ∀ a, a ∈ spec.actions → Act.Triple Inv a (fun _ => Inv) (fun _ _ => False) := by
  intro a ha
  change a ∈ [pass 0, pass 1, deliver] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact pass_inv 0
  · exact pass_inv 1
  · exact deliver_inv

/-- **Safety.** Every behaviour keeps exactly one token, and no action fails. -/
theorem safe {b : Behavior St} (hb : spec.IsBehavior b) :
    Satisfies b (.always (.state (fun s => Inv s ∧ spec.ErrFree s))) :=
  spec.inv_rule init_inv actions_inv hb

theorem pass_needs_tok {i : Nat} {s s' : St} (ht : (pass i).toTransition s s') :
    s.tok = some i := by
  have h : (pass i).wlp (fun _ _ => s.tok = some i) (fun _ _ => False) s := by
    simp [pass, handle]
  obtain ⟨a, ha⟩ := ht
  exact h _ ha

theorem deliver_post {s s' : St} (ht : deliver.toTransition s s') : s'.tok ≠ none := by
  have h : deliver.wlp (fun _ t => t.tok ≠ none) (fun _ _ => False) s := by
    simp [deliver, handle]
  obtain ⟨a, ha⟩ := ht
  exact h _ ha

theorem deliver_enabled {s : St} {m : Nat} (hn : s.net = [m]) :
    deliver.toTransition s { tok := some m, net := [] } := by
  rw [Act.toTransition_iff_wpA]
  simp [deliver, handle, hn]

/-- **Liveness.** Under `WF(deliver)`, a token in flight is eventually held. -/
theorem delivered {b : Behavior St} (hb : spec.IsBehavior b)
    (hwf : WeakFair deliver.toTransition b) :
    Satisfies b (.leadsTo (.state fun s => s.tok = none) (.state fun s => s.tok ≠ none)) := by
  have hinv := spec.reachable_inv init_inv actions_inv hb
  simp only [Satisfies, Behavior.drop, Nat.add_zero]
  intro k hk
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ m, m ≥ k → (b m).tok = none := fun m hm =>
    Classical.byContradiction fun h => hno ⟨m, hm, h⟩
  -- From `k` on, every step is a stutter: `pass` needs the token, `deliver` would hand it out.
  have hconst : ∀ j, b (k + j) = b k := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rcases hb.2 (k + j) with ⟨a, ha, ht⟩ | heq
      · exfalso
        change a ∈ [pass 0, pass 1, deliver] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        have hnone := hall (k + j) (by omega)
        rcases ha with rfl | rfl | rfl
        · have := pass_needs_tok ht; rw [hnone] at this; simp at this
        · have := pass_needs_tok ht; rw [hnone] at this; simp at this
        · exact deliver_post ht (hall (k + j + 1) (by omega))
      · rw [show k + (j + 1) = k + j + 1 by omega, heq, ih]
  have hat : ∀ m, m ≥ k → b m = b k := fun m hm => by
    have := hconst (m - k)
    rwa [Nat.add_sub_of_le hm] at this
  obtain ⟨m0, hm0⟩ : ∃ m, (b k).net = [m] := by
    rcases hinv k with ⟨hne, _⟩ | ⟨_, hm⟩
    · exact absurd hk hne
    · exact hm
  rcases hwf with h | h
  · -- `deliver` stays enabled, so it cannot be disabled infinitely often.
    obtain ⟨m, hm, hdis⟩ := h k
    apply hdis
    rw [hat m hm]
    refine ⟨{ tok := some m0, net := [] }, deliver_enabled hm0, ?_⟩
    intro heq
    rw [← heq] at hk
    simp at hk
  · -- A `deliver` step would hand the token out.
    obtain ⟨m, hm, hs, _⟩ := h k
    exact deliver_post hs (hall (m + 1) (by omega))

end Composed.Examples.Net
