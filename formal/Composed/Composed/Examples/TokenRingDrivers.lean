import Composed.Examples.TokenRing

/-!
# Example: token-ring drivers over other state types

`TokenRing.mutex_driver` gives mutual exclusion for the ring over any network handler, over any
state type, that simulates on good outcomes (`HSim`) a network refining the contract, and whose
`new` establishes the relation (`NewSim`). This file gives three such drivers whose state is not
the list of messages in flight, and shows that each ring runs. All statements are proved.

| driver | state | simulates | relation |
|---|---|---|---|
| `bits` | `Fin N → Bool`, one bit per destination | `bag` | the list has no duplicate and holds a token for `i` iff bit `i` is set |
| `lossyBits` | the same, a send may be lost | `lossy` | the same |
| `twoStack` | two lists, a front and a reversed back (the two-stack queue) | `fifo` | the queue is `front ++ back.reverse` |

* `bits_hsim`, `lossyBits_hsim`, `twoStack_hsim`, with `*_newSim`: the obligations.
* `bits_mutex`, `lossyBits_mutex`, `twoStack_mutex`: mutual exclusion in every behaviour, for
  every `N`, as instances of `mutex_driver_all`. None of these handlers has the type `mutex` is
  stated for.
* `bits_moves`, `lossyBits_moves`, `twoStack_moves`: for every `N ≥ 1` the ring over the driver
  has a behaviour in which a node enters, so the instances are not vacuous.
  `twoStack_moves_reversal` goes through the branch that reverses the back stack.
* The relations are not functions of one side in a trivial way: `BitsR` carries an invariant of
  the model (`Nodup`), without which a bit could not stand for a list entry, and `StackR` maps
  many driver states to one queue.
* `NewSim` cannot be dropped (`stale_breaks`): `stale` is `bag` except that `new` leaves a list
  with a duplicate as it is. It meets `HSim` with the bag through `Nodup` (`stale_hsim`), and
  from a start state with two tokens its ring has two holders after one step. So no relation
  meets both obligations for it (`stale_no_newSim`).
* Not shown: a driver that fails. `HSim` allows failures, and `mutex_driver` then says nothing
  about them.
-/

namespace Composed.Examples.TokenRing

open Composed.Prog

variable {N : Nat}

/-! ## A bitmap for the bag -/

/-- One bit per destination: a token for it is in flight. -/
abbrev Bits (N : Nat) := Fin N → Bool

/-- The bag as a bitmap: a send sets the destination's bit, a receive picks a set bit and
clears it. -/
def bits : Handler (Net N) (Bits N) Unit
  | _, .new => Act.set fun _ => false
  | _, .send to _ => Act.bind (Act.modify fun f => upd f to true) fun _ => Act.pure .delivered
  | _, .recv => Act.bind Act.get fun f =>
      Act.bind (Act.pick (.list ((List.finRange N).filter fun i => f i))) fun i =>
      Act.bind (Act.set (upd f i false)) fun _ => Act.pure (i, .token)

/-- The bitmap stands for a duplicate-free list: bit `i` is set iff a token for `i` is in it. -/
def BitsR (f : Bits N) (n : Flight N) : Prop :=
  n.Nodup ∧ ∀ i, f i = true ↔ (i, Msg.token) ∈ n

theorem bitsR_new : BitsR (fun _ : Fin N => false) [] :=
  ⟨List.nodup_nil, fun i => by simp⟩

theorem bitsR_send {f : Bits N} {n : Flight N} (h : BitsR f n) (to : Fin N) :
    BitsR (upd f to true) (n.insert (to, .token)) := by
  refine ⟨insert_nodup _ h.1, fun i => ?_⟩
  rw [List.mem_insert_iff, ← h.2 i]
  by_cases hi : i = to <;> simp [upd, hi]

theorem bitsR_recv {f : Bits N} {n : Flight N} (h : BitsR f n) (i : Fin N) :
    BitsR (upd f i false) (n.erase (i, .token)) := by
  refine ⟨h.1.erase _, fun j => ?_⟩
  rw [h.1.mem_erase_iff, ← h.2 j]
  by_cases hj : j = i <;> simp [upd, hj]

/-- What a good run of each operation of `bits` is. -/
theorem bits_send_run {to : Fin N} {m : Msg} {f f' : Bits N} {b : Sent}
    (ho : (bits _ (.send to m)).Run f (.ok b f')) : b = .delivered ∧ f' = upd f to true := by
  have : (Out.ok b f' : Out (Bits N) Unit Sent) = .ok .delivered (upd f to true) := by
    simpa [bits, Act.run_bind, Act.modify, Act.run_det, Act.run_pure] using ho
  cases this
  exact ⟨rfl, rfl⟩

theorem bits_recv_run {f f' : Bits N} {p : Fin N × Msg}
    (ho : (bits _ .recv).Run f (.ok p f')) :
    f p.1 = true ∧ p = (p.1, .token) ∧ f' = upd f p.1 false := by
  obtain ⟨i, hi, ho⟩ := Act.run_pick_bind.1 (Act.run_get_bind.1 ho)
  have : (Out.ok p f' : Out (Bits N) Unit (Fin N × Msg)) = .ok (i, .token) (upd f i false) := by
    simpa [Act.run_bind, Act.run_set, Act.run_pure] using ho
  cases this
  exact ⟨by simpa [Dom.mem_list] using hi, rfl, rfl⟩

theorem bag_send_run (to : Fin N) (m : Msg) (n : Flight N) :
    (bag _ (.send to m)).Run n (.ok .delivered (n.insert (to, m))) :=
  Act.Run.bindOk (Act.run_det.2 rfl) (Act.run_pure.2 rfl)

theorem bag_recv_run {n : Flight N} {p : Fin N × Msg} (hp : p ∈ n) :
    (bag _ .recv).Run n (.ok p (n.erase p)) :=
  Act.run_get_bind.2 (Act.run_pick_bind.2 ⟨p, hp,
    Act.Run.bindOk (Act.run_set.2 rfl) (Act.run_pure.2 rfl)⟩)

/-- **The bitmap simulates the bag.** -/
theorem bits_hsim : HSim BitsR (bits (N := N)) bag := by
  intro β c f n b f' hR ho
  cases c with
  | new =>
    cases Act.run_set.1 ho
    exact ⟨[], Act.run_set.2 rfl, bitsR_new⟩
  | send to m =>
    obtain ⟨rfl, rfl⟩ := bits_send_run ho
    cases m
    exact ⟨_, bag_send_run to .token n, bitsR_send hR to⟩
  | recv =>
    obtain ⟨hi, hb, rfl⟩ := bits_recv_run ho
    rw [hb]
    exact ⟨_, bag_recv_run ((hR.2 _).1 hi), bitsR_recv hR _⟩

/-- Its `new` clears every bit, from any state; the bag's `new` empties the list. -/
theorem bits_newSim : NewSim BitsR (bits (N := N)) bag := by
  intro t t' ho
  cases Act.run_set.1 ho
  exact ⟨[], [], Act.run_set.2 rfl, bitsR_new⟩

/-- **Mutual exclusion for the ring over the bitmap**, for every `N`. -/
theorem bits_mutex {b : TypedTLA.Behavior (St N × Bits N)} (hb : (ring bits).IsBehavior b) :
    ∀ k, at_most_one (b k).1 :=
  mutex_driver_all bag_refines bits_hsim bits_newSim hb

theorem bits_can_move (hN : 0 < N) :
    Moves (bits (N := N)) hN (fun _ => false) (upd (fun _ => false) (succ ⟨0, hN⟩) true)
      (upd (upd (fun _ => false) (succ ⟨0, hN⟩) true) (succ ⟨0, hN⟩) false) :=
  ⟨⟨fun _ => false, Act.run_set.2 rfl⟩,
    Act.Run.bindOk (Act.run_det.2 rfl) (Act.run_pure.2 rfl),
    Act.run_get_bind.2 (Act.run_pick_bind.2 ⟨succ ⟨0, hN⟩, by simp [Dom.mem_list, upd],
      Act.Run.bindOk (Act.run_set.2 rfl) (Act.run_pure.2 rfl)⟩)⟩

/-- **The ring over the bitmap runs, for every `N ≥ 1`**: a behaviour in which a node enters. -/
theorem bits_moves (hN : 0 < N) : ∃ b, (ring (bits (N := N))).IsBehavior b ∧ Enters hN b :=
  let ⟨b, hb, he, _⟩ := ring_moves (bits_can_move hN)
  ⟨b, hb, he⟩

/-! ## The bitmap with losses -/

/-- The bitmap, except that a send may be lost, and the sender is told. -/
def lossyBits : Handler (Net N) (Bits N) Unit
  | _, .new => bits _ .new
  | _, .send to m => Act.bind (Act.pick (.list [true, false])) fun ok =>
      if ok then bits _ (.send to m) else Act.pure .lost
  | _, .recv => bits _ .recv

/-- **The lossy bitmap simulates the lossy bag**, through the same relation. -/
theorem lossyBits_hsim : HSim BitsR (lossyBits (N := N)) lossy := by
  intro β c f n b f' hR ho
  cases c with
  | new => exact bits_hsim _ .new f n b f' hR ho
  | recv => exact bits_hsim _ .recv f n b f' hR ho
  | send to m =>
    obtain ⟨ok, -, ho⟩ := Act.run_pick_bind.1 ho
    cases ok with
    | true =>
      obtain ⟨n', hn', hR'⟩ := bits_hsim _ (.send to m) f n b f' hR ho
      exact ⟨n', Act.run_pick_bind.2 ⟨true, by simp [Dom.mem_list], hn'⟩, hR'⟩
    | false =>
      cases Act.run_pure.1 ho
      exact ⟨n, Act.run_pick_bind.2 ⟨false, by simp [Dom.mem_list], Act.run_pure.2 rfl⟩, hR⟩

theorem lossyBits_newSim : NewSim BitsR (lossyBits (N := N)) lossy := bits_newSim

/-- **Mutual exclusion for the ring over the lossy bitmap**, for every `N`. -/
theorem lossyBits_mutex {b : TypedTLA.Behavior (St N × Bits N)}
    (hb : (ring lossyBits).IsBehavior b) : ∀ k, at_most_one (b k).1 :=
  mutex_driver_all lossy_refines lossyBits_hsim lossyBits_newSim hb

/-- **The ring over the lossy bitmap runs, for every `N ≥ 1`.** -/
theorem lossyBits_moves (hN : 0 < N) :
    ∃ b, (ring (lossyBits (N := N))).IsBehavior b ∧ Enters hN b :=
  let m := bits_can_move hN
  let ⟨b, hb, he, _⟩ := ring_moves (h := lossyBits) (hN := hN)
    ⟨m.new, Act.run_pick_bind.2 ⟨true, by simp [Dom.mem_list], m.send⟩, m.recv⟩
  ⟨b, hb, he⟩

/-! ## A two-stack queue for the FIFO network -/

/-- A queue as two stacks: receives pop the front, sends push on the back. -/
abbrev TwoStack (N : Nat) := Flight N × Flight N

/-- The FIFO network as a two-stack queue. A receive pops the front; when the front is empty it
reverses the back into the front first. On an empty queue it has no outcome, like `fifo`. -/
def twoStack : Handler (Net N) (TwoStack N) Unit
  | _, .new => Act.set ([], [])
  | _, .send to m =>
      Act.bind (Act.modify fun q => (q.1, (to, m) :: q.2)) fun _ => Act.pure .delivered
  | _, .recv => Act.bind Act.get fun q =>
      match q.1 with
      | p :: front => Act.bind (Act.set (front, q.2)) fun _ => Act.pure p
      | [] =>
        match q.2.reverse with
        | p :: front => Act.bind (Act.set (front, [])) fun _ => Act.pure p
        | [] => Act.pick (.list [])

/-- The queue a pair of stacks stands for. Many pairs stand for one queue. -/
def StackR (q : TwoStack N) (n : Flight N) : Prop := n = q.1 ++ q.2.reverse

theorem fifo_send_run (to : Fin N) (m : Msg) (n : Flight N) :
    (fifo _ (.send to m)).Run n (.ok .delivered (n ++ [(to, m)])) :=
  Act.Run.bindOk (Act.run_det.2 rfl) (Act.run_pure.2 rfl)

theorem fifo_recv_run (p : Fin N × Msg) (rest : Flight N) :
    (fifo _ .recv).Run (p :: rest) (.ok p rest) :=
  Act.run_get_bind.2 (Act.Run.bindOk (Act.run_set.2 rfl) (Act.run_pure.2 rfl))

/-- A good receive of the two-stack queue returns the head of the queue it stands for and
leaves a pair that stands for the tail. -/
theorem twoStack_recv_run {q q' : TwoStack N} {p : Fin N × Msg}
    (ho : (twoStack _ .recv).Run q (.ok p q')) :
    q.1 ++ q.2.reverse = p :: (q'.1 ++ q'.2.reverse) := by
  obtain ⟨front, back⟩ := q
  have ho := Act.run_get_bind.1 ho
  cases front with
  | cons p' front =>
    have : (Out.ok p q' : Out (TwoStack N) Unit (Fin N × Msg)) = .ok p' (front, back) := by
      simpa [Act.run_bind, Act.run_set, Act.run_pure] using ho
    cases this
    rfl
  | nil =>
    simp only at ho
    cases hrev : back.reverse with
    | nil =>
      rw [hrev] at ho
      obtain ⟨x, hx, _⟩ := Act.run_pick.1 ho
      cases hx
    | cons p' front =>
      rw [hrev] at ho
      have : (Out.ok p q' : Out (TwoStack N) Unit (Fin N × Msg)) = .ok p' (front, []) := by
        simpa [Act.run_bind, Act.run_set, Act.run_pure] using ho
      cases this
      simp

/-- **The two-stack queue simulates the FIFO network.** -/
theorem twoStack_hsim : HSim StackR (twoStack (N := N)) fifo := by
  intro β c q n b q' hR ho
  cases c with
  | new =>
    cases Act.run_set.1 ho
    exact ⟨[], Act.run_set.2 rfl, rfl⟩
  | send to m =>
    have : (Out.ok b q' : Out (TwoStack N) Unit Sent) = .ok .delivered (q.1, (to, m) :: q.2) := by
      simpa [twoStack, Act.run_bind, Act.modify, Act.run_det, Act.run_pure] using ho
    cases this
    refine ⟨_, fifo_send_run to m n, ?_⟩
    simp [StackR, show n = q.1 ++ q.2.reverse from hR]
  | recv =>
    have h := twoStack_recv_run ho
    have hn : n = b :: (q'.1 ++ q'.2.reverse) := (show n = q.1 ++ q.2.reverse from hR).trans h
    subst hn
    exact ⟨_, fifo_recv_run b _, rfl⟩

theorem twoStack_newSim : NewSim StackR (twoStack (N := N)) fifo := by
  intro t t' ho
  cases Act.run_set.1 ho
  exact ⟨[], [], Act.run_set.2 rfl, rfl⟩

/-- **Mutual exclusion for the ring over the two-stack queue**, for every `N`. -/
theorem twoStack_mutex {b : TypedTLA.Behavior (St N × TwoStack N)}
    (hb : (ring twoStack).IsBehavior b) : ∀ k, at_most_one (b k).1 :=
  mutex_driver_all fifo_refines twoStack_hsim twoStack_newSim hb

/-- The token's move goes through the reversal: it is pushed on the back, and the receive finds
the front empty. -/
theorem twoStack_can_move (hN : 0 < N) :
    Moves (twoStack (N := N)) hN ([], []) ([], [(succ ⟨0, hN⟩, .token)]) ([], []) :=
  ⟨⟨([], []), Act.run_set.2 rfl⟩,
    Act.Run.bindOk (Act.run_det.2 rfl) (Act.run_pure.2 rfl),
    Act.run_get_bind.2 (Act.Run.bindOk (Act.run_set.2 rfl) (Act.run_pure.2 rfl))⟩

/-- **The ring over the two-stack queue runs, for every `N ≥ 1`**, with the token on the back
stack at step 1 (`twoStack_moves_reversal`). -/
theorem twoStack_moves_reversal (hN : 0 < N) :
    ∃ b, (ring (twoStack (N := N))).IsBehavior b ∧ Enters hN b ∧
      (b 1).2 = ([], [(succ ⟨0, hN⟩, .token)]) :=
  let ⟨b, hb, he, _, h1, _⟩ := ring_moves (twoStack_can_move hN)
  ⟨b, hb, he, h1⟩

theorem twoStack_moves (hN : 0 < N) :
    ∃ b, (ring (twoStack (N := N))).IsBehavior b ∧ Enters hN b :=
  let ⟨b, hb, he, _⟩ := twoStack_moves_reversal hN
  ⟨b, hb, he⟩

/-! ## `NewSim` cannot be dropped -/

/-- The bag, except that `new` leaves a list with a duplicate as it is. -/
def stale : Handler (Net 2) (Flight 2) Unit
  | _, .new => Act.modify fun n => if n.Nodup then [] else n
  | _, .send to m => bag _ (.send to m)
  | _, .recv => bag _ .recv

/-- It simulates the bag on the duplicate-free lists, which its operations keep. -/
theorem stale_hsim : HSim (fun a b => a = b ∧ a.Nodup) stale (bag (N := 2)) := by
  refine hsim_inv fun β c n b n' hI ho => ?_
  cases c with
  | new =>
    have : (Out.ok b n' : Out (Flight 2) Unit Unit) = .ok () [] := by
      simpa [stale, Act.modify, Act.run_det, hI] using ho
    cases this
    exact ⟨Act.run_set.2 rfl, List.nodup_nil⟩
  | send to m => exact ⟨ho, bag_nodup _ (.send to m) n hI _ ho⟩
  | recv => exact ⟨ho, bag_nodup _ .recv n hI _ ho⟩

/-- Two tokens for node 1, which `stale.new` does not clear. -/
def twoTokens : Flight 2 := [(1, .token), (1, .token)]

/-- **Without `NewSim`, mutual exclusion fails**: a behaviour of the ring over `stale` in which
nodes 0 and 1 both hold the token after one step. -/
theorem stale_breaks : ∃ b, (ring stale).IsBehavior b ∧ ¬ at_most_one (b 1).1 := by
  have hnew : (stale _ .new).Run twoTokens (.ok () twoTokens) := Act.run_det.2 (by decide)
  have hnext : (ring stale).next (⟨fun n => n.val == 0⟩, twoTokens)
      (⟨upd (fun n => n.val == 0) 1 true⟩, [(1, .token)]) :=
    next_deliver stale 1 (bag_recv_run (n := twoTokens) (List.mem_cons_self ..))
  refine ⟨fun k => match k with
    | 0 => (⟨fun n => n.val == 0⟩, twoTokens)
    | _ + 1 => (⟨upd (fun n => n.val == 0) 1 true⟩, [(1, .token)]),
    ⟨(ring_init_iff stale _).2 ⟨rfl, twoTokens, hnew⟩, fun i => ?_⟩, by decide⟩
  match i with
  | 0 => exact .inl hnext
  | _ + 1 => exact .inr rfl

/-- So no relation meets both obligations for `stale`. -/
theorem stale_no_newSim (R : Flight 2 → Flight 2 → Prop) (hh : HSim R stale (bag (N := 2))) :
    ¬ NewSim R stale bag := fun hnew =>
  let ⟨_, hb, hk⟩ := stale_breaks
  hk (mutex_driver_all bag_refines hh hnew hb 1)

end Composed.Examples.TokenRing
