import Composed.EffectReplay
import Composed.System
import Composed.Finite

/-!
# Example: the token ring of the paper's Figure 1, mutual exclusion over any network

A port of `spock/examples/effects/token_ring.spock` (F0014, PR 1): `N` nodes, an interface
`Net` with `new`, `send` and `recv`, a send that reports `Sent.delivered` or `Sent.lost`, and
three handlers: `bag` (the source's `Bag`, a set of messages in flight), `fifo` (`Fifo`, a
queue) and `lossy` (`Lossy`, a set that may lose a send and says so).

* The network contract (`contract`): `new` empties the network; `send` adds the message to the
  messages in flight, as a multiset or as a set (`Adds`), or reports it lost and changes
  nothing; `recv` returns a message in flight and removes it. Each handler refines it
  (`bag_refines`, `fifo_refines`, `lossy_refines`).
* **Mutual exclusion is proved once, against the contract.** The inductive invariant is
  `holders + tokens in flight = 1` (`Inv`); each action's triple is proved from the contract
  (`init_inv`, `pass_inv`, `deliver_inv`, `next_inv`), so `mutex` holds in every behaviour
  of the ring under every handler that refines the contract, and `at_most_one` (the figure's
  invariant, `holders ≤ 1`) follows. The contract and `mutex` are over handlers whose state is
  the list of messages in flight; `NetEffect.lean` shows how `HSim` carries such results to
  drivers over other state types. `bag_mutex`, `fifo_mutex` and `lossy_mutex` are the three
  models of the figure, for every `N` (`mutex_all`; `N = 0` has no holder at all).
* The theorem is not vacuous, and the contract's `send` clause cannot be dropped: for `N = 3`, each model has a
  behaviour from its initial state in which the token goes round the ring (`bag_lap`,
  `fifo_lap`, `lossy_lap`, the last with a lost send first, `lossy_loses`), checked by
  evaluation; a network
  that delivers each send twice (`dup`) reaches two holders in five steps (`dup_breaks_mutex`),
  so it does not refine the contract (`dup_not_refines`).
* Deviations from the source. Nodes are `Fin N` (Spock's `0..N` is half-open, as `(n + 1) % N`
  needs). Sets are lists: `bag` and `lossy` insert with `List.insert`, keep their lists free of
  duplicates (`bag_nodup`, `lossy_nodup`, per operation; `new` starts empty), and on such lists `List.erase` is the source's set
  difference (`erase_eq_diff`); `fifo` appends. `fifo.recv` on an empty queue has no outcome,
  the source's `require`. The `live` model (fairness and the refinement to `ring_spec`) is not
  ported (the source says its certificate is checked in CI).
-/

namespace Composed.Examples.TokenRing

open Composed.Prog

/-! ## Types and the interface -/

inductive Msg where
  | token
  deriving DecidableEq

inductive Sent where
  | delivered
  | lost
  deriving DecidableEq

/-- The interface `Net` of the figure, over nodes `Fin N`. -/
inductive Net (N : Nat) : Type → Type where
  | new : Net N Unit
  | send (to : Fin N) (m : Msg) : Net N Sent
  | recv : Net N (Fin N × Msg)

/-- Messages in flight, the state every network handler here keeps. -/
abbrev Flight (N : Nat) := List (Fin N × Msg)

variable {N : Nat}

/-- `send x` turns `n` into `n'`: `n'` is `x :: n` up to order (a multiset or a queue), or `x`
was already there and nothing changes (a set). -/
def Adds {α : Type} (x : α) (n n' : List α) : Prop := n'.Perm (x :: n) ∨ (x ∈ n ∧ n' = n)

/-- **The network contract.** `new` empties the network; `send` adds its message or reports it
lost and changes nothing; `recv` returns any message in flight and removes one copy of it,
leaving the rest in any order. `Adds` admits a set's send, which leaves a message already in
flight alone; under the ring's invariant that case cannot arise (a sender holds the token, so
nothing is in flight), and admitting it only weakens the contract. -/
def contract : OpSpec (Net N) (Flight N) Unit
  | _, .new, Q, _, _ => Q () []
  | _, .send to m, Q, _, n => (∀ n', Adds (to, m) n n' → Q .delivered n') ∧ Q .lost n
  | _, .recv, Q, _, n => ∀ p n', p ∈ n → n'.Perm (n.erase p) → Q p n'

/-! ## The three networks of the figure -/

/-- `Bag`: a set of messages in flight, any of which may be delivered. -/
def bag : Handler (Net N) (Flight N) Unit
  | _, .new => Act.set []
  | _, .send to m => Act.bind (Act.modify fun n => n.insert (to, m)) fun _ => Act.pure .delivered
  | _, .recv => Act.bind Act.get fun n =>
      Act.bind (Act.pick (.list n)) fun p =>
      Act.bind (Act.set (n.erase p)) fun _ => Act.pure p

/-- `Fifo`: a queue; only the oldest message may be delivered. -/
def fifo : Handler (Net N) (Flight N) Unit
  | _, .new => Act.set []
  | _, .send to m => Act.bind (Act.modify fun n => n ++ [(to, m)]) fun _ => Act.pure .delivered
  | _, .recv => Act.bind Act.get fun n =>
      match n with
      | [] => Act.pick (.list [])
      | p :: rest => Act.bind (Act.set rest) fun _ => Act.pure p

/-- `Lossy`: the bag, except that a send may be lost, and the sender is told. -/
def lossy : Handler (Net N) (Flight N) Unit
  | _, .new => bag _ .new
  | _, .send to m => Act.bind (Act.pick (.list [true, false])) fun ok =>
      if ok then bag _ (.send to m) else Act.pure .lost
  | _, .recv => bag _ .recv

theorem adds_insert {α : Type} [DecidableEq α] (x : α) (n : List α) : Adds x n (n.insert x) := by
  by_cases hx : x ∈ n
  · exact .inr ⟨hx, List.insert_of_mem hx⟩
  · rw [List.insert_of_not_mem hx]; exact .inl (List.Perm.refl _)

theorem adds_append {α : Type} (x : α) (n : List α) : Adds x n (n ++ [x]) :=
  .inl (List.perm_append_singleton x n)

theorem bag_refines : Refines (bag (N := N)) contract := by
  intro β c Q Er n h
  cases c with
  | new => simpa only [bag, contract, Act.wlp_set] using h
  | send to m =>
    simpa only [bag, Act.wlp_bind, Act.wlp_modify, Act.wlp_pure] using h.1 _ (adds_insert _ _)
  | recv =>
    simp only [bag, Act.wlp_bind, Act.wlp_get, Act.wlp_pick, Dom.mem_list, Act.wlp_set,
      Act.wlp_pure]
    exact fun p hp => h p _ hp (List.Perm.refl _)

theorem fifo_refines : Refines (fifo (N := N)) contract := by
  intro β c Q Er n h
  cases c with
  | new => simpa only [fifo, contract, Act.wlp_set] using h
  | send to m =>
    simpa only [fifo, Act.wlp_bind, Act.wlp_modify, Act.wlp_pure] using h.1 _ (adds_append _ _)
  | recv =>
    cases n with
    | nil => simp [fifo]
    | cons p rest =>
      simp only [fifo, Act.wlp_bind, Act.wlp_get, Act.wlp_set, Act.wlp_pure]
      simpa using h p rest (List.mem_cons_self ..) (by simp)

theorem lossy_refines : Refines (lossy (N := N)) contract := by
  intro β c Q Er n h
  cases c with
  | new => exact bag_refines _ .new Q Er n h
  | send to m =>
    simp only [lossy, Act.wlp_bind, Act.wlp_pick, Dom.mem_list]
    intro ok _
    cases ok
    · simpa only [Bool.false_eq_true, ↓reduceIte, Act.wlp_pure] using h.2
    · exact bag_refines _ (.send to m) Q Er n h
  | recv => exact bag_refines _ .recv Q Er n h

/-! ## The ring -/

/-- The ring's own state: who holds the token. The network is not here; it is the handler's. -/
structure St (N : Nat) where
  has : Fin N → Bool

instance : DecidableEq (St N) := fun a b =>
  decidable_of_iff (∀ i, a.has i = b.has i) (by
    obtain ⟨f⟩ := a; obtain ⟨g⟩ := b
    simp only [St.mk.injEq]
    exact ⟨funext, fun h _ => h ▸ rfl⟩)

/-- `has.update(n, b)`. -/
def upd (f : Fin N → Bool) (n : Fin N) (b : Bool) : Fin N → Bool :=
  fun m => if m = n then b else f m

/-- `(n + 1) % N`. -/
def succ (n : Fin N) : Fin N := ⟨(n.val + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt n.isLt)⟩

/-- `State::init`: a new network, and node 0 holds the token. -/
def init : Prog (Net N) (St N) Unit Unit :=
  .bind (.op .new) fun _ => .act (Act.set ⟨fun n => n.val == 0⟩)

/-- `State::pass`: the holder sends the token on. A lost send is a result: the holder keeps the
token. -/
def pass (n : Fin N) : Prog (Net N) (St N) Unit Unit :=
  .bind (.act Act.get) fun s =>
  .bind (.act (Act.assume (s.has n = true))) fun _ =>
  .bind (.op (.send (succ n) .token)) fun
    | .delivered => .act (Act.set ⟨upd s.has n false⟩)
    | .lost => .act (Act.pure ())

/-- `State::deliver`: a message is received, and its destination holds the token. -/
def deliver : Prog (Net N) (St N) Unit Unit :=
  .bind (.op .recv) fun
    | (to, .token) => .act (Act.modify fun s => ⟨upd s.has to true⟩)

/-- `State::next`: some node passes, or a message is delivered. -/
def next : Prog (Net N) (St N) Unit Unit :=
  .bind (.act (Act.pick (.list (none :: (List.finRange N).map some)))) fun
    | some n => pass n
    | none => deliver

/-- `State::holders`. -/
def holders (s : St N) : Nat := (List.finRange N).countP s.has

/-- `State::at_most_one`, the figure's invariant. -/
def at_most_one (s : St N) : Prop := holders s ≤ 1

/-! ## Counting holders -/

theorem countP_upd {l : List (Fin N)} (hl : l.Nodup) {n : Fin N} (hn : n ∈ l)
    (f : Fin N → Bool) (b : Bool) :
    l.countP (upd f n b) + (if f n then 1 else 0) = l.countP f + (if b then 1 else 0) := by
  induction l with
  | nil => cases hn
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.1 hl
    simp only [List.countP_cons]
    by_cases han : a = n
    · subst han
      have : t.countP (upd f a b) = t.countP f :=
        List.countP_congr fun x hx => by
          simp only [upd, ite_eq_right_iff.2 (fun h : x = a => absurd (h ▸ hx) ha)]
      simp only [this, upd, ↓reduceIte]
      omega
    · have hnt : n ∈ t := (List.mem_cons.1 hn).resolve_left (Ne.symm han)
      have := ih ht hnt
      simp only [upd, han, ↓reduceIte] at this ⊢
      omega

theorem holders_upd (s : St N) (n : Fin N) (b : Bool) :
    holders ⟨upd s.has n b⟩ + (if s.has n then 1 else 0) = holders s + (if b then 1 else 0) :=
  countP_upd (List.nodup_finRange N) (List.mem_finRange n) s.has b

theorem holders_eq_zero {s : St N} (h : holders s = 0) (n : Fin N) : s.has n = false := by
  have := List.countP_eq_zero.1 h n (List.mem_finRange n)
  simpa using this

theorem holders_pos {s : St N} {n : Fin N} (h : s.has n = true) : 0 < holders s := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [holders_eq_zero h0 n] at h
  cases h

/-! ## One proof, against the contract -/

/-- The world: the ring's state and the network's. -/
abbrev World (N : Nat) := St N × Flight N

/-- The network, placed in the world. -/
abbrev net : Lens (World N) (Flight N) := Lens.snd (St N) (Flight N)

/-- The inductive invariant: there is exactly one token, held or in flight. -/
def Inv (w : World N) : Prop := holders w.1 + w.2.length = 1

/-- The specification the ring is proved against. -/
abbrev spec : OpSpec (Net N) (World N) Unit := OpSpec.at net contract

theorem inv_at_most_one {w : World N} (h : Inv w) : at_most_one w.1 := by
  unfold Inv at h; unfold at_most_one; omega

theorem init_inv (hN : 0 < N) (w : World N) :
    Prog.wlp spec (inWorld (Flight N) init) (fun _ => Inv) (fun _ _ => False) w := by
  simp only [init, Prog.lift, Prog.wlp]
  refine ⟨_, _, ?_, fun _ _ h => h, fun _ _ h => h⟩
  simp only [spec, OpSpec.at, contract, Lens.snd, Act.wlp_zoom, Act.wlp_set, Lens.fst, Inv,
    List.length_nil, Nat.add_zero]
  have h0 := holders_upd (N := N) ⟨fun _ => false⟩ ⟨0, hN⟩ true
  have hz : holders (N := N) ⟨fun _ => false⟩ = 0 := by simp [holders]
  have he : (⟨upd (fun _ => false) ⟨0, hN⟩ true⟩ : St N) = ⟨fun n => n.val == 0⟩ := by
    congr 1; funext m
    simp only [upd, Fin.ext_iff]
    by_cases hm : m.val = 0 <;> simp [hm]
  rw [he, hz] at h0
  simpa using h0

theorem pass_inv (n : Fin N) (w : World N) (hw : Inv w) :
    Prog.wlp spec (inWorld (Flight N) (pass n)) (fun _ => Inv) (fun _ _ => False) w := by
  obtain ⟨s, fl⟩ := w
  simp only [pass, Prog.lift, Prog.wlp, Act.wlp_zoom, Act.wlp_get, Act.wlp_assume, Lens.fst]
  intro hn
  have hpos := holders_pos hn
  have hfl : fl = [] := List.eq_nil_of_length_eq_zero (by unfold Inv at hw; simp at hw; omega)
  subst hfl
  refine ⟨_, _, ?_, fun _ _ h => h, fun _ _ h => h⟩
  simp only [spec, OpSpec.at, contract, Lens.snd]
  refine ⟨fun n' hadd => ?_, ?_⟩
  · simp only [Prog.lift, Prog.wlp, Act.wlp_zoom, Act.wlp_set, Inv]
    have hlen : n'.length = 1 := by
      rcases hadd with hp | ⟨hm, _⟩
      · simpa using hp.length_eq
      · cases hm
    have := holders_upd s n false
    simp only [hn, ↓reduceIte, Bool.false_eq_true] at this
    unfold Inv at hw
    simp at hw
    omega
  · simpa only [Prog.lift, Prog.wlp, Act.wlp_zoom, Act.wlp_pure] using hw

theorem deliver_inv (w : World N) (hw : Inv w) :
    Prog.wlp spec (inWorld (Flight N) deliver) (fun _ => Inv) (fun _ _ => False) w := by
  obtain ⟨s, fl⟩ := w
  simp only [deliver, Prog.lift, Prog.wlp]
  refine ⟨_, _, ?_, fun _ _ h => h, fun _ _ h => h⟩
  simp only [spec, OpSpec.at, contract, Lens.snd]
  rintro ⟨to, ⟨⟩⟩ fl' hp hperm
  simp only [Act.wlp_zoom, Act.wlp_modify, Lens.fst, Inv]
  unfold Inv at hw
  have hlen := (List.length_erase_of_mem hp).symm.trans hperm.length_eq.symm
  have hfl : 0 < fl.length := List.length_pos_of_mem hp
  have h0 : holders s = 0 := by simp at hw; omega
  have := holders_upd s to true
  simp only [holders_eq_zero h0 to, h0] at this
  simp at hw this
  omega

theorem next_inv (w : World N) (hw : Inv w) :
    Prog.wlp spec (inWorld (Flight N) next) (fun _ => Inv) (fun _ _ => False) w := by
  simp only [next, Prog.lift, Prog.wlp, Act.wlp_zoom, Act.wlp_pick, Dom.mem_list]
  rintro (_ | n) _
  · exact deliver_inv w hw
  · exact pass_inv n w hw

/-! ## The models -/

/-- A model of the figure: the ring with its network bound to `h`. `init` may start from any
world: `Net::new` and the assignment to `has` overwrite all of it. -/
def ring (h : Handler (Net N) (Flight N) Unit) : Spec (World N) Unit where
  init w := ∃ w₀, (handle (Handler.at net h) (inWorld (Flight N) init)).toTransition w₀ w
  actions := [handle (Handler.at net h) (inWorld (Flight N) next)]

/-- **Mutual exclusion, once, for every network that refines the contract**: in every
behaviour, exactly one token is held or in flight, no action fails, and at most one node holds
the token. -/
theorem mutex (hN : 0 < N) {h : Handler (Net N) (Flight N) Unit} (hr : Refines h contract)
    {b : TypedTLA.Behavior (World N)} (hb : (ring h).IsBehavior b) :
    TypedTLA.Satisfies b (.always (.state fun w => Inv w ∧ (ring h).ErrFree w)) ∧
      ∀ k, at_most_one (b k).1 := by
  have hr' := Handler.refines_at net hr
  have hinit : ∀ w, (ring h).init w → Inv w := by
    rintro w ⟨w₀, ht⟩
    exact Act.triple_preserves (P := fun _ => True)
      (fun w hw => soundness hr' _ _ _ w (init_inv hN w)) trivial ht
  have hstep : ∀ a, a ∈ (ring h).actions → Act.Triple Inv a (fun _ => Inv) (fun _ _ => False) := by
    intro a ha
    simp only [ring, List.mem_singleton] at ha
    subst ha
    exact fun w hw => soundness hr' _ _ _ w (next_inv w hw)
  exact ⟨Spec.inv_rule _ hinit hstep hb,
    fun k => inv_at_most_one (Spec.reachable_inv _ hinit hstep hb k)⟩

/-- With no nodes nobody holds the token, so the figure's invariant needs no `0 < N`. -/
theorem at_most_one_zero (s : St 0) : at_most_one s := by
  simp [at_most_one, holders]

/-- **Mutual exclusion for every `N`, for every refining network.** -/
theorem mutex_all {h : Handler (Net N) (Flight N) Unit} (hr : Refines h contract)
    {b : TypedTLA.Behavior (World N)} (hb : (ring h).IsBehavior b) : ∀ k, at_most_one (b k).1 := by
  cases N with
  | zero => exact fun k => at_most_one_zero _
  | succ n => exact (mutex (Nat.succ_pos n) hr hb).2

/-- `model bag`. -/
theorem bag_mutex {b : TypedTLA.Behavior (World N)} (hb : (ring bag).IsBehavior b) :
    ∀ k, at_most_one (b k).1 :=
  mutex_all bag_refines hb

/-- `model fifo`. -/
theorem fifo_mutex {b : TypedTLA.Behavior (World N)} (hb : (ring fifo).IsBehavior b) :
    ∀ k, at_most_one (b k).1 :=
  mutex_all fifo_refines hb

/-- `model lossy`. -/
theorem lossy_mutex {b : TypedTLA.Behavior (World N)} (hb : (ring lossy).IsBehavior b) :
    ∀ k, at_most_one (b k).1 :=
  mutex_all lossy_refines hb

/-! ## `bag` and `lossy` are sets

Their lists never hold a duplicate, so `List.erase` is the source's set difference on them. -/

theorem insert_nodup {α : Type} [DecidableEq α] (x : α) {n : List α} (hn : n.Nodup) :
    (n.insert x).Nodup := by
  by_cases hx : x ∈ n
  · rw [List.insert_of_mem hx]; exact hn
  · rw [List.insert_of_not_mem hx]; exact List.nodup_cons.2 ⟨hx, hn⟩

/-- Every operation of `bag` keeps its messages in flight free of duplicates. -/
theorem bag_nodup (β : Type) (c : Net N β) :
    Act.Triple List.Nodup (bag _ c) (fun _ => List.Nodup) (fun _ _ => False) := by
  intro n hn
  cases c with
  | new => simp [bag]
  | send to m =>
    simp only [bag, Act.wlp_bind, Act.wlp_modify, Act.wlp_pure]
    exact insert_nodup _ hn
  | recv =>
    simp only [bag, Act.wlp_bind, Act.wlp_get, Act.wlp_pick, Dom.mem_list, Act.wlp_set,
      Act.wlp_pure]
    exact fun p _ => hn.erase p

theorem lossy_nodup (β : Type) (c : Net N β) :
    Act.Triple List.Nodup (lossy _ c) (fun _ => List.Nodup) (fun _ _ => False) := by
  intro n hn
  cases c with
  | new => exact bag_nodup _ .new n hn
  | send to m =>
    simp only [lossy, Act.wlp_bind, Act.wlp_pick, Dom.mem_list]
    intro ok _
    cases ok
    · simpa only [Bool.false_eq_true, ↓reduceIte, Act.wlp_pure] using hn
    · exact bag_nodup _ (.send to m) n hn
  | recv => exact bag_nodup _ .recv n hn

/-- On such a list, `erase` is set difference (`self.flight - {p}`). -/
theorem erase_eq_diff {n : Flight N} (hn : n.Nodup) (p : Fin N × Msg) :
    n.erase p = n.filter (· != p) :=
  hn.erase_eq_filter p

/-! ## Not vacuous: the models run, and a network outside the contract breaks the ring

Each behaviour below is a path from an initial state, checked step by step by evaluation, then
stuttering on its last state. -/

/-- The evaluator lists a good outcome ending in `t`. (A `Bool` test, not membership: the
derived `DecidableEq (Out ..)` gets stuck in the kernel on states that are equal but not
definitionally so, such as two `has` functions.) -/
def endsIn {σ ε : Type} [DecidableEq σ] (t : σ) : Option (Out σ ε Unit) → Bool
  | some (.ok () s') => decide (s' = t)
  | _ => false

/-- A step of an action, read off the evaluator. -/
theorem step_of_eval {σ ε : Type} [DecidableEq σ] {x : Act σ ε Unit} {s t : σ} (n : Nat)
    (h : (Act.eval n x s).any (endsIn t) = true) : x.toTransition s t := by
  obtain ⟨o, ho, hb⟩ := List.any_eq_true.1 h
  match o, ho, hb with
  | some (.ok () s'), ho, hb =>
    obtain rfl : s' = t := of_decide_eq_true hb
    exact ⟨(), Act.eval_sound ho⟩

instance (s : St N) : Decidable (at_most_one s) := inferInstanceAs (Decidable (holders s ≤ 1))

/-- A state of the three-node ring: the holders, and the messages in flight. -/
def st (hs : List Nat) (fl : List (Nat × Msg)) : World 3 :=
  (⟨fun i => hs.contains i.val⟩, fl.map fun (d, m) => (Fin.ofNat 3 d, m))

/-- Each consecutive pair of the list is a step of the model's `next`. -/
def pathOk (h : Handler (Net 3) (Flight 3) Unit) : List (World 3) → Bool
  | a :: b :: rest =>
      (Act.eval 0 (handle (Handler.at net h) (inWorld (Flight 3) next)) a).any (endsIn b) &&
        pathOk h (b :: rest)
  | _ => true

theorem pathOk_next {h : Handler (Net 3) (Flight 3) Unit} (d : World 3) :
    ∀ {l : List (World 3)}, pathOk h l = true → ∀ i, i + 1 < l.length →
      (ring h).next (l.getD i d) (l.getD (i + 1) d)
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | a :: b :: rest, hp, i, hi => by
    simp only [pathOk, Bool.and_eq_true] at hp
    match i with
    | 0 => exact ⟨_, List.mem_singleton_self _, step_of_eval 0 hp.1⟩
    | i + 1 =>
      have := pathOk_next d hp.2 i (by simp at hi ⊢; omega)
      simpa using this

theorem getD_append_last {α : Type} (p : List α) (d : α) {i : Nat} (hi : p.length ≤ i) :
    (p ++ [d]).getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]
  cases h : i - p.length <;> simp

/-- A path `p ++ [d]` from an initial state, then `d` forever, is a behaviour of the model. -/
theorem path_behavior {h : Handler (Net 3) (Flight 3) Unit} (p : List (World 3)) (d : World 3)
    (hinit : (ring h).init ((p ++ [d]).getD 0 d)) (hp : pathOk h (p ++ [d]) = true) :
    (ring h).IsBehavior fun k => (p ++ [d]).getD k d := by
  refine ⟨hinit, fun i => ?_⟩
  by_cases hi : i + 1 < (p ++ [d]).length
  · exact .inl (pathOk_next d hp i hi)
  · simp only [List.length_append, List.length_singleton] at hi
    exact .inr (by
      show (p ++ [d]).getD (i + 1) d = (p ++ [d]).getD i d
      rw [getD_append_last p d (by omega), getD_append_last p d (by omega)])

theorem ring_init (h : Handler (Net 3) (Flight 3) Unit)
    (he : (Act.eval 0 (handle (Handler.at net h) (inWorld (Flight 3) init)) (st [] [])).any
      (endsIn (st [0] [])) = true) :
    (ring h).init (st [0] []) :=
  ⟨_, step_of_eval 0 he⟩

/-- One lap of the token round the ring, back to node 0. -/
def lap : List (World 3) :=
  [st [0] [], st [] [(1, .token)], st [1] [], st [] [(2, .token)], st [2] [],
   st [] [(0, .token)]]

/-- **`model bag` runs**: a behaviour in which the token goes once round the ring. -/
theorem bag_lap : (ring bag).IsBehavior fun k => (lap ++ [st [0] []]).getD k (st [0] []) :=
  path_behavior _ _ (ring_init bag (by decide +kernel)) (by decide +kernel)

/-- **`model fifo` runs** the same lap. -/
theorem fifo_lap : (ring fifo).IsBehavior fun k => (lap ++ [st [0] []]).getD k (st [0] []) :=
  path_behavior _ _ (ring_init fifo (by decide +kernel)) (by decide +kernel)

/-- **`model lossy` runs**: node 0's first send is lost and it keeps the token, then the lap. -/
theorem lossy_lap :
    (ring lossy).IsBehavior fun k => (st [0] [] :: lap ++ [st [0] []]).getD k (st [0] []) :=
  path_behavior (st [0] [] :: lap) _ (ring_init lossy (by decide +kernel)) (by decide +kernel)

/-- Under `lossy` a send may be lost: node 0 keeps the token and nothing is in flight. (`bag`
has no such step.) -/
theorem lossy_loses : (ring lossy).next (st [0] []) (st [0] []) :=
  pathOk_next (l := [st [0] [], st [0] []]) (st [0] []) (by decide +kernel) 0 (by decide)

/-- A network that delivers every send twice: a send does not satisfy `Adds`. -/
def dup : Handler (Net 3) (Flight 3) Unit
  | _, .new => Act.set []
  | _, .send to m =>
      Act.bind (Act.modify fun n => n ++ [(to, m), (to, m)]) fun _ => Act.pure .delivered
  | _, .recv => bag _ .recv

/-- Node 0 passes (two copies in flight), node 1 receives one, node 1 passes, node 2 receives,
node 1 receives the stale copy. -/
def dupPath : List (World 3) :=
  [st [0] [], st [] [(1, .token), (1, .token)], st [1] [(1, .token)],
   st [] [(1, .token), (2, .token), (2, .token)], st [2] [(1, .token), (2, .token)]]

/-- **Outside the contract, mutual exclusion fails**: a behaviour of the ring over `dup` in
which nodes 1 and 2 both hold the token. -/
theorem dup_breaks_mutex : ∃ b, (ring dup).IsBehavior b ∧ ¬ at_most_one (b 5).1 :=
  ⟨_, path_behavior dupPath (st [1, 2] [(2, .token)]) (ring_init dup (by decide +kernel))
    (by decide +kernel), by decide +kernel⟩

/-- So `dup` does not refine the contract: its `send` clause cannot be dropped. -/
theorem dup_not_refines : ¬ Refines dup (contract (N := 3)) := fun hr =>
  let ⟨_, hb, hk⟩ := dup_breaks_mutex
  hk (mutex_all hr hb 5)

end Composed.Examples.TokenRing
