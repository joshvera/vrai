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
  invariant, `holders ≤ 1`) follows. `bag_mutex`, `fifo_mutex` and `lossy_mutex` are the three
  models of the figure, for every `N > 0`.
* The theorem is not vacuous, and the contract is what it needs: for `N = 3`, each model takes
  the figure's steps (`bag_passes`, `lossy_keeps`, `fifo_delivers`, decided by evaluation), and
  a network that delivers a send twice (`dup`, which refines no part of the contract's `send`)
  reaches two holders in five steps (`dup_breaks_mutex`).
* The source's sets are lists here. `bag` and `lossy` insert with `List.insert`, so their lists
  have no duplicates and `List.erase` is set difference on them; `fifo` appends.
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
lost and changes nothing; `recv` returns any message in flight and removes it. -/
def contract : OpSpec (Net N) (Flight N) Unit
  | _, .new, Q, _, _ => Q () []
  | _, .send to m, Q, _, n => (∀ n', Adds (to, m) n n' → Q .delivered n') ∧ Q .lost n
  | _, .recv, Q, _, n => ∀ p, p ∈ n → Q p (n.erase p)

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
    exact h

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
      simpa using h p (List.mem_cons_self ..)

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
  rintro ⟨to, ⟨⟩⟩ hp
  simp only [Act.wlp_zoom, Act.wlp_modify, Lens.fst, Inv]
  unfold Inv at hw
  have hlen := List.length_erase_of_mem hp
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

/-- A model of the figure: the ring with its network bound to `h`. -/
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

/-- `model bag`. -/
theorem bag_mutex (hN : 0 < N) {b : TypedTLA.Behavior (World N)} (hb : (ring bag).IsBehavior b) :
    ∀ k, at_most_one (b k).1 :=
  (mutex hN bag_refines hb).2

/-- `model fifo`. -/
theorem fifo_mutex (hN : 0 < N) {b : TypedTLA.Behavior (World N)}
    (hb : (ring fifo).IsBehavior b) : ∀ k, at_most_one (b k).1 :=
  (mutex hN fifo_refines hb).2

/-- `model lossy`. -/
theorem lossy_mutex (hN : 0 < N) {b : TypedTLA.Behavior (World N)}
    (hb : (ring lossy).IsBehavior b) : ∀ k, at_most_one (b k).1 :=
  (mutex hN lossy_refines hb).2

/-! ## Not vacuous: the models move, and a network outside the contract breaks the ring -/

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

/-- The next-state action of a model, as an action of the step layer. -/
abbrev nextA (h : Handler (Net 3) (Flight 3) Unit) : Act (World 3) Unit Unit :=
  handle (Handler.at net h) (inWorld (Flight 3) next)

theorem ring_init (h : Handler (Net 3) (Flight 3) Unit)
    (he : (Act.eval 0 (handle (Handler.at net h) (inWorld (Flight 3) init)) (st [] [])).any
      (endsIn (st [0] [])) = true) :
    (ring h).init (st [0] []) :=
  ⟨_, step_of_eval 0 he⟩

/-- Under `bag`, node 0 passes the token to node 1. -/
theorem bag_passes : (ring bag).next (st [0] []) (st [] [(1, .token)]) :=
  ⟨_, List.mem_singleton_self _, step_of_eval 0 (by decide +kernel)⟩

/-- Under `lossy`, node 0's send may be lost, and node 0 keeps the token. -/
theorem lossy_keeps : (ring lossy).next (st [0] []) (st [0] []) :=
  ⟨_, List.mem_singleton_self _, step_of_eval 0 (by decide +kernel)⟩

/-- Under `fifo`, the token in flight is delivered to node 1. -/
theorem fifo_delivers : (ring fifo).next (st [] [(1, .token)]) (st [1] []) :=
  ⟨_, List.mem_singleton_self _, step_of_eval 0 (by decide +kernel)⟩

/-- A network that delivers every send twice. It does not refine `contract`: the result of a
send is not `Adds`. -/
def dup : Handler (Net 3) (Flight 3) Unit
  | _, .new => Act.set []
  | _, .send to m =>
      Act.bind (Act.modify fun n => n ++ [(to, m), (to, m)]) fun _ => Act.pure .delivered
  | _, .recv => bag _ .recv

/-- The five steps: node 0 passes (two copies in flight), node 1 receives one, node 1 passes,
node 2 receives, node 1 receives the stale copy. -/
def dupPath : List (World 3) :=
  [st [0] [], st [] [(1, .token), (1, .token)], st [1] [(1, .token)],
   st [] [(1, .token), (2, .token), (2, .token)], st [2] [(1, .token), (2, .token)],
   st [1, 2] [(2, .token)]]

/-- The path, then stuttering. -/
def dupB : TypedTLA.Behavior (World 3) := fun k => dupPath.getD k (st [1, 2] [(2, .token)])

/-- **Outside the contract, mutual exclusion fails**: a behaviour of the ring over `dup` in
which nodes 1 and 2 both hold the token. -/
theorem dup_breaks_mutex : ∃ b, (ring dup).IsBehavior b ∧ ¬ at_most_one (b 5).1 := by
  refine ⟨dupB, ⟨ring_init dup (by decide +kernel), fun i => ?_⟩, by decide +kernel⟩
  match i with
  | 0 => exact .inl ⟨_, List.mem_singleton_self _, step_of_eval 0 (by decide +kernel)⟩
  | 1 => exact .inl ⟨_, List.mem_singleton_self _, step_of_eval 0 (by decide +kernel)⟩
  | 2 => exact .inl ⟨_, List.mem_singleton_self _, step_of_eval 0 (by decide +kernel)⟩
  | 3 => exact .inl ⟨_, List.mem_singleton_self _, step_of_eval 0 (by decide +kernel)⟩
  | 4 => exact .inl ⟨_, List.mem_singleton_self _, step_of_eval 0 (by decide +kernel)⟩
  | k + 5 => exact .inr (by cases k <;> simp [dupB, dupPath])

end Composed.Examples.TokenRing
