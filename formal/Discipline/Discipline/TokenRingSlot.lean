import Discipline.TokenRing
import Discipline.Driver

/-!
# The token ring under a driver with its own state

`Discipline.TokenRing` runs the ring's actions under `orGiveUp hd`: the model's own handler on
the model's own handle. Here the driver is `slot`, a one-slot network that shares nothing with
the model's handler: its state is `Option Nat` (the slot is empty, or holds the token on its
way to a node), and it answers from a table of six rows (`slotTable`): a `send` of the token to
node `j` into the empty slot, and a `recv` from the slot that holds the token for `j`. Every
other operation is a harness failure.

* `slot_hsim`: the driver simulates the model's `Bag` handler through `t = encS s`
  (`hsim_table`; the kernel checks the six rows against the evaluator, `slot_rows`).
* `pass_discipline_slot`, `deliver_discipline_slot`: `accepted_discipline` with this driver, at
  every state the model reaches (and every node): from every prefix the run goes on to an end,
  and a good end replays its log under `slot` and is a successor of the IR action whose carrier
  is the encoding of the slot.
* `pass_good_slot`, `deliver_good_slot`: every successor of the IR action there is the end of a
  good run under `slot`, with a log that is not empty (`slot_checks`: the kernel lists the runs
  with `Composed.Source.runs`). `slot_pass_good_run` is the run of `pass(s₀, 0)` to `s₁`.

* `init_discipline_slot`, `slot_init_good_run`: the same for `State::init`
  (`accepted_discipline_init`), from the empty slot.

So the statement is not only about `orGiveUp hd`. What it is still not about: a driver whose
state space is not finite, or one that answers operations the ring does not perform; a table
driver answers its rows only.
-/

namespace Discipline.TokenRingBag

open SpockIR Discipline Composed
open Composed.Source (SEval SPrefix SVia)

/-- The message. -/
def token : Val := .ctor 0 0 []

/-- The model's handle for a slot: the `Bag` with nothing in flight, or with the token for
node `j`. -/
def encS : Option Nat → Val
  | none => .struct 2 [.set []]
  | some j => .struct 2 [.set [.tuple [.int (Int.ofNat j), token]]]

theorem encS_inj {a b : Option Nat} (h : encS a = encS b) : a = b := by
  cases a <;> cases b <;> simp [encS] at h ⊢
  exact Int.ofNat_inj.1 h

/-- The driver's table: for each node `j`, a send of the token to `j` into the empty slot
(answered `Delivered`), and a receive from the slot that holds the token for `j` (answered
`(j, Token)`). -/
def slotTable : List (Row (Option Nat)) :=
  (List.range 3).flatMap fun j =>
    [{ name := ("Net", "send"), args := [.int (Int.ofNat j), token], pre := none,
       res := .ctor 1 0 [], post := some j },
     { name := ("Net", "recv"), args := [], pre := some j,
       res := .tuple [.int (Int.ofNat j), token], post := none }]

/-- The one-slot network. -/
def slot : Handler OpE (Option Nat) Err := tableH slotTable

/-- Each row is a good run of the model's handler action, by the evaluator. -/
theorem slot_rows : slotTable.all (rowOkB L c fuel encS) = true := by decide +kernel

/-- **The one-slot network simulates the model's handler.** -/
theorem slot_hsim : Prog.HSim (fun s t => t = encS s) slot (hd (L.den c fuel)) :=
  hsim_table slot_rows

/-- The slot a model handle encodes, if any. -/
def slotOf (t : Val) : Option (Option Nat) :=
  [none, some 0, some 1, some 2].find? fun x => valEq (encS x) t

theorem slotOf_sound {t : Val} {x : Option Nat} (h : slotOf t = some x) : t = encS x :=
  (valEq_sound (List.find?_some (p := fun x => valEq (encS x) t) h)).symm

/-- At every state within `K` steps: the carrier encodes a slot, and from that slot every
successor of `pass` at every node and of `deliver` is the end of a listed run under `slot`. -/
theorem slot_checks : ((upTo c fuel K).all fun s =>
    match (carrierL L.cf s).bind slotOf with
    | some x =>
      ((List.range 3).all fun i => goodB slot encS L c fuel T pass s (argsAt i) x) &&
        goodB slot encS L c fuel Td deliver s [] x
    | none => false) = true := by
  decide +kernel

/-- **The checks hold at every state the model reaches.** -/
theorem slot_at {s : Val} (hr : Reachable s) : ∃ x, carrierL L.cf s = some (encS x) ∧
    (∀ i, i < 3 → goodB slot encS L c fuel T pass s (argsAt i) x = true) ∧
    goodB slot encS L c fuel Td deliver s [] x = true := by
  obtain ⟨k, hr⟩ := hr
  have h := List.all_eq_true.1 slot_checks s (reach_upTo layers_ok layers_closed hr)
  cases hc : carrierL L.cf s with
  | none => rw [hc] at h; cases h
  | some t =>
    rw [hc] at h
    simp only [Option.bind_some] at h
    cases hx : slotOf t with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
      exact ⟨x, by rw [slotOf_sound hx], h.1, h.2⟩

/-- A state the model reaches carries the encoding of a slot: the hypothesis `ht` below is
met. -/
theorem carrier_slot {s : Val} (hr : Reachable s) : ∃ x, carrierL L.cf s = some (encS x) :=
  let ⟨x, h, _⟩ := slot_at hr
  ⟨x, h⟩

/-- **The discipline on `pass(s, i)` under the one-slot network**, at every state `s` the model
reaches and every node `i`. -/
theorem pass_discipline_slot {s : Val} (hr : Reachable s) {i : Nat} (hi : i < 3) {x : Option Nat}
    (ht : carrierL L.cf s = some (encS x)) {log : List (Event OpE)} {w : Unit × Option Nat}
    (hpre : SPrefix slot encS (T.term.toTm (L.den c fuel))
      (env0 T (frame0 L pass s (argsAt i)) x) () log w) :
    ∃ log' o, SVia slot encS (T.term.toTm (L.den c fuel))
        (env0 T (frame0 L pass s (argsAt i)) x) () log w log' o ∧
      ∀ d x', o = .ok (d, x') () → Prog.Replay slot (log ++ log') x x' ∧
        (actionProg c fuel pass (s :: argsAt i)).Run default (.ok () (plugL L.cf d (encS x'))) := by
  obtain ⟨log', o, hv, hgood⟩ := accepted_discipline_driver (args := argsAt i) rfl translate_ok
    T_init T_accepted ops_pair ht pass_called ((checks_at hr).2.1 i hi) slot_hsim
    (total_table _) (noLoop_table _) encS rfl hpre
  refine ⟨log', o, hv, fun d x' ho => ?_⟩
  obtain ⟨hrep, _, hrun, rfl⟩ := hgood d x' ho
  exact ⟨hrep, hrun⟩

/-- **Each successor of `pass(s, i)` there is the end of a good run under the one-slot
network**, with a log that is not empty. -/
theorem pass_good_slot {s : Val} (hr : Reachable s) {i : Nat} (hi : i < 3) {x : Option Nat}
    (ht : carrierL L.cf s = some (encS x)) {s' : Val}
    (hs' : (actionProg c fuel pass (s :: argsAt i)).Run default (.ok () s')) :
    ∃ log d x', SEval slot encS (T.term.toTm (L.den c fuel))
        (env0 T (frame0 L pass s (argsAt i)) x) () log (.ok (d, x') ()) ∧
      s' = plugL L.cf d (encS x') ∧ log ≠ [] ∧ Prog.Replay slot log x x' := by
  obtain ⟨y, hy, hg, _⟩ := slot_at hr
  cases encS_inj (Option.some.inj (ht.symm.trans hy))
  exact driver_good_run translate_ok T_init T_accepted (hg i hi)
    (mem_succs ((checks_at hr).2.1 i hi) hs')

/-- **The discipline on `deliver(s)` under the one-slot network**, at every state `s` the model
reaches. -/
theorem deliver_discipline_slot {s : Val} (hr : Reachable s) {x : Option Nat}
    (ht : carrierL L.cf s = some (encS x)) {log : List (Event OpE)} {w : Unit × Option Nat}
    (hpre : SPrefix slot encS (Td.term.toTm (L.den c fuel))
      (env0 Td (frame0 L deliver s []) x) () log w) :
    ∃ log' o, SVia slot encS (Td.term.toTm (L.den c fuel))
        (env0 Td (frame0 L deliver s []) x) () log w log' o ∧
      ∀ d x', o = .ok (d, x') () → Prog.Replay slot (log ++ log') x x' ∧
        (actionProg c fuel deliver [s]).Run default (.ok () (plugL L.cf d (encS x'))) := by
  obtain ⟨log', o, hv, hgood⟩ := accepted_discipline_driver (args := []) rfl translateD_ok
    Td_init Td_accepted ops_pair ht deliver_called (checks_at hr).2.2 slot_hsim
    (total_table _) (noLoop_table _) encS rfl hpre
  refine ⟨log', o, hv, fun d x' ho => ?_⟩
  obtain ⟨hrep, _, hrun, rfl⟩ := hgood d x' ho
  exact ⟨hrep, hrun⟩

/-- **Each successor of `deliver(s)` there is the end of a good run under the one-slot
network**, with a log that is not empty. -/
theorem deliver_good_slot {s : Val} (hr : Reachable s) {x : Option Nat}
    (ht : carrierL L.cf s = some (encS x)) {s' : Val}
    (hs' : (actionProg c fuel deliver [s]).Run default (.ok () s')) :
    ∃ log d x', SEval slot encS (Td.term.toTm (L.den c fuel))
        (env0 Td (frame0 L deliver s []) x) () log (.ok (d, x') ()) ∧
      s' = plugL L.cf d (encS x') ∧ log ≠ [] ∧ Prog.Replay slot log x x' := by
  obtain ⟨y, hy, _, hg⟩ := slot_at hr
  cases encS_inj (Option.some.inj (ht.symm.trans hy))
  exact driver_good_run translateD_ok Td_init Td_accepted hg (mem_succs (checks_at hr).2.2 hs')

/-- The initial state carries the empty slot. -/
theorem t₀_slot : t₀ = encS none :=
  valEq_sound (by decide +kernel : valEq t₀ (encS none) = true)

theorem slot_pass_s₀ : goodB slot encS L c fuel T pass s₀ args none = true := by decide +kernel

/-- **The one-slot network has a good run of `pass(s₀, 0)`** that ends in the successor `s₁`:
it performs an operation, and the slot it ends with encodes `s₁`'s carrier. -/
theorem slot_pass_good_run : ∃ log d x',
    SEval slot encS (T.term.toTm (L.den c fuel)) (env0 T (frame0 L pass s₀ args) none) () log
      (.ok (d, x') ()) ∧
    s₁ = plugL L.cf d (encS x') ∧ log ≠ [] ∧ Prog.Replay slot log none x' :=
  driver_good_run translate_ok T_init T_accepted slot_pass_s₀ s₁_mem

/-- The driver is not the model's handler in disguise: a second send into a full slot is a
harness failure, where the model's `Bag` accepts it. -/
theorem slot_refuses : ∃ e, (slot Val (.call ("Net", "send") [] [.int 1, token])).Run (some 1)
    (.err e (some 1)) :=
  ⟨_, Act.run_det.2 rfl⟩

theorem bag_accepts : (succs c fuel 1 [encS (some 1), .int 1, token]).isEmpty = false := by
  decide +kernel

/-! ## `init` -/

/-- `State::init`, translated. -/
def Ti : Translated := match translate L init with
  | .ok t => t
  | .error _ => T

theorem init_is : L.prog.model.init = init := by decide +kernel

theorem translateI_ok : translate L L.prog.model.init = .ok Ti := by
  rw [init_is]
  have h : (translate L init).isOk = true := by decide +kernel
  unfold Ti
  revert h
  cases translate L init <;> simp [Except.isOk, Except.toBool]

theorem Ti_accepted : disciplineB [Ti.fr] Ti.ℓ Ti.term = true := by decide +kernel
theorem init_runs : (runAction c fuel init []).isOk = true := by decide +kernel

theorem ctor_makes : encS none ∈ succs c fuel L.ctor0 [] := by
  have h : ((succs c fuel L.ctor0 []).any fun y => valEq y (encS none)) = true := by decide +kernel
  obtain ⟨y, hy, he⟩ := List.any_eq_true.1 h
  exact valEq_sound he ▸ hy

/-- **The discipline on `init` under the one-slot network** (`accepted_discipline_init`): from
the empty slot, which encodes the handle the model's constructor makes, every prefix of a
driver run of `init` goes on to an end, and a good end replays its log and is an initial state
of the model whose carrier is the encoding of the slot. -/
theorem init_discipline_slot {log : List (Event OpE)} {w : Unit × Option Nat}
    (hpre : SPrefix slot encS (Ti.term.toTm (L.den c fuel)) (env0 Ti (frameInit L) none) () log w) :
    ∃ log' o, SVia slot encS (Ti.term.toTm (L.den c fuel)) (env0 Ti (frameInit L) none) ()
        log w log' o ∧
      ∀ d x', o = .ok (d, x') () → Prog.Replay slot (log ++ log') none x' ∧
        (actionProg c fuel init []).Run default (.ok () (plugL L.cf d (encS x'))) := by
  obtain ⟨_, _, _, hfr, hl, _, _⟩ := translate_spec_init translateI_ok
  have hnot : Ti.ℓ ∉ [Ti.fr] := by rw [hfr, hl]; decide
  have hwt := disciplineB_sound (L.den c fuel) Ti_accepted
  obtain ⟨log', o, hv, hgood⟩ := accepted_discipline_init (c := c) (fuel := fuel) rfl
    translateI_ok Ti_accepted (opsPair_of_check rfl ops_pair)
    (init_is ▸ hIR_of_runAction init_runs)
    (CtorRun.one (by decide +kernel) (run_of_mem_succs ctor_makes)) slot_hsim
    (total_table _) encS rfl
    (Source.shalts_of_noLoop encS (noLoop_table _) hwt.1 (sNoLoop_toTm _ _) ()
      (Source.rel_initEnv (fun _ => frameInit L) none hnot)) hpre
  refine ⟨log', o, hv, fun d x' ho => ?_⟩
  obtain ⟨hrep, _, hrun, rfl⟩ := hgood d x' ho
  exact ⟨hrep, init_is ▸ hrun⟩

/-- **The one-slot network has a good run of `init`** that ends in the model's initial state
`s₀`. `init` performs no operation, so the log may be empty here. -/
theorem slot_init_good_run : ∃ log d x',
    SEval slot encS (Ti.term.toTm (L.den c fuel)) (env0 Ti (frameInit L) none) () log
      (.ok (d, x') ()) ∧ s₀ = plugL L.cf d (encS x') := by
  have h : ((Source.runs slot encS (Ti.term.toTm (L.den c fuel)) (env0 Ti (frameInit L) none)
      ()).any fun r => valEq s₀ (plugL L.cf r.2.1 (encS r.2.2.1))) = true := by decide +kernel
  obtain ⟨r, hr, hv⟩ := List.any_eq_true.1 h
  exact ⟨r.1, r.2.1, r.2.2.1, Source.seval_of_runs hr, valEq_sound hv⟩

end Discipline.TokenRingBag
