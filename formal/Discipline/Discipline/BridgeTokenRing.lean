import Discipline.BridgeConservative
import Discipline.BridgeCheck
import Discipline.BridgeDriver
import Discipline.BridgeSubst
import Discipline.TokenRingSlot

/-!
# The bridge, on the token ring

The hypotheses of `Discipline.BridgeStep`, `BridgeDriver` and `BridgeSubst`, decided on the IR
the emitter prints for the token ring (`Discipline.TokenRing`, the snapshot of
`examples/token-ring-bag`), and the corollaries at that instance. Every check is by kernel
evaluation of the Boolean checkers of `Discipline.BridgeCheck`.

The model is the IR's, with the labels `pass(0)`, `pass(1)`, `pass(2)` and `deliver`
(`ringLabels`). The driver is the one-slot network of `Discipline.TokenRingSlot`, which is not
the model's handler: it refuses a second send, where the model's `Bag` accepts it
(`slot_refuses`).

* `ring_emitted`, `ring_safe`: the two hypotheses on the IR model.
* `ring_behaviours`: the behaviours of the model with effects are the IR's.
* `ring_behaviour`: there is one, and it takes two steps that change the state.
* `next_behaviours`: the same for the single action `next`.
* `slot_behaviour_subst`, `slot_step`: each behaviour of the workload over the one-slot network
  is a behaviour of the IR model; the network has a step.
* `slot_attempts_path`, `slot_attempts_answered`, `slot_commit`: the driver theorems.
* `handle2_refuted`: the mutant binding `handle2` is not conservative on `deliver`.
-/

namespace Discipline.TokenRingBag

open SpockIR Discipline Composed
open Composed.Prog (inWorld handle Steps AttStep Recover Attempt linesOf logOf acheck Closer
  aGap World PrefixL RunL Matcher FSim fsim_atomic)
open Composed.Source (trans worldH SEval)
open Composed.Examples.ConservativeMutants (handle2)
open TypedTLA (Behavior)

/-! ## The hypotheses on the IR model -/

/-- The labels of the ring: `pass` at each node, and `deliver`. -/
def ringLabels : List Label := [(pass, [.int 0]), (pass, [.int 1]), (pass, [.int 2]), (deliver, [])]

set_option maxRecDepth 100000 in
theorem ring_emitted_check : emittedB L c fuel ringLabels t₀ = true := by decide +kernel

theorem ring_invariant_check : invariantB c fuel ringLabels (upTo c fuel K) = true := by
  decide +kernel

/-- The token ring is a model the bridge covers: every label passes the discipline checker,
and every initial state carries the handle `t₀`. -/
theorem ring_emitted : Emitted L c fuel ringLabels t₀ := emitted_of_check rfl ring_emitted_check

/-- No action of the ring fails from a state it reaches. -/
theorem ring_safe : Safe c fuel ringLabels := safe_of_check ring_invariant_check

/-! ## The behaviours -/

/-- **The behaviours of the token ring's model with effects, bound to the IR's handler, are
the behaviours of the IR.** -/
theorem ring_behaviours (b : Behavior (Val × Val)) :
    (irSpec L c fuel ringLabels t₀).IsBehavior b ↔
      ∃ e, IRBehavior c fuel ringLabels e ∧ b = fun k => split L.cf (e k) :=
  ofIR_behaviour_iff ring_emitted ring_safe b

theorem ring_init : IRInit c fuel s₀ := by
  have h : ((succs c fuel init []).any fun y => valEq y s₀) = true := by decide +kernel
  obtain ⟨y, hy, he⟩ := List.any_eq_true.1 h
  have hy' : s₀ ∈ succs c fuel init [] := valEq_sound he ▸ hy
  have h := run_of_mem_succs hy'
  rw [← init_is] at h
  exact h

theorem ring_pass : IRStep c fuel (pass, [.int 0]) s₀ s₁ := run_of_mem_succs s₁_mem

theorem ring_deliver : IRStep c fuel (deliver, []) s₁ s₂ := run_of_mem_succs s₂_mem

theorem ring_moves : (valEq s₀ s₁ || valEq s₁ s₂) = false := by decide +kernel

/-- **The equation is not between empty sets**: the IR has a behaviour that passes the token
and delivers it, and its world is a behaviour of the model with effects. -/
theorem ring_behaviour : ∃ e, IRBehavior c fuel ringLabels e ∧ e 0 = s₀ ∧ e 1 = s₁ ∧ e 2 = s₂ ∧
    (irSpec L c fuel ringLabels t₀).IsBehavior fun k => split L.cf (e k) := by
  let e : Nat → Val := fun k => match k with
    | 0 => s₀
    | 1 => s₁
    | _ => s₂
  have he : IRBehavior c fuel ringLabels e := by
    refine ⟨ring_init, fun k => ?_⟩
    match k with
    | 0 => exact Or.inl ⟨_, List.mem_cons_self, ring_pass⟩
    | 1 => exact Or.inl ⟨_, by simp [ringLabels], ring_deliver⟩
    | _ + 2 => exact Or.inr rfl
  exact ⟨e, he, rfl, rfl, rfl, (ring_behaviours _).2 ⟨e, he, rfl⟩⟩

/-! ## `next` -/

/-- The single label `next`: the model as the engine and the certificates read it, one action
that binds every node. -/
def nextLabels : List Label := [(L.prog.model.next, [])]

theorem next_emitted_check : emittedB L c fuel nextLabels t₀ = true := by decide +kernel

theorem next_invariant_check : invariantB c fuel nextLabels (upTo c fuel K) = true := by
  decide +kernel

/-- **The same equation for `next`**: the translator accepts the whole `next` action, and the
behaviours of its model with effects are the IR's `Init ∧ □[Next]`. -/
theorem next_behaviours (b : Behavior (Val × Val)) :
    (irSpec L c fuel nextLabels t₀).IsBehavior b ↔
      ∃ e, IRBehavior c fuel nextLabels e ∧ b = fun k => split L.cf (e k) :=
  ofIR_behaviour_checked rfl next_emitted_check next_invariant_check b

/-! ## The one-slot network -/

/-- **Substitution**: every behaviour of the ring's workload over the one-slot network, from
the empty slot, is index by index a behaviour of the IR model, with the same data state and a
carrier that encodes the slot. -/
theorem slot_behaviour_subst {b₁ : Behavior (Val × Option Nat)}
    (hb : ((EModel.ofIR L c fuel ringLabels).toSpec slot (· = none)).IsBehavior b₁) :
    ∃ e, IRBehavior c fuel ringLabels e ∧
      ∀ k, (b₁ k).1 = plug L.cf (e k) P ∧ carrier L.cf (e k) = some (encS (b₁ k).2) := by
  obtain ⟨e, he, hk⟩ := ir_behaviour_subst ring_emitted ring_safe slot_hsim
    (I₁ := (· = none)) (fun _ h => h ▸ t₀_slot) hb
  exact ⟨e, he, fun k => let ⟨h₁, t, ht, hR⟩ := hk k; ⟨h₁, hR ▸ ht⟩⟩

theorem pass_label : labelB L (pass, [.int 0]) = true := by decide +kernel

/-- **The network takes a step**: `pass(0)` over the one-slot network, from the initial data
state and the empty slot, has a step to the data state of `s₁`. The substitution is not about
a model that cannot move. -/
theorem slot_step : ∃ x', (EModel.ofIR L c fuel ringLabels).step slot (pass, [.int 0])
    (plug L.cf s₀ P, none) (plug L.cf s₁ P, x') := by
  obtain ⟨log, d, x', hrun, hs₁, -, -⟩ := slot_pass_good_run
  refine ⟨x', (step_seval slot encS _ _ _ _).2 ⟨T, translate_ok, pass_label, log, d, x', ?_, ?_⟩⟩
  · rw [frame0_plug]
    exact hrun
  · rw [hs₁, plug_plug]

/-- A failed operation of the one-slot network leaves the slot as it was. -/
theorem slot_fsim (keep : Err → Bool) : FSim keep (fun s t => t = encS s) Eq slot :=
  fsim_atomic (fun β cmd s₁ s₂ e s₁' hR hr => by
    have ho := Act.run_det.1 hr
    cases cmd with
    | call n k args =>
      cases k with
      | none =>
        simp only [tableOut] at ho
        split at ho <;> cases ho
        exact hR
      | some _ => cases ho; exact hR
    | fill _ => cases ho; exact hR) keep

section Attempts

variable {W : Type} [DecidableEq W] {Ob : Type} [DecidableEq Ob] {A : Type} [DecidableEq A]
  (keep : Err → Bool) (M : Matcher OpE W) (N : Prog.OpName OpE A) (view : Val → Ob)
  {atts : List (Attempt Label W Ob A)}

/-- **The driver theorem on the ring.** A harness that runs the ring's actions over the
one-slot network, goes on after failed attempts and puts the workload's state back: the lines
of every execution from the initial state that ends in a state are a path of the IR model
from `s₀`, and the network's slot encodes the carrier of the path's end. -/
theorem slot_attempts_path {w' : Val × Option Nat}
    (hs : Steps (AttStep (Recover.world keep) (worldH Val slot) M N (irActs L c fuel (Option Nat))
      (fun w => view w.1)) (.live (plug L.cf s₀ P, none)) atts (.live w'))
    (hlab : ∀ ln ∈ linesOf atts, ln.lab ∈ ringLabels) :
    ∃ s', Steps (IRLine L c fuel view) s₀ (linesOf atts) s' ∧
      carrier L.cf s' = some (encS w'.2) ∧ w'.1 = plug L.cf s' P := by
  obtain ⟨s', t', hp, hc, hd, hR⟩ := ir_attempts_path slot_hsim (slot_fsim keep) M N view
    ring_emitted ring_safe (.init ring_init) carrier_s₀ t₀_slot hs hlab
  exact ⟨s', hp, hR ▸ hc, hd⟩

/-- **The validator answers on every log of the one-slot network and does not reject it.** -/
theorem slot_attempts_answered {o₁ : Prog.AState (Val × Option Nat)}
    (hs : Steps (AttStep (Recover.world keep) (worldH Val slot) M N (irActs L c fuel (Option Nat))
      (fun w => view w.1)) (.live (plug L.cf s₀ P, none)) atts o₁) (n : Nat) :
    ∃ res, acheck Closer.id n (irH L c fuel) M N (irActs L c fuel Val) (fun v => view v.1)
        [split L.cf s₀] (logOf atts) = some res ∧ res.isRejected = false :=
  let ⟨res, h, hr, _⟩ := ir_attempts_answered slot_hsim (slot_fsim keep) M N view
    (show World (fun s t => t = encS s) (plug L.cf s₀ P, none) (split L.cf s₀) from
      ⟨rfl, by simpa [split, carrier_s₀] using t₀_slot⟩) hs n
  ⟨res, h, hr⟩

end Attempts

/-- **Commit on the ring**: `pass(0)` over the one-slot network from the initial state. From
every prefix the run goes on to an end, and a good end is a successor of the IR's `pass(0)`
whose carrier encodes the slot. -/
theorem slot_commit {tr : List (Event OpE)} {w₁ : Val × Option Nat}
    {y₁ : Prog OpE (Val × Option Nat) Err Unit}
    (hpre : PrefixL (worldH Val slot) (irActs L c fuel (Option Nat) (pass, [.int 0]))
      (plug L.cf s₀ P, none) tr w₁ y₁) :
    ∃ tr' o₁, RunL (worldH Val slot) y₁ w₁ tr' o₁ ∧
      RunL (worldH Val slot) (irActs L c fuel (Option Nat) (pass, [.int 0]))
        (plug L.cf s₀ P, none) (tr ++ tr') o₁ ∧
      ∀ w₁', o₁ = .ok () w₁' → ∃ s', IRStep c fuel (pass, [.int 0]) s₀ s' ∧
        carrier L.cf s' = some (encS w₁'.2) ∧ w₁'.1 = plug L.cf s' P := by
  obtain ⟨tr', o₁, hy, hx, hgood⟩ := ir_driver_commit (l := (pass, [.int 0])) rfl
    ring_emitted.pair carrier_s₀
    (ring_safe s₀ (.init ring_init) _ List.mem_cons_self) slot_hsim (total_table _) (noLoop_table _)
    t₀_slot hpre
  exact ⟨tr', o₁, hy, hx, fun w₁' ho =>
    let ⟨s', t', hst, hc, hd, hR⟩ := hgood w₁' ho; ⟨s', hst, hR ▸ hc, hd⟩⟩

/-! ## The mutant -/

/-- `deliver`. -/
def deliverLabel : Label := (deliver, [])

theorem deliver_label : labelB L deliverLabel = true := by decide +kernel

/-- `deliver` from `s₁`, bound by the mutant `handle2`, which answers an operation with the
handler's result but keeps the state of a second run of it. -/
def mutant : Act (Unit × Val) Err Val :=
  handle2 (worldH Unit (hd (L.den c fuel)))
    (inWorld Val (trans (Td.term.toTm (L.den c fuel)) fun _ => frame0 L deliver s₁ []))

/-- Are all the outcomes failures? -/
def onlyErrs (os : List (Option (Out (Unit × Val) Err Val))) : Bool :=
  os.all fun o => match o with
    | some (.err _ _) => true
    | _ => false

/-- Under the mutant, `deliver` from `s₁` has no good run: the second `recv` finds the bag
empty. -/
theorem mutant_no_good : onlyErrs (Act.eval 0 mutant ((), t₁)) = true := by decide +kernel

/-- **`handle2` is refuted on an action the emitter prints.** The IR's `deliver` has the
successor `s₂` from `s₁`; under `handle2` the translated term has no good run. So
`IRConservative` separates bindings: `Prog.handle` has it (`irConservative_handle`), this one
does not. `pass` would not separate them: the bag's flight is a set, and a second `send` of
the same message leaves it as it was. -/
theorem handle2_refuted :
    ¬ IRConservative L c fuel (handle2 (worldH Unit (hd (L.den c fuel)))) := by
  intro h
  obtain ⟨d, t', hr, -⟩ := (h deliverLabel Td s₁ t₁ translateD_ok deliver_label carrier_s₁
    (fun ⟨e, s', he⟩ => hIR_of_runAction deliver_runs e s' he) s₂).1 ring_deliver
  have hall := mutant_no_good
  simp only [onlyErrs, List.all_eq_true] at hall
  have hnone : none ∉ Act.eval 0 mutant ((), t₁) := fun hm => by simpa using hall _ hm
  have hm := (Act.eval_exact hnone _).2 hr
  simpa using hall _ hm

end Discipline.TokenRingBag
