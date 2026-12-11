import Discipline.BridgeTokenRing
import Discipline.BridgeValidator
import Discipline.BridgeSubst

/-!
# The driver theorems, on the token ring over a one-slot network

The corollaries of `Discipline.BridgeDriver`, `BridgeValidator` and `BridgeSubst` at the token
ring (`Discipline.BridgeTokenRing`). The driver is the one-slot network of
`Discipline.TokenRingSlot`, which is not the model's handler: it refuses a second send, where
the model's `Bag` accepts it (`slot_refuses`).

Each instance is stated once, for any labels that meet `Emitted` and `Safe` (`_of`), and then
at `next` (`_next`, the model's own action) and at the hand-listed `ringLabels`.

* `slot_behaviour_subst`, `slot_behaviour_subst_next`: each behaviour of the workload over the
  network is a behaviour of the IR model. `slot_step`: the network has a step.
* `slot_attempts_path`, `slot_attempts_path_next`: the lines of an execution are a path of the
  IR model. `slot_one_line`, `slot_one_line_path`: an execution with a line exists, and its
  line is a step of the IR's `pass(0)` from `s₀`; the theorem is not about empty logs only.
* `slot_attempts_answered`: the validator answers on every log and rejects none.
  `slot_log_path`: and every such log is a path of the IR model from `s₀`, whichever way the
  execution ends. `ring_acheck_sound`: whatever the validator accepts from `s₀` is.
* `slot_commit`: commit for `pass(0)`.
-/

namespace Discipline.TokenRingBag

open SpockIR Discipline Composed
open Composed.Prog (inWorld Steps AttStep Recover Attempt linesOf logOf acheck Closer World
  PrefixL RunL Matcher FSim fsim_atomic Line AEnd AState ALine HSim)
open Composed.Source (worldH)
open TypedTLA (Behavior)

variable {labels : List Label}

/-! ## Substitution -/

/-- Substitution over the one-slot network, for any labels the bridge covers. -/
theorem slot_behaviour_subst_of (E : Emitted L c fuel labels t₀) (S : Safe c fuel labels)
    {b₁ : Behavior (Val × Option Nat)}
    (hb : ((EModel.ofIR L c fuel labels).toSpec slot (· = none)).IsBehavior b₁) :
    ∃ e, IRBehavior c fuel labels e ∧
      ∀ k, (b₁ k).1 = plugL L.cf (e k) P ∧ carrierL L.cf (e k) = some (encS (b₁ k).2) := by
  obtain ⟨e, he, hk⟩ := ir_behaviour_subst E S slot_hsim (I₁ := (· = none))
    (fun _ h => h ▸ t₀_slot) hb
  exact ⟨e, he, fun k => let ⟨h₁, t, ht, hR⟩ := hk k; ⟨h₁, hR ▸ ht⟩⟩

/-- **Substitution, for the model's own `next`**: every behaviour of `next` over the one-slot
network, from the empty slot, is index by index a behaviour `Init ∧ □[Next]` of the IR model,
with the same data state and a carrier that encodes the slot. -/
theorem slot_behaviour_subst_next {b₁ : Behavior (Val × Option Nat)}
    (hb : ((EModel.ofIR L c fuel nextLabels).toSpec slot (· = none)).IsBehavior b₁) :
    ∃ e, IRBehavior c fuel nextLabels e ∧
      ∀ k, (b₁ k).1 = plugL L.cf (e k) P ∧ carrierL L.cf (e k) = some (encS (b₁ k).2) :=
  slot_behaviour_subst_of next_emitted next_safe hb

/-- **Substitution, for the listed actions** `pass(0..2)` and `deliver`. -/
theorem slot_behaviour_subst {b₁ : Behavior (Val × Option Nat)}
    (hb : ((EModel.ofIR L c fuel ringLabels).toSpec slot (· = none)).IsBehavior b₁) :
    ∃ e, IRBehavior c fuel ringLabels e ∧
      ∀ k, (b₁ k).1 = plugL L.cf (e k) P ∧ carrierL L.cf (e k) = some (encS (b₁ k).2) :=
  slot_behaviour_subst_of ring_emitted ring_safe hb

theorem pass_label : labelB L (pass, [.int 0]) = true := by decide +kernel

theorem pass_strict : strictB L (pass, [.int 0]) = true := by decide +kernel

/-- **The network takes a step**: `pass(0)` over the one-slot network, from the initial data
state and the empty slot, has a step to the data state of `s₁`. The substitution is not about
a model that cannot move. -/
theorem slot_step : ∃ x', (EModel.ofIR L c fuel labels).step slot (pass, [.int 0])
    (plugL L.cf s₀ P, none) (plugL L.cf s₁ P, x') := by
  obtain ⟨log, d, x', hrun, hs₁, -, -⟩ := slot_pass_good_run
  refine ⟨x', (step_seval slot encS _ _ _ _).2 ⟨T, translate_ok, pass_label, log, d, x', ?_, ?_⟩⟩
  · rw [frame0_plug]
    exact hrun
  · rw [hs₁, plugL_plugL]

/-! ## Attempts -/

/-- A failed operation of the one-slot network leaves the slot as it was. -/
theorem slot_fsim (keep : Err → Bool) : FSim keep (fun s t => t = encS s) Eq slot :=
  fsim_atomic (fun β cmd s₁ s₂ e s₁' hR hr => by
    have ho := Act.run_det.1 hr
    cases cmd with
    | call n k args =>
      cases k with
      | nil =>
        simp only [tableOut] at ho
        split at ho <;> cases ho
        exact hR
      | cons _ _ => cases ho; exact hR
    | fill _ _ => cases ho; exact hR
    | read _ _ _ => cases ho; exact hR) keep

theorem slot_world₀ : World (fun s t => t = encS s) (plugL L.cf s₀ P, (none : Option Nat))
    (split L.cf s₀) :=
  ⟨rfl, by simpa [split, carrier_s₀] using t₀_slot⟩

section Attempts

variable {W : Type} [DecidableEq W] {Ob : Type} [DecidableEq Ob] {A : Type} [DecidableEq A]
  (keep : Err → Bool) (M : Matcher OpE W) (N : Prog.OpName OpE A) (view : Val → Ob)
  {atts : List (Attempt Label W Ob A)}

/-- The harness over the one-slot network: it goes on after failed attempts and puts the
workload's state back. -/
abbrev slotStep : AState (Val × Option Nat) → Attempt Label W Ob A →
    AState (Val × Option Nat) → Prop :=
  AttStep (Recover.world keep) (worldH Val slot) M N (irActs L c fuel (Option Nat))
    (fun w => view w.1)

/-- The driver theorem over the one-slot network, for any labels the bridge covers. -/
theorem slot_attempts_path_of (E : Emitted L c fuel labels t₀) (S : Safe c fuel labels)
    {w' : Val × Option Nat}
    (hs : Steps (slotStep keep M N view) (.live (plugL L.cf s₀ P, none)) atts (.live w'))
    (hlab : ∀ ln ∈ linesOf atts, ln.lab ∈ labels) :
    ∃ s', Steps (IRLine L c fuel view) s₀ (linesOf atts) s' ∧
      carrierL L.cf s' = some (encS w'.2) ∧ w'.1 = plugL L.cf s' P := by
  obtain ⟨s', t', hp, hc, hd, hR⟩ := ir_attempts_path slot_hsim (slot_fsim keep) M N view
    E S (.init ring_init rfl) carrier_s₀ t₀_slot hs hlab
  exact ⟨s', hp, hR ▸ hc, hd⟩

/-- **The driver theorem on the ring, for `next`.** A harness runs `next` over the one-slot
network: the lines of every execution from the initial state that ends in a state are a path
of `next` steps of the IR model from `s₀`, and the slot encodes the carrier of the path's
end. -/
theorem slot_attempts_path_next {w' : Val × Option Nat}
    (hs : Steps (slotStep keep M N view) (.live (plugL L.cf s₀ P, none)) atts (.live w'))
    (hlab : ∀ ln ∈ linesOf atts, ln.lab ∈ nextLabels) :
    ∃ s', Steps (IRLine L c fuel view) s₀ (linesOf atts) s' ∧
      carrierL L.cf s' = some (encS w'.2) ∧ w'.1 = plugL L.cf s' P :=
  slot_attempts_path_of keep M N view next_emitted next_safe hs hlab

/-- **The driver theorem on the ring, for the listed actions.** -/
theorem slot_attempts_path {w' : Val × Option Nat}
    (hs : Steps (slotStep keep M N view) (.live (plugL L.cf s₀ P, none)) atts (.live w'))
    (hlab : ∀ ln ∈ linesOf atts, ln.lab ∈ ringLabels) :
    ∃ s', Steps (IRLine L c fuel view) s₀ (linesOf atts) s' ∧
      carrierL L.cf s' = some (encS w'.2) ∧ w'.1 = plugL L.cf s' P :=
  slot_attempts_path_of keep M N view ring_emitted ring_safe hs hlab

omit [DecidableEq W] in
/-- **An execution with a line exists**, for every matcher and harness policy: `pass(0)` from
the initial state. The hypothesis of `slot_attempts_path` is met with a log that is not
empty. -/
theorem slot_one_line : ∃ (atts : List (Attempt Label W Ob A)) (w' : Val × Option Nat)
    (ops : List W), Steps (slotStep keep M N view) (.live (plugL L.cf s₀ P, none)) atts (.live w') ∧
      linesOf atts = [{ lab := (pass, [.int 0]), ops := ops }] := by
  obtain ⟨x', hst⟩ := slot_step (labels := ringLabels)
  obtain ⟨a, tr, hr⟩ := (Prog.toTransition_handle _ _ _ _).1 hst
  exact ⟨[.line { lab := (pass, [.int 0]), ops := tr.map M.enc, obs := none }], _, _,
    .step (show AttStep _ _ M N _ _ (.live _) (.line _) (.live _) from ⟨tr, a, rfl, hr, rfl⟩)
      (.refl _), rfl⟩

/-- **The driver theorem, on a log that is not empty**: some execution over the one-slot
network writes one line, and that line is a step of the IR's `pass(0)` from `s₀` to a state
whose carrier encodes the slot the network is left with. -/
theorem slot_one_line_path : ∃ (atts : List (Attempt Label W Ob A)) (w' : Val × Option Nat),
    Steps (slotStep keep M N view) (.live (plugL L.cf s₀ P, none)) atts (.live w') ∧
      (linesOf atts).length = 1 ∧
      ∃ s', IRStep c fuel (pass, [.int 0]) s₀ s' ∧ carrierL L.cf s' = some (encS w'.2) ∧
        w'.1 = plugL L.cf s' P := by
  obtain ⟨atts, w', ops, hs, hlines⟩ := slot_one_line keep M N view
  have hlab : ∀ ln ∈ linesOf atts, ln.lab ∈ ringLabels := by
    rw [hlines]
    intro ln hln
    cases List.mem_singleton.1 hln
    exact List.mem_cons_self
  obtain ⟨s', hp, hc, hd⟩ := slot_attempts_path keep M N view hs hlab
  refine ⟨atts, w', hs, by rw [hlines]; rfl, ?_⟩
  rw [hlines] at hp
  cases hp with
  | step h₁ h₂ => cases h₂; exact ⟨s', h₁.1, hc, hd⟩

/-- **The validator is sound for the ring**: an end its answer allows on a log from `s₀` is
reached by a path of the IR model along the log's lines. -/
theorem ring_acheck_sound {entries : List (ALine Label W Ob A)}
    (hlab : ∀ ln ∈ linesIn entries, ln.lab ∈ ringLabels) {n : Nat} {res : AEnd (Val × Val)}
    (hv : acheck Closer.id n (irH L c fuel) M N (irActs L c fuel Val) (fun v => view v.1)
      [split L.cf s₀] entries = some res) {o : AState (Val × Val)} (ho : res.Has o) :
    ∃ s', Steps (IRLine L c fuel view) s₀ (linesIn entries) s' ∧
      ∀ v', o = .live v' → v' = split L.cf s' := by
  obtain ⟨s, hs, s', hp, -, hv'⟩ := ir_acheck_sound ring_emitted ring_safe M N view
    (states := [s₀]) (fun s hs => by cases List.mem_singleton.1 hs; exact .init ring_init rfl)
    hlab hv ho
  cases List.mem_singleton.1 hs
  exact ⟨s', hp, hv'⟩

/-- **The validator answers on every log of the one-slot network and does not reject it.** -/
theorem slot_attempts_answered {o₁ : AState (Val × Option Nat)}
    (hs : Steps (slotStep keep M N view) (.live (plugL L.cf s₀ P, none)) atts o₁) (n : Nat) :
    ∃ res, acheck Closer.id n (irH L c fuel) M N (irActs L c fuel Val) (fun v => view v.1)
        [split L.cf s₀] (logOf atts) = some res ∧ res.isRejected = false :=
  let ⟨res, h, hr, _⟩ := ir_attempts_answered slot_hsim (slot_fsim keep) M N view slot_world₀ hs n
  ⟨res, h, hr⟩

/-- **Every log of the one-slot network is a path of the IR model**, however the execution
ends (in a state or in a partial line): the validator does not reject it, so its lines are
`IRLine` steps from `s₀`. -/
theorem slot_log_path {o₁ : AState (Val × Option Nat)}
    (hs : Steps (slotStep keep M N view) (.live (plugL L.cf s₀ P, none)) atts o₁)
    (hlab : ∀ ln ∈ linesOf atts, ln.lab ∈ ringLabels) :
    ∃ s', Steps (IRLine L c fuel view) s₀ (linesOf atts) s' := by
  obtain ⟨res, hv, hrej⟩ := slot_attempts_answered keep M N view hs 0
  obtain ⟨s, hs, s', hp⟩ := ir_not_rejected_path ring_emitted ring_safe M N view
    (states := [s₀]) (fun s hs => by cases List.mem_singleton.1 hs; exact .init ring_init rfl)
    (by rw [linesIn_logOf]; exact hlab) hv hrej
  cases List.mem_singleton.1 hs
  exact ⟨s', linesIn_logOf atts ▸ hp⟩

end Attempts

/-- **Commit on the ring**: `pass(0)` over the one-slot network from the initial state. From
every prefix the run goes on to an end, and a good end is a successor of the IR's `pass(0)`
whose carrier encodes the slot. -/
theorem slot_commit {tr : List (Event OpE)} {w₁ : Val × Option Nat}
    {y₁ : Prog OpE (Val × Option Nat) Err Unit}
    (hpre : PrefixL (worldH Val slot) (irActs L c fuel (Option Nat) (pass, [.int 0]))
      (plugL L.cf s₀ P, none) tr w₁ y₁) :
    ∃ tr' o₁, RunL (worldH Val slot) y₁ w₁ tr' o₁ ∧
      RunL (worldH Val slot) (irActs L c fuel (Option Nat) (pass, [.int 0]))
        (plugL L.cf s₀ P, none) (tr ++ tr') o₁ ∧
      ∀ w₁', o₁ = .ok () w₁' → ∃ s', IRStep c fuel (pass, [.int 0]) s₀ s' ∧
        carrierL L.cf s' = some (encS w₁'.2) ∧ w₁'.1 = plugL L.cf s' P := by
  obtain ⟨tr', o₁, hy, hx, hgood⟩ := ir_driver_commit (l := (pass, [.int 0])) rfl
    ring_emitted.pair pass_strict carrier_s₀
    (ring_safe s₀ (.init ring_init rfl) _ List.mem_cons_self) slot_hsim (total_table _) (noLoop_table _)
    t₀_slot hpre
  exact ⟨tr', o₁, hy, hx, fun w₁' ho =>
    let ⟨s', t', hst, hc, hd, hR⟩ := hgood w₁' ho; ⟨s', hst, hR ▸ hc, hd⟩⟩

end Discipline.TokenRingBag
