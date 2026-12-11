import Discipline.BridgeTokenRing
import Discipline.BridgeTokenRingSlot
import Discipline.BridgeSubst

/-!
# Non-vacuity: `ir_fair_subst` has an instance with a driver other than the IR's own handler

`BridgeTokenRing.lean:27-29` says "No instance has `Reflects` for a driver other than the IR's
handler", and the only use of `ir_fair_subst` is `next_fair_subst_self` (driver = `hd`,
`R = Eq`). This file discharges `Reflects` for the one-slot network `slot`
(`TokenRingSlot.lean`), whose state type (`Option Nat`) and table share nothing with `hd`,
for the fair label `deliver` of `ringLabels`, on the invariant "the world is the image of a
state the IR model reaches". So `ir_fair_subst` transfers `WF(deliver)` from the slot driver
to the IR model.
-/

namespace Discipline.TokenRingBag

open SpockIR Discipline Composed
open Composed.Source (SEval)
open TypedTLA (Behavior WeakFair StrongFair Enabled NonStutterStep)

/-- The label `deliver`. -/
abbrev deliverL : Label := (deliver, [])

theorem deliverL_mem : deliverL ∈ ringLabels := by simp [ringLabels, deliverL]

/-- The worlds of the slot driver that stand for a state the IR model reaches. -/
def SlotInv (w : Val × Option Nat) : Prop :=
  ∃ s, IRReach c fuel ringLabels s ∧ w.1 = plugL L.cf s P ∧ carrierL L.cf s = some (encS w.2)

/-- `deliver_good_slot`, from membership in the listed states instead of `Reachable`. -/
theorem deliver_good_upTo {s : Val} (hs : s ∈ upTo c fuel K) {x : Option Nat}
    (ht : carrierL L.cf s = some (encS x)) {s' : Val} (hs' : IRStep c fuel deliverL s s') :
    ∃ log d x', SEval slot encS (Td.term.toTm (L.den c fuel))
        (env0 Td (frame0 L deliver s []) x) () log (.ok (d, x') ()) ∧
      s' = plugL L.cf d (encS x') := by
  have h := List.all_eq_true.1 slot_checks s hs
  have hk := List.all_eq_true.1 checks s hs
  simp only [Bool.and_eq_true] at hk
  rw [ht] at h
  simp only [Option.bind_some] at h
  cases hx : slotOf (encS x) with
  | none => rw [hx] at h; cases h
  | some y =>
    rw [hx] at h
    simp only [Bool.and_eq_true] at h
    cases encS_inj (slotOf_sound hx)
    obtain ⟨log, d, x', hse, hs'', -⟩ :=
      driver_good_run translateD_ok Td_init Td_accepted h.2 (mem_succs hk.2 hs')
    exact ⟨log, d, x', hse, hs''⟩

/-- **`Reflects` for the one-slot network, on `deliver`.** Wherever the IR model's handler can
take `deliver` changing the data state, from a world related to a slot world that stands for a
reachable state, the slot driver can too. -/
theorem slot_reflects_deliver :
    (EModel.ofIR L c fuel ringLabels).Reflects (fun s t => t = encS s) slot (hd (L.den c fuel))
      (fun w => w.1) (fun w => w.1) SlotInv deliverL := by
  rintro ⟨d₁, x⟩ ⟨d₂, t₂⟩ ⟨s, hr, h1, hc⟩ ⟨hW1, hW2⟩ ⟨w₂', ⟨⟨hst, hne⟩, -⟩⟩
  simp only at h1 hc hW1 hW2
  subst h1 hW1 hW2
  have hsplit : ((plugL L.cf s P, encS x) : Val × Val) = split L.cf s := (split_fst hc).symm
  rw [hsplit] at hst hne
  obtain ⟨s', ⟨hst', hne'⟩, rfl⟩ :=
    (angle_step_iff ring_emitted ring_safe (fun w => w.1) deliverL_mem hr w₂').1 ⟨hst, hne⟩
  have hmem : s ∈ upTo c fuel K := reach_of_check ring_invariant_check hr
  obtain ⟨log, d, x', hse, rfl⟩ := deliver_good_upTo hmem hc hst'
  have hne'' : plugL L.cf d P ≠ plugL L.cf s P := by
    simp only [split, plugL_plugL] at hne'; exact hne'
  refine ⟨(plugL L.cf d P, x'), ⟨⟨?_, hne''⟩, fun h => hne'' (congrArg Prod.fst h)⟩⟩
  refine (step_seval slot encS deliverL _ x _).2
      ⟨Td, translateD_ok, ring_emitted.labels _ deliverL_mem, log, d, x', ?_, rfl⟩
  rw [frame0_plug]; exact hse

/-- Every behaviour of the ring over the slot stays in `SlotInv`. -/
theorem slot_inv {b₁ : Behavior (Val × Option Nat)}
    (hb : ((EModel.ofIR L c fuel ringLabels).toSpec slot (· = none)).IsBehavior b₁) (k : Nat) :
    SlotInv (b₁ k) := by
  obtain ⟨e, he, hk⟩ := slot_behaviour_subst hb
  exact ⟨e k, he.reach k, (hk k).1, (hk k).2⟩

/-- **Fairness transfer for a driver that is not the model's handler.** A behaviour of the
token ring over the one-slot network that is weakly fair for `deliver` (view: the data state)
is matched, index by index, by a behaviour of the IR model that is weakly fair for the IR's
`deliver`. -/
theorem slot_fair_subst {b₁ : Behavior (Val × Option Nat)}
    (hb : (EModel.ofIR L c fuel ringLabels).Fair slot (· = none) (fun w => w.1)
      (· = deliverL) (fun _ => False) b₁) :
    ∃ e, IRBehavior c fuel ringLabels e ∧
      WeakFair (Lentil.angle (fun s => (split L.cf s).1) (IRStep c fuel deliverL)) e ∧
      ∀ k, (b₁ k).1 = plugL L.cf (e k) P ∧
        ∃ t, carrierL L.cf (e k) = some t ∧ t = encS (b₁ k).2 := by
  obtain ⟨e, he, hwf, -, hk⟩ := ir_fair_subst ring_emitted ring_safe slot_hsim
    (I₁ := (· = none)) (fun _ h => h ▸ t₀_slot) (v₁ := fun w => w.1) (v₂ := fun w => w.1)
    (wf := (· = deliverL)) (sf := fun _ => False) (Inv := SlotInv)
    (fun l h => by rcases h with rfl | h; exact deliverL_mem; exact h.elim)
    (fun _ _ hW => hW.1)
    (fun l h => by rcases h with rfl | h; exact slot_reflects_deliver; exact h.elim)
    hb (slot_inv hb.1)
  exact ⟨e, he, hwf _ rfl, hk⟩

end Discipline.TokenRingBag

/-! ## The hypothesis of `slot_fair_subst` is met by a behaviour that delivers infinitely often

A behaviour that stutters at `s₀` is weakly fair for `deliver` (it is never enabled there), so
`slot_fair_subst` alone could be read of that behaviour only. `slotCycle` goes round the ring
over the one-slot network, takes `deliver` at least every second step, and is fair. -/

namespace Discipline.TokenRingBag

open SpockIR Discipline Composed
open Composed.Source (SEval)
open TypedTLA (Behavior WeakFair StrongFair Enabled NonStutterStep)

/-- `deliver` has a successor at `s`. -/
def isDel (s : Val) : Bool := !(succs c fuel deliver [s]).isEmpty

/-- The successors of the ring's labels at `s`, `deliver` first. -/
def ringSuccs (s : Val) : List Val :=
  succs c fuel deliver [s] ++ (List.range 3).flatMap fun i => succs c fuel pass (s :: argsAt i)

/-- The first of them. -/
def pick (s : Val) : Val := (ringSuccs s).headD s

/-- The kernel's check: at each listed state `pick` is a successor that changes the data
state, stays among the listed states, and `deliver` is enabled here or after the pick. -/
theorem cycle_check : ((upTo c fuel K).all fun s =>
    !(ringSuccs s).isEmpty && !valEq (plugL L.cf (pick s) P) (plugL L.cf s P) &&
      (upTo c fuel K).any (valEq (pick s)) && (isDel s || isDel (pick s))) = true := by
  decide +kernel

theorem s₀_upTo : s₀ ∈ upTo c fuel K := reach_of_check ring_invariant_check (.init ring_init rfl)

/-- The IR path that always takes `pick`. -/
def cyc : Nat → Val
  | 0 => s₀
  | k + 1 => pick (cyc k)

theorem check_at {s : Val} (hs : s ∈ upTo c fuel K) :
    (ringSuccs s).isEmpty = false ∧ valEq (plugL L.cf (pick s) P) (plugL L.cf s P) = false ∧
      pick s ∈ upTo c fuel K ∧ (isDel s = true ∨ isDel (pick s) = true) := by
  have h := List.all_eq_true.1 cycle_check s hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨y, hy, he⟩ := List.any_eq_true.1 h3
  exact ⟨h1, h2, valEq_sound he ▸ hy, h4⟩

theorem cyc_upTo (k : Nat) : cyc k ∈ upTo c fuel K := by
  induction k with
  | zero => exact s₀_upTo
  | succ k ih => exact (check_at ih).2.2.1

/-- The slot a listed state's carrier encodes. -/
theorem slot_of_upTo {s : Val} (hs : s ∈ upTo c fuel K) : ∃ x, carrierL L.cf s = some (encS x) := by
  have h := List.all_eq_true.1 slot_checks s hs
  cases hc : carrierL L.cf s with
  | none => rw [hc] at h; cases h
  | some t =>
    rw [hc] at h
    simp only [Option.bind_some] at h
    cases hx : slotOf t with
    | none => rw [hx] at h; cases h
    | some x => exact ⟨x, by rw [slotOf_sound hx]⟩

/-- The slot along the path. -/
noncomputable def cycSlot (k : Nat) : Option Nat := Classical.choose (slot_of_upTo (cyc_upTo k))

theorem cycSlot_spec (k : Nat) : carrierL L.cf (cyc k) = some (encS (cycSlot k)) :=
  Classical.choose_spec (slot_of_upTo (cyc_upTo k))

/-- The behaviour over the one-slot network. -/
noncomputable def slotCycle : Behavior (Val × Option Nat) := fun k => (plugL L.cf (cyc k) P, cycSlot k)

/-- The slot after a good run is the slot the successor's carrier encodes. -/
theorem slot_after {d s' : Val} {x' y : Option Nat} (h : s' = plugL L.cf d (encS x'))
    (hc : carrierL L.cf s' = some (encS y)) : y = x' := by
  subst h
  have hcf : L.cf = [L.cf.head!] := by decide +kernel
  rw [hcf, carrierL_one, plugL_one] at hc
  exact encS_inj (carrier_plug hc)

/-- A `deliver` successor at a listed state is a step of the slot-bound `deliver`. -/
theorem slot_step_deliver {s s' : Val} (hs : s ∈ upTo c fuel K) {x y : Option Nat}
    (hc : carrierL L.cf s = some (encS x)) (hc' : carrierL L.cf s' = some (encS y))
    (hst : IRStep c fuel deliverL s s') :
    (EModel.ofIR L c fuel ringLabels).step slot deliverL (plugL L.cf s P, x) (plugL L.cf s' P, y) := by
  obtain ⟨log, d, x', hse, hs'⟩ := deliver_good_upTo hs hc hst
  cases slot_after hs' hc'
  refine (step_seval slot encS deliverL _ x _).2
    ⟨Td, translateD_ok, ring_emitted.labels _ deliverL_mem, log, d, y, ?_, ?_⟩
  · rw [frame0_plug]; exact hse
  · rw [hs', plugL_plugL]

theorem passL_mem {i : Nat} (hi : i < 3) : ((pass, argsAt i) : Label) ∈ ringLabels := by
  rcases i with _ | _ | _ | i
  · simp [ringLabels, argsAt]
  · simp [ringLabels, argsAt]
  · simp [ringLabels, argsAt]
  · omega

/-- A `pass(i)` successor at a listed state is a step of the slot-bound `pass(i)`. -/
theorem slot_step_pass {s s' : Val} (hs : s ∈ upTo c fuel K) {i : Nat} (hi : i < 3)
    {x y : Option Nat} (hc : carrierL L.cf s = some (encS x))
    (hc' : carrierL L.cf s' = some (encS y)) (hmem : s' ∈ succs c fuel pass (s :: argsAt i)) :
    (EModel.ofIR L c fuel ringLabels).step slot (pass, argsAt i) (plugL L.cf s P, x)
      (plugL L.cf s' P, y) := by
  have h := List.all_eq_true.1 slot_checks s hs
  rw [hc] at h
  simp only [Option.bind_some] at h
  cases hx : slotOf (encS x) with
  | none => rw [hx] at h; cases h
  | some z =>
    rw [hx] at h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    cases encS_inj (slotOf_sound hx)
    obtain ⟨log, d, x', hse, hs', -⟩ :=
      driver_good_run translate_ok T_init T_accepted (h.1 i hi) hmem
    cases slot_after hs' hc'
    refine (step_seval slot encS (pass, argsAt i) _ x _).2
      ⟨T, translate_ok, ring_emitted.labels _ (passL_mem hi), log, d, y, ?_, ?_⟩
    · rw [frame0_plug]; exact hse
    · rw [hs', plugL_plugL]

/-- Each step of `slotCycle` is a step of a ring label over the slot, and a `deliver` step
where `deliver` is enabled. -/
theorem cycle_step (k : Nat) :
    (∃ l ∈ ringLabels,
      (EModel.ofIR L c fuel ringLabels).step slot l (slotCycle k) (slotCycle (k + 1))) ∧
    (isDel (cyc k) = true →
      (EModel.ofIR L c fuel ringLabels).step slot deliverL (slotCycle k) (slotCycle (k + 1))) := by
  have hs := cyc_upTo k
  obtain ⟨hne, -, -, -⟩ := check_at hs
  have hd : ∀ s', s' ∈ succs c fuel deliver [cyc k] → pick (cyc k) = s' →
      (EModel.ofIR L c fuel ringLabels).step slot deliverL (slotCycle k) (slotCycle (k + 1)) :=
    fun s' hm hp => by
      have hst : IRStep c fuel deliverL (cyc k) (cyc (k + 1)) := by
        show IRStep c fuel deliverL (cyc k) (pick (cyc k)); rw [hp]; exact run_of_mem_succs hm
      exact slot_step_deliver hs (cycSlot_spec k) (cycSlot_spec (k + 1)) hst
  cases hl : succs c fuel deliver [cyc k] with
  | cons y ys =>
    have hp : pick (cyc k) = y := by simp [pick, ringSuccs, hl]
    exact ⟨⟨deliverL, deliverL_mem, hd y (by rw [hl]; exact List.mem_cons_self) hp⟩,
      fun _ => hd y (by rw [hl]; exact List.mem_cons_self) hp⟩
  | nil =>
    refine ⟨?_, fun h => by simp [isDel, hl] at h⟩
    have hne' : ((List.range 3).flatMap fun i => succs c fuel pass (cyc k :: argsAt i)) ≠ [] := by
      intro h; simp [ringSuccs, hl, h] at hne
    obtain ⟨y, ys, hys⟩ := List.exists_cons_of_ne_nil hne'
    have hp : pick (cyc k) = y := by simp [pick, ringSuccs, hl, hys]
    have hy : y ∈ (List.range 3).flatMap fun i => succs c fuel pass (cyc k :: argsAt i) := by
      rw [hys]; exact List.mem_cons_self
    obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.1 hy
    have hi' := List.mem_range.1 hi
    refine ⟨(pass, argsAt i), passL_mem hi', ?_⟩
    have := slot_step_pass hs hi' (cycSlot_spec k) (cycSlot_spec (k + 1))
      (s' := cyc (k + 1)) (by show pick (cyc k) ∈ _; rw [hp]; exact hmem)
    exact this

/-- `slotCycle` changes its data state at every step. -/
theorem cycle_moves (k : Nat) : (slotCycle (k + 1)).1 ≠ (slotCycle k).1 :=
  ne_of_valEq (check_at (cyc_upTo k)).2.1

/-- **`slotCycle` is a behaviour of the ring over the one-slot network, weakly fair for
`deliver`, and takes `deliver` infinitely often.** So the hypothesis of `slot_fair_subst` is
met by a behaviour in which the fair label fires, not only by one that stutters. -/
theorem slotCycle_fair :
    (EModel.ofIR L c fuel ringLabels).Fair slot (· = none) (fun w => w.1) (· = deliverL)
      (fun _ => False) slotCycle ∧
    ∀ k, ∃ m, m ≥ k ∧ NonStutterStep
      (Lentil.angle (fun w => w.1) ((EModel.ofIR L c fuel ringLabels).step slot deliverL))
      (slotCycle m) (slotCycle (m + 1)) := by
  have hinf : ∀ k, ∃ m, m ≥ k ∧ NonStutterStep
      (Lentil.angle (fun w => w.1) ((EModel.ofIR L c fuel ringLabels).step slot deliverL))
      (slotCycle m) (slotCycle (m + 1)) := by
    intro k
    have hns : ∀ m, isDel (cyc m) = true → NonStutterStep
        (Lentil.angle (fun w => w.1) ((EModel.ofIR L c fuel ringLabels).step slot deliverL))
        (slotCycle m) (slotCycle (m + 1)) := fun m h =>
      ⟨⟨(cycle_step m).2 h, cycle_moves m⟩, fun he => cycle_moves m (congrArg Prod.fst he)⟩
    rcases (check_at (cyc_upTo k)).2.2.2 with h | h
    · exact ⟨k, Nat.le_refl _, hns k h⟩
    · exact ⟨k + 1, Nat.le_succ _, hns (k + 1) h⟩
  have hc0 : cycSlot 0 = none := by
    have h := cycSlot_spec 0
    rw [show cyc 0 = s₀ from rfl, carrier_s₀, t₀_slot] at h
    exact (encS_inj (Option.some.inj h)).symm
  refine ⟨⟨⟨⟨⟨s₀, ring_init, rfl⟩, hc0⟩, fun k => Or.inl ?_⟩, fun l hl => ?_, fun _ h => h.elim⟩,
    hinf⟩
  · obtain ⟨l, hl, hst⟩ := (cycle_step k).1
    exact (EModel.toSpec_next _ _ _ _ _).2 ⟨l, hl, hst⟩
  · subst hl; exact Or.inr hinf

/-- So `slot_fair_subst` applies to `slotCycle`. -/
theorem slotCycle_transfers :
    ∃ e, IRBehavior c fuel ringLabels e ∧
      WeakFair (Lentil.angle (fun s => (split L.cf s).1) (IRStep c fuel deliverL)) e :=
  let ⟨e, he, hw, _⟩ := slot_fair_subst slotCycle_fair.1
  ⟨e, he, hw⟩

end Discipline.TokenRingBag

