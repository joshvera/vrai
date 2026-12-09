import Discipline.BridgeStep

/-!
# Substitution and contracts, for a model that comes from IR

`EModel.behaviour_subst`, `EModel.fair_subst` (`EffectSubst.lean`) and `Prog.soundness`
(`Effects.lean`) are about any `EModel` and any handler. Here the model is `EModel.ofIR` and
the simulated handler is the IR's own (`hd`), and the conclusions are about the IR's
behaviours and successors (`IRBehavior`, `IRStep`), through `Discipline.BridgeStep`.

* `ir_behaviour_subst`: a handler that simulates the IR's handler, bound to the workload of an
  IR model: each of its behaviours is, index by index, a behaviour of the IR model with the
  same data state and a related handle.
* `ir_obs_subst`: so every property of the sequence of data states that holds of all the IR
  model's behaviours holds of the driver's.
* `ir_fair_subst`: with fairness. A fair behaviour under the driver is matched by a behaviour
  of the IR model that is weakly (strongly) fair for the same labels, fairness read on the IR
  action's own steps (`IRStep`). The side conditions are those of `fair_subst`; `Reflects` is
  an obligation on the driver, not on the IR model.
* `ir_soundness`: a postcondition proved of an action against a contract `sp` that the IR's
  handler refines holds of every successor of the IR action.

The IR model is asked for `Emitted` and `Safe` (`Discipline.BridgeCheck` decides both);
`ir_soundness` needs neither `Safe` nor the initial states.
-/

namespace Discipline

open SpockIR
open Composed
open Composed.Prog (HSim World inWorld)
open TypedTLA (Behavior WeakFair StrongFair Enabled NonStutterStep)

variable {L : Layout} {c : Ctx} {fuel : Nat} {labels : List Label} {t₀ : Val}
variable {τ₁ : Type} {R : τ₁ → Val → Prop} {h₁ : Handler OpE τ₁ Err}

/-! ## Behaviours -/

/-- **Handler substitution, for an IR model.** -/
theorem ir_behaviour_subst (E : Emitted L c fuel labels t₀) (S : Safe c fuel labels)
    (hh : HSim R h₁ (hd (L.den c fuel))) {I₁ : τ₁ → Prop} (hI : ∀ t₁, I₁ t₁ → R t₁ t₀)
    {b₁ : Behavior (Val × τ₁)}
    (hb : ((EModel.ofIR L c fuel labels).toSpec h₁ I₁).IsBehavior b₁) :
    ∃ e, IRBehavior c fuel labels e ∧
      ∀ k, (b₁ k).1 = plug L.cf (e k) P ∧ ∃ t, carrier L.cf (e k) = some t ∧ R (b₁ k).2 t := by
  obtain ⟨b₂, hb₂, hW⟩ := EModel.behaviour_subst (I₂ := (· = t₀)) _ hh
    (fun t₁ h => ⟨t₀, rfl, hI t₁ h⟩) hb
  obtain ⟨e, he, rfl⟩ := ir_of_ofIR_behaviour E S hb₂
  refine ⟨e, he, fun k => ?_⟩
  obtain ⟨t, ht⟩ := E.carrier_reach (he.reach k)
  have hk : World R (b₁ k) (split L.cf (e k)) := hW k
  exact ⟨hk.1, t, ht, by simpa [split, ht] using hk.2⟩

/-- **Properties of the data states transfer** from the IR model to a simulating driver. -/
theorem ir_obs_subst (E : Emitted L c fuel labels t₀) (S : Safe c fuel labels)
    (hh : HSim R h₁ (hd (L.den c fuel))) {I₁ : τ₁ → Prop} (hI : ∀ t₁, I₁ t₁ → R t₁ t₀)
    {Pr : (Nat → Val) → Prop}
    (hP : ∀ e, IRBehavior c fuel labels e → Pr fun k => plug L.cf (e k) P)
    {b₁ : Behavior (Val × τ₁)}
    (hb : ((EModel.ofIR L c fuel labels).toSpec h₁ I₁).IsBehavior b₁) : Pr fun k => (b₁ k).1 := by
  obtain ⟨e, he, hk⟩ := ir_behaviour_subst E S hh hI hb
  have : (fun k => (b₁ k).1) = fun k => plug L.cf (e k) P := funext fun k => (hk k).1
  rw [this]
  exact hP e he

/-! ## Fairness -/

/-- The world of a state with a carrier determines the state. -/
theorem split_inj {cf : Nat} {s s' t t' : Val} (hs : carrier cf s = some t)
    (hs' : carrier cf s' = some t') (h : split cf s = split cf s') : s = s' := by
  rw [← join_split hs, ← join_split hs', h]

/-- An angle step of the bound model from the world of a reachable state is an angle step of
the IR action, to the state whose world it reaches. -/
theorem angle_step_iff {V : Type} (E : Emitted L c fuel labels t₀) (S : Safe c fuel labels)
    (v : Val × Val → V) {l : Label} (hl : l ∈ labels) {s : Val}
    (hr : IRReach c fuel labels s) (w' : Val × Val) :
    Lentil.angle v ((EModel.ofIR L c fuel labels).step (hd (L.den c fuel)) l) (split L.cf s) w' ↔
      ∃ s', Lentil.angle (fun s => v (split L.cf s)) (IRStep c fuel l) s s' ∧
        w' = split L.cf s' := by
  obtain ⟨t, ht⟩ := E.carrier_reach hr
  simp only [Lentil.angle, ofIR_step_iff E.prog E.pair labels (E.labels l hl) ht (S s hr l hl)]
  constructor
  · rintro ⟨⟨s', hst, rfl⟩, hv⟩
    exact ⟨s', ⟨hst, hv⟩, rfl⟩
  · rintro ⟨s', ⟨hst, hv⟩, rfl⟩
    exact ⟨⟨s', hst, rfl⟩, hv⟩

/-- Fairness of a label on a behaviour of the bound model that is the world of an IR
behaviour is fairness of the IR action on that behaviour. -/
theorem fair_of_ofIR {V : Type} (E : Emitted L c fuel labels t₀) (S : Safe c fuel labels)
    (v : Val × Val → V) {l : Label} (hl : l ∈ labels) {e : Nat → Val}
    (he : IRBehavior c fuel labels e) :
    (WeakFair (Lentil.angle v ((EModel.ofIR L c fuel labels).step (hd (L.den c fuel)) l))
        (fun k => split L.cf (e k)) →
      WeakFair (Lentil.angle (fun s => v (split L.cf s)) (IRStep c fuel l)) e) ∧
    (StrongFair (Lentil.angle v ((EModel.ofIR L c fuel labels).step (hd (L.den c fuel)) l))
        (fun k => split L.cf (e k)) →
      StrongFair (Lentil.angle (fun s => v (split L.cf s)) (IRStep c fuel l)) e) := by
  have hen : ∀ m, Enabled (Lentil.angle (fun s => v (split L.cf s)) (IRStep c fuel l)) (e m) →
      Enabled (Lentil.angle v ((EModel.ofIR L c fuel labels).step (hd (L.den c fuel)) l))
        (split L.cf (e m)) := by
    rintro m ⟨s', ha, hne⟩
    obtain ⟨t, ht⟩ := E.carrier_reach (he.reach m)
    obtain ⟨t', ht'⟩ := E.carrier_reach (.step (he.reach m) hl ha.1)
    exact ⟨split L.cf s', (angle_step_iff E S v hl (he.reach m) _).2 ⟨s', ha, rfl⟩,
      fun h => hne (split_inj ht' ht h)⟩
  have hst : ∀ m, NonStutterStep
      (Lentil.angle v ((EModel.ofIR L c fuel labels).step (hd (L.den c fuel)) l))
        (split L.cf (e m)) (split L.cf (e (m + 1))) →
      NonStutterStep (Lentil.angle (fun s => v (split L.cf s)) (IRStep c fuel l))
        (e m) (e (m + 1)) := by
    rintro m ⟨ha, hne⟩
    obtain ⟨s', ha', he'⟩ := (angle_step_iff E S v hl (he.reach m) _).1 ha
    obtain ⟨t', ht'⟩ := E.carrier_reach (.step (he.reach m) hl ha'.1)
    obtain ⟨t₁, ht₁⟩ := E.carrier_reach (he.reach (m + 1))
    have : e (m + 1) = s' := split_inj ht₁ ht' he'
    exact ⟨this ▸ ha', fun h => hne (congrArg (split L.cf) h)⟩
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact Or.inl fun k => let ⟨m, hm, hx⟩ := h k; ⟨m, hm, fun hx' => hx (hen m hx')⟩
    · exact Or.inr fun k => let ⟨m, hm, hx⟩ := h k; ⟨m, hm, hst m hx⟩
  · rintro (⟨k, h⟩ | h)
    · exact Or.inl ⟨k, fun m hm hx' => h m hm (hen m hx')⟩
    · exact Or.inr fun k => let ⟨m, hm, hx⟩ := h k; ⟨m, hm, hst m hx⟩

/-- **Handler substitution with fairness, for an IR model.** A fair behaviour under a driver
that simulates the IR's handler is matched, index by index, by a behaviour of the IR model that
is weakly fair for the labels in `wf` and strongly fair for those in `sf`, the fairness read on
the IR actions' steps. -/
theorem ir_fair_subst {V : Type} (E : Emitted L c fuel labels t₀) (S : Safe c fuel labels)
    (hh : HSim R h₁ (hd (L.den c fuel))) {I₁ : τ₁ → Prop} (hI : ∀ t₁, I₁ t₁ → R t₁ t₀)
    {v₁ : Val × τ₁ → V} {v₂ : Val × Val → V} {wf sf : Label → Prop} {Inv : Val × τ₁ → Prop}
    (hl : ∀ l, wf l ∨ sf l → l ∈ labels) (hv : ∀ w₁ w₂, World R w₁ w₂ → v₁ w₁ = v₂ w₂)
    (hr : ∀ l, wf l ∨ sf l →
      (EModel.ofIR L c fuel labels).Reflects R h₁ (hd (L.den c fuel)) v₁ v₂ Inv l)
    {b₁ : Behavior (Val × τ₁)} (hb : (EModel.ofIR L c fuel labels).Fair h₁ I₁ v₁ wf sf b₁)
    (hinv : ∀ k, Inv (b₁ k)) :
    ∃ e, IRBehavior c fuel labels e ∧
      (∀ l, wf l → WeakFair (Lentil.angle (fun s => v₂ (split L.cf s)) (IRStep c fuel l)) e) ∧
      (∀ l, sf l → StrongFair (Lentil.angle (fun s => v₂ (split L.cf s)) (IRStep c fuel l)) e) ∧
      ∀ k, (b₁ k).1 = plug L.cf (e k) P ∧ ∃ t, carrier L.cf (e k) = some t ∧ R (b₁ k).2 t := by
  obtain ⟨b₂, ⟨hb₂, hwf, hsf⟩, hW⟩ := EModel.fair_subst (I₂ := (· = t₀)) _ hh hl
    (fun t₁ h => ⟨t₀, rfl, hI t₁ h⟩) hv hr hb hinv
  obtain ⟨e, he, rfl⟩ := ir_of_ofIR_behaviour E S hb₂
  refine ⟨e, he, fun l h => (fair_of_ofIR E S v₂ (hl l (Or.inl h)) he).1 (hwf l h),
    fun l h => (fair_of_ofIR E S v₂ (hl l (Or.inr h)) he).2 (hsf l h), fun k => ?_⟩
  obtain ⟨t, ht⟩ := E.carrier_reach (he.reach k)
  have hk : World R (b₁ k) (split L.cf (e k)) := hW k
  exact ⟨hk.1, t, ht, by simpa [split, ht] using hk.2⟩

/-! ## Contracts -/

/-- **Contract soundness, for an IR action.** `sp` is a specification of the operations over
the handler's state that the IR's handler refines (`Prog.Refines`; for the specification
another handler defines, `Prog.Within`). A postcondition proved of the action against `sp`
(`Prog.wlp`) holds of the world of every successor of the IR action. -/
theorem ir_soundness (hc : c.prog = L.prog) (hp : OpsPair (L.den c fuel)) {l : Label}
    (hl : labelB L l = true) {s t₀ : Val} (hs : carrier L.cf s = some t₀)
    {sp : OpSpec OpE Val Err} (href : Prog.Refines (hd (L.den c fuel)) sp)
    {Q : Unit → Val × Val → Prop} {Er : Err → Val × Val → Prop}
    (hw : Prog.wlp (OpSpec.at (Lens.snd Val Val) sp) (inWorld Val (irAct L (L.den c fuel) l)) Q Er
      (split L.cf s)) :
    ∀ s', IRStep c fuel l s s' → Q () (split L.cf s') := by
  intro s' hst
  obtain ⟨⟨u, hrun⟩, -⟩ := ofIR_step_of_ir hc hp [] hl hs hst
  exact Prog.soundness (Handler.refines_at _ href) _ Q Er _ hw _ hrun

end Discipline
