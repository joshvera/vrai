import Composed.EffectSubst
import Composed.EffectHidden
import Composed.LeslieBridge

/-!
# Handler substitution for handlers that take steps of their own

`EffectSubst.lean` matches behaviours in lockstep, because there a handler owns no actions. This
file gives the handler hidden steps: a relation `H` on its state `τ` (retransmission,
asynchronous `fsync`) whose steps fall between the workload's actions and leave the workload's
state `ρ` unchanged. `M.hspec h I H` is the bound model with those steps, a Leslie `Spec` over the
world `ρ × τ`; its behaviours (`HBehavior`) are Leslie's `safety_stutter`, so a driver may also
idle. With no hidden steps they are the behaviours of `M.toSpec h I` (`hbehavior_none`,
`hfair_none`): the lockstep case is the case `H := fun _ _ => False`.

* `hidden_subst`, **safety up to stuttering**. If `h₁` simulates `h₂` on operations (`HSim`) and
  every hidden step of `h₁` is matched by zero or more hidden steps of `h₂` (`HiddenSim` of
  `EffectHidden.lean`), every behaviour of `M[h₁]` with `H₁` has a behaviour of `M[h₂]` with `H₂`
  whose workload states are the same up to stuttering (Leslie's `StutterExpands`, by
  `ObsSim.refines`). No condition on fairness, termination or enabledness.
  `hidden_obs_subst_safety`: stutter-invariant properties of the workload proved of the model
  hold of the driver. `hidden_subst_inside`: the same with hidden steps before every operation
  inside an action (`Handler.hid`, by `hsim_hid`).
* `Served`, **the fairness condition**: label `l` is not starved in a behaviour of the driver. If
  a predicate `Q` of the driver's worlds holds from some point on, a step of `l` that changes
  the view follows; hidden steps and other labels may come between. `SServed` is the strong
  form. With `Q` the enabledness of `⟨l⟩_v` they are `WF_v(l)` and `SF_v(l)` of the driver-bound
  behaviour (`served_enabled_iff`, `sserved_enabled_iff`).
* `hidden_served_subst`, **fair substitution**. With `HSim`, hidden steps matched by at most one
  hidden step of the model (`HiddenSim1`), fair labels among the model's, views that agree on
  related worlds, and `ReflectsInto` (where the model can take `l`, `Q l` holds of the related
  driver worlds), a behaviour of `M[h₁]` that serves its fair labels has a behaviour of `M[h₂]`
  with the same workload states up to stuttering that satisfies `WF_v(l)` and `SF_v(l)` (by
  `FairObsSim.refines`, over a fair schedule as in `fair_subst`). `hidden_fair_subst` is the
  instance with `Q` enabledness: the driver's own `WF`/`SF` of its labels plus `Reflects`, the
  hypotheses of `fair_subst`. The weakest instance is `Q := ModelCan` (the model can take `l`
  from a related world), which needs no reflection and follows from every other
  (`Served.modelCan`). `hidden_fair_subst_model` is the instance for a model without
  hidden steps, which lands in `M.Fair` of `M.toSpec`. `hidden_obs_subst` transfers
  stutter-invariant properties of the fair behaviours.
* Nothing is asked of the hidden steps themselves. They need not terminate
  (`hidden_fair_not_needs_terminates`), and no fairness of `H₁` is assumed. Termination of hidden
  steps (`HiddenTerminates`) is neither needed nor enough: for a behaviour that does not idle it
  gives infinitely many workload steps (`workload_of_terminates`), not a step of each fair label,
  and an idling driver starves the workload with no hidden step at all
  (`hidden_terminates_not_enough`).
* `hidden_fair_needs_served`: `Served` cannot be dropped. A driver that retransmits forever
  satisfies every other hypothesis, in a behaviour that never idles, and no fair behaviour of the
  model shows its workload states. `hidden_fair_needs_reflect`: fairness of the driver's labels
  does not give `Served` when a hidden step enables the label. A driver whose `go` waits for a
  hidden flush idles before the flush; its `WF(go)` holds because `go` is never enabled,
  `Reflects` fails, and no fair behaviour of the model matches.

Scope. Fairness is proved for `HiddenSim1` only: `FairObsSim` asks for enabledness at every model
state inside a matched segment, and a segment of several hidden steps of the model has states
related to no driver state. Hidden steps do not change `ρ`; a background step the workload
observes is an action of the model, not a hidden step. The match of fair behaviours is one way
(driver to model); the converse, and a lockstep match under hidden steps, are not claimed.
Failures and divergence are as in `EffectSubst.lean`: `HSim` matches good outcomes only.
-/

namespace Composed

open TypedTLA

namespace Leslie

/-- A one-step segment with the fairness obligations of `FairObsSim.step_seg`: the step is an
`A i` step for the indices in `P`, and enabledness at its start gives `Q i`. -/
theorem Seg.single_fair {τ O ι : Type} {next : action τ} {obs : τ → O} {A : ι → action τ}
    {P Q : ι → Prop} {a a' : τ} (hstep : next a a' ∨ a = a') (hA : ∀ i, P i → A i a a')
    (hQ : ∀ i, enabled (A i) a → Q i) :
    ∃ m g, Seg next obs a a' m g ∧ (∀ i, P i → ∃ j, j < m ∧ A i (g j) (g (j + 1))) ∧
      ∀ i j, j < m → enabled (A i) (g j) →
        Q i ∨ ∃ j', j ≤ j' ∧ j' < m ∧ A i (g j') (g (j' + 1)) := by
  refine ⟨1, _, Seg.single hstep, fun i hp => ⟨0, Nat.one_pos, by simpa using hA i hp⟩,
    fun i j hj hen => Or.inl (hQ i ?_)⟩
  have : j = 0 := by omega
  subst this
  simpa using hen

end Leslie

namespace EModel

variable {E : Type → Type} {ρ ε Lab τ τ₁ τ₂ : Type}

/-! ## The bound model with hidden steps -/

/-- A hidden step of the handler: `H` on the handler's part, the workload's part unchanged. -/
def hiddenStep (H : τ → τ → Prop) (w w' : ρ × τ) : Prop := w'.1 = w.1 ∧ H w.2 w'.2

/-- `M[h]` with hidden steps `H` of the handler, as a Leslie `Spec`: a step is a bound action of
the workload (`EModel.step`) or a hidden step. -/
def hspec (M : EModel E ρ ε Lab) (h : Handler E τ ε) (I : τ → Prop) (H : τ → τ → Prop) :
    Leslie.Spec (ρ × τ) where
  init w := M.init w.1 ∧ I w.2
  next w w' := (∃ l ∈ M.labels, M.step h l w w') ∨ hiddenStep H w w'

/-- A behaviour of `M[h]` with hidden steps `H`: Leslie's `safety_stutter`, so the driver may
also idle. -/
def HBehavior (M : EModel E ρ ε Lab) (h : Handler E τ ε) (I : τ → Prop) (H : τ → τ → Prop)
    (b : Behavior (ρ × τ)) : Prop :=
  (M.hspec h I H).safety_stutter b

theorem hbehavior_iff (M : EModel E ρ ε Lab) (h : Handler E τ ε) (I : τ → Prop)
    (H : τ → τ → Prop) (b : Behavior (ρ × τ)) :
    M.HBehavior h I H b ↔ (M.init (b 0).1 ∧ I (b 0).2) ∧
      ∀ k, ((∃ l ∈ M.labels, M.step h l (b k) (b (k + 1))) ∨ hiddenStep H (b k) (b (k + 1))) ∨
        b k = b (k + 1) :=
  and_congr Iff.rfl Leslie.always_action_iff

/-- A behaviour in which every step is a step (no idling) is a behaviour. -/
theorem hbehavior_of_safety {M : EModel E ρ ε Lab} {h : Handler E τ ε} {I : τ → Prop}
    {H : τ → τ → Prop} {b : Behavior (ρ × τ)} (hb : (M.hspec h I H).safety b) :
    M.HBehavior h I H b :=
  ⟨hb.1, Leslie.always_action_iff.2 fun k => Or.inl (Leslie.always_action_iff.1 hb.2 k)⟩

/-- **The lockstep case.** With no hidden steps, the behaviours are those of `M.toSpec h I`. -/
theorem hbehavior_none (M : EModel E ρ ε Lab) (h : Handler E τ ε) (I : τ → Prop)
    (b : Behavior (ρ × τ)) :
    M.HBehavior h I (fun _ _ => False) b ↔ (M.toSpec h I).IsBehavior b := by
  rw [hbehavior_iff]
  refine and_congr Iff.rfl (forall_congr' fun k => ?_)
  rw [toSpec_next]
  constructor
  · rintro ((h | ⟨-, h⟩) | h)
    · exact Or.inl h
    · exact h.elim
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm

/-- A behaviour of `M[h]` with hidden steps `H` that is weakly fair for the labels in `wf` and
strongly fair for those in `sf`. No fairness is asked of the hidden steps. -/
def HFair {V : Type} (M : EModel E ρ ε Lab) (h : Handler E τ ε) (I : τ → Prop)
    (H : τ → τ → Prop) (v : ρ × τ → V) (wf sf : Lab → Prop) (b : Behavior (ρ × τ)) : Prop :=
  M.HBehavior h I H b ∧ (∀ l, wf l → M.WF h v l b) ∧ ∀ l, sf l → M.SF h v l b

theorem hfair_none {V : Type} (M : EModel E ρ ε Lab) (h : Handler E τ ε) (I : τ → Prop)
    (v : ρ × τ → V) (wf sf : Lab → Prop) (b : Behavior (ρ × τ)) :
    M.HFair h I (fun _ _ => False) v wf sf b ↔ M.Fair h I v wf sf b :=
  and_congr (hbehavior_none M h I b) Iff.rfl

/-! ## Safety: substitution up to stuttering -/

/-- Hidden steps of the handler are internal steps of the bound model. -/
theorem star_of_reach (M : EModel E ρ ε Lab) (h : Handler E τ ε) (I : τ → Prop)
    {H : τ → τ → Prop} {r : ρ} {t t' : τ} (hr : Prog.Reach H t t') :
    Leslie.Star (Leslie.IStep (M.hspec h I H).next Prod.fst) (r, t) (r, t') := by
  induction hr with
  | refl _ => exact .refl
  | @step s t u h₁ _ ih =>
    have hs : hiddenStep H (r, s) (r, t) := ⟨rfl, h₁⟩
    exact .step (b := (r, t)) ⟨Or.inr hs, rfl⟩ ih

/-- **Handler substitution with hidden steps.** If `h₁` simulates `h₂` on operations and every
hidden step of `h₁` is matched by zero or more hidden steps of `h₂` (`HiddenSim`), every
behaviour of `M[h₁]` with hidden steps `H₁` has a behaviour of `M[h₂]` with hidden steps `H₂`
that shows the same workload states up to stuttering, related at the matched indices. -/
theorem hidden_subst {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {H₁ : τ₁ → τ₁ → Prop} {H₂ : τ₂ → τ₂ → Prop}
    (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂) (hH : Prog.HiddenSim R H₁ H₂)
    (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂) {b₁ : Behavior (ρ × τ₁)}
    (hb : M.HBehavior h₁ I₁ H₁ b₁) :
    ∃ b₂ : Behavior (ρ × τ₂), M.HBehavior h₂ I₂ H₂ b₂ ∧
      ∃ f, Leslie.StutterExpands f (fun n => (b₂ n).1) (fun k => (b₁ k).1) ∧
        ∀ k, Prog.World R (b₁ k) (b₂ (f k)) := by
  let sim : Leslie.ObsSim (ρ × τ₁) (ρ × τ₂) ρ :=
    { concrete := ⟨(M.hspec h₁ I₁ H₁).init, fun s s' => (M.hspec h₁ I₁ H₁).next s s' ∨ s = s', []⟩
      abstract := M.hspec h₂ I₂ H₂
      R := Prog.World R
      obs_c := Prod.fst
      obs_a := Prod.fst
      init_sim := fun s hs => by
        obtain ⟨t₂, hi, hr⟩ := hI _ hs.2
        exact ⟨(s.1, t₂), ⟨hs.1, hi⟩, rfl, hr⟩
      R_obs := fun _ _ h => h.1
      step_sim := fun s s' a hR hn => by
        rcases hn with (⟨l, hl, hs⟩ | hhid) | heq
        · obtain ⟨a', hs₂, hR'⟩ := step_sim M hh l hR hs
          exact ⟨a', Or.inr ⟨a, a', .refl, Or.inl ⟨l, hl, hs₂⟩, .refl⟩, hR'⟩
        · obtain ⟨t₂', hr, hR'⟩ := hH _ _ _ hR.2 hhid.2
          exact ⟨(a.1, t₂'), Or.inl (star_of_reach M h₂ I₂ hr), hhid.1.trans hR.1, hR'⟩
        · exact ⟨a, Or.inl .refl, heq ▸ hR⟩ }
  exact sim.refines b₁ hb

/-- Hidden steps inside actions too: with a gap before every operation (`Handler.hid`), for gaps
that simulate. -/
theorem hidden_subst_inside {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {H₁ G₁ : τ₁ → τ₁ → Prop} {H₂ G₂ : τ₂ → τ₂ → Prop}
    (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂) (hG : Prog.GapSim R G₁ G₂)
    (hH : Prog.HiddenSim R H₁ H₂) (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂)
    {b₁ : Behavior (ρ × τ₁)} (hb : M.HBehavior (Handler.hid G₁ h₁) I₁ H₁ b₁) :
    ∃ b₂ : Behavior (ρ × τ₂), M.HBehavior (Handler.hid G₂ h₂) I₂ H₂ b₂ ∧
      ∃ f, Leslie.StutterExpands f (fun n => (b₂ n).1) (fun k => (b₁ k).1) ∧
        ∀ k, Prog.World R (b₁ k) (b₂ (f k)) :=
  hidden_subst M (Prog.hsim_hid hh hG) hH hI hb

/-- **Stutter-invariant properties of the workload transfer**, with no side condition: what
holds of the workload states of every behaviour of the model holds of the driver's. -/
theorem hidden_obs_subst_safety {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {H₁ : τ₁ → τ₁ → Prop}
    {H₂ : τ₂ → τ₂ → Prop} (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂)
    (hH : Prog.HiddenSim R H₁ H₂) (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂)
    (φ : TemporalFormula ρ)
    (hφ : ∀ b₂, M.HBehavior h₂ I₂ H₂ b₂ → φ.toLentil (fun k => (b₂ k).1) 0)
    {b₁ : Behavior (ρ × τ₁)} (hb : M.HBehavior h₁ I₁ H₁ b₁) :
    φ.toLentil (fun k => (b₁ k).1) 0 := by
  obtain ⟨b₂, hb₂, f, hx, -⟩ := hidden_subst M hh hH hI hb
  exact (stutterExpands_formula hx φ).1 (hφ b₂ hb₂)

/-! ## Fairness -/

theorem enabled_angle {X V : Type} (v : X → V) (A : X → X → Prop) (s : X) :
    Enabled (Lentil.angle v A) s ↔ Leslie.enabled (Lentil.angle v A) s :=
  ⟨fun ⟨s', h, _⟩ => ⟨s', h⟩, fun ⟨s', h⟩ => ⟨s', h, fun e => h.2 (congrArg v e)⟩⟩

/-- **Non-starvation of label `l`**, relative to a predicate `Q` of the driver's worlds: if `Q`
holds from some point on, a step of `l` that changes `v` follows. Hidden steps and steps of other
labels may come between. With `Q` the enabledness of `⟨l⟩_v` it is `WF_v(l)`
(`served_enabled_iff`). -/
def Served {V : Type} (M : EModel E ρ ε Lab) (h : Handler E τ ε) (v : ρ × τ → V)
    (Q : ρ × τ → Prop) (l : Lab) (b : Behavior (ρ × τ)) : Prop :=
  Leslie.Progress Q (Lentil.angle v (M.step h l)) b

/-- The strong form: `Q` infinitely often forces a step of `l`. With `Q` the enabledness of
`⟨l⟩_v` it is `SF_v(l)` (`sserved_enabled_iff`). -/
def SServed {V : Type} (M : EModel E ρ ε Lab) (h : Handler E τ ε) (v : ρ × τ → V)
    (Q : ρ × τ → Prop) (l : Lab) (b : Behavior (ρ × τ)) : Prop :=
  Leslie.SProgress Q (Lentil.angle v (M.step h l)) b

theorem served_enabled_iff {V : Type} (M : EModel E ρ ε Lab) (h : Handler E τ ε)
    (v : ρ × τ → V) (l : Lab) (b : Behavior (ρ × τ)) :
    M.Served h v (Enabled (Lentil.angle v (M.step h l))) l b ↔ M.WF h v l b := by
  rw [WF, ← Composed.wf_iff, wf_iff_leslie]
  refine Iff.trans ?_ Leslie.wf_iff.symm
  exact forall_congr' fun n => imp_congr
    (forall_congr' fun m => enabled_angle v _ _) Iff.rfl

theorem sserved_enabled_iff {V : Type} (M : EModel E ρ ε Lab) (h : Handler E τ ε)
    (v : ρ × τ → V) (l : Lab) (b : Behavior (ρ × τ)) :
    M.SServed h v (Enabled (Lentil.angle v (M.step h l))) l b ↔ M.SF h v l b := by
  rw [SF, ← Composed.sf_iff, sf_iff_leslie]
  refine Iff.trans ?_ Leslie.sf_iff.symm
  exact forall_congr' fun n => imp_congr
    (forall_congr' fun m => exists_congr fun t => enabled_angle v _ _) Iff.rfl

/-- A weaker premise is served if a stronger one is. -/
theorem Served.mono {V : Type} {M : EModel E ρ ε Lab} {h : Handler E τ ε} {v : ρ × τ → V}
    {Q Q' : ρ × τ → Prop} {l : Lab} {b : Behavior (ρ × τ)} (hq : ∀ k, Q' (b k) → Q (b k))
    (hs : M.Served h v Q l b) : M.Served h v Q' l b :=
  fun n h => hs n fun m => hq _ (h m)

theorem SServed.mono {V : Type} {M : EModel E ρ ε Lab} {h : Handler E τ ε} {v : ρ × τ → V}
    {Q Q' : ρ × τ → Prop} {l : Lab} {b : Behavior (ρ × τ)} (hq : ∀ k, Q' (b k) → Q (b k))
    (hs : M.SServed h v Q l b) : M.SServed h v Q' l b :=
  fun n h => hs n fun m => (h m).imp fun _ => hq _

/-- Wherever `M[h₂]` can take `l` (changing `v₂`), `Q` holds of the related worlds of `M[h₁]`.
`Reflects` is the case where `Q` is enabledness of `l` in `M[h₁]` on an invariant
(`reflectsInto_of_reflects`). -/
def ReflectsInto {V : Type} (M : EModel E ρ ε Lab) (R : τ₁ → τ₂ → Prop) (h₂ : Handler E τ₂ ε)
    (v₂ : ρ × τ₂ → V) (Q : ρ × τ₁ → Prop) (l : Lab) : Prop :=
  ∀ w₁ w₂, Prog.World R w₁ w₂ → Enabled (Lentil.angle v₂ (M.step h₂ l)) w₂ → Q w₁

theorem reflectsInto_of_reflects {V : Type} {M : EModel E ρ ε Lab} {R : τ₁ → τ₂ → Prop}
    {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε} {v₁ : ρ × τ₁ → V} {v₂ : ρ × τ₂ → V}
    {Inv : ρ × τ₁ → Prop} {l : Lab} (hr : M.Reflects R h₁ h₂ v₁ v₂ Inv l) :
    M.ReflectsInto R h₂ v₂ (fun w => Inv w → Enabled (Lentil.angle v₁ (M.step h₁ l)) w) l :=
  fun w₁ w₂ hR hen hi => hr w₁ w₂ hi hR hen

/-- The model can take `l` from some world related to `w₁`: the weakest predicate that the
model's enabledness reflects into. -/
def ModelCan {V : Type} (M : EModel E ρ ε Lab) (R : τ₁ → τ₂ → Prop) (h₂ : Handler E τ₂ ε)
    (v₂ : ρ × τ₂ → V) (l : Lab) (w₁ : ρ × τ₁) : Prop :=
  ∃ w₂, Prog.World R w₁ w₂ ∧ Enabled (Lentil.angle v₂ (M.step h₂ l)) w₂

theorem reflectsInto_modelCan {V : Type} (M : EModel E ρ ε Lab) (R : τ₁ → τ₂ → Prop)
    (h₂ : Handler E τ₂ ε) (v₂ : ρ × τ₂ → V) (l : Lab) :
    M.ReflectsInto R h₂ v₂ (M.ModelCan R h₂ v₂ l) l :=
  fun _ w₂ hR hen => ⟨w₂, hR, hen⟩

/-- **The weakest non-starvation condition of the family**: `Served` relative to any reflected
`Q` gives `Served` relative to `ModelCan`, which needs no reflection. It reads: a label the model
could take from now on is taken. -/
theorem Served.modelCan {V : Type} {M : EModel E ρ ε Lab} {R : τ₁ → τ₂ → Prop}
    {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε} {v₁ : ρ × τ₁ → V} {v₂ : ρ × τ₂ → V}
    {Q : ρ × τ₁ → Prop} {l : Lab} {b : Behavior (ρ × τ₁)} (hr : M.ReflectsInto R h₂ v₂ Q l)
    (hs : M.Served h₁ v₁ Q l b) : M.Served h₁ v₁ (M.ModelCan R h₂ v₂ l) l b :=
  hs.mono fun _ ⟨w₂, hR, hen⟩ => hr _ w₂ hR hen

theorem SServed.modelCan {V : Type} {M : EModel E ρ ε Lab} {R : τ₁ → τ₂ → Prop}
    {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε} {v₁ : ρ × τ₁ → V} {v₂ : ρ × τ₂ → V}
    {Q : ρ × τ₁ → Prop} {l : Lab} {b : Behavior (ρ × τ₁)} (hr : M.ReflectsInto R h₂ v₂ Q l)
    (hs : M.SServed h₁ v₁ Q l b) : M.SServed h₁ v₁ (M.ModelCan R h₂ v₂ l) l b :=
  hs.mono fun _ ⟨w₂, hR, hen⟩ => hr _ w₂ hR hen

/-- **Fair substitution with hidden steps, from non-starvation.** Let `h₁` simulate `h₂` on
operations and each hidden step of `h₁` be matched by at most one of `h₂` (`HiddenSim1`). If a
behaviour of `M[h₁]` serves the labels in `wf` (`Served`) and `sf` (`SServed`) relative to
predicates `Q l` that the model's enabledness reflects into (`ReflectsInto`), some behaviour of
`M[h₂]` with the same workload states up to stuttering is weakly fair for `wf` and strongly
fair for `sf`. Nothing is asked of the hidden steps of `h₁`: they may be enabled forever, run
forever, and enable or disable labels. -/
theorem hidden_served_subst {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {H₁ : τ₁ → τ₁ → Prop}
    {H₂ : τ₂ → τ₂ → Prop} {v₁ : ρ × τ₁ → V} {v₂ : ρ × τ₂ → V} {wf sf : Lab → Prop}
    {Q : Lab → ρ × τ₁ → Prop} (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂)
    (hH : Prog.HiddenSim1 R H₁ H₂) (hl : ∀ l, wf l ∨ sf l → l ∈ M.labels)
    (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂)
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂)
    (hr : ∀ l, wf l ∨ sf l → M.ReflectsInto R h₂ v₂ (Q l) l)
    {b₁ : Behavior (ρ × τ₁)} (hb : M.HBehavior h₁ I₁ H₁ b₁)
    (hwf : ∀ l, wf l → M.Served h₁ v₁ (Q l) l b₁)
    (hsf : ∀ l, sf l → M.SServed h₁ v₁ (Q l) l b₁) :
    ∃ b₂ : Behavior (ρ × τ₂), M.HFair h₂ I₂ H₂ v₂ wf sf b₂ ∧
      ∃ f, Leslie.StutterExpands f (fun n => (b₂ n).1) (fun k => (b₁ k).1) ∧
        ∀ k, Prog.World R (b₁ k) (b₂ (f k)) := by
  obtain ⟨hb0, hbn⟩ := (hbehavior_iff M h₁ I₁ H₁ b₁).1 hb
  -- One scheduled label per step, so that one matched behaviour serves every label.
  obtain ⟨pick, hp, hfair⟩ := fair_sched M.labels
    (fun l k => Lentil.angle v₁ (M.step h₁ l) (b₁ k) (b₁ (k + 1)))
  let sim : Leslie.FairObsSim ((ρ × τ₁) × Option Lab) (ρ × τ₂) ρ {l : Lab // wf l ∨ sf l} :=
    { concrete := ⟨fun s => (M.hspec h₁ I₁ H₁).init s.1, fun s s' =>
        (∀ l, s.2 = some l → l ∈ M.labels ∧ Lentil.angle v₁ (M.step h₁ l) s.1 s'.1) ∧
          (s.2 = none → (M.hspec h₁ I₁ H₁).next s.1 s'.1 ∨ s.1 = s'.1), []⟩
      abstract := M.hspec h₂ I₂ H₂
      R := fun s a => Prog.World R s.1 a
      obs_c := fun s => s.1.1
      obs_a := Prod.fst
      C := fun i s _ => s.2 = some i.1
      A := fun i => Lentil.angle v₂ (M.step h₂ i.1)
      Q := fun i s => Q i.1 s.1
      init_sim := fun s hs => by
        obtain ⟨t₂, hi, hr⟩ := hI _ hs.2
        exact ⟨(s.1.1, t₂), ⟨hs.1, hi⟩, rfl, hr⟩
      R_obs := fun _ _ h => h.1
      wf_reflect := fun i s a hR hen => hr i.1 i.2 _ _ hR ((enabled_angle _ _ _).2 hen)
      step_seg := fun s s' a hR hn => by
        have hQ : ∀ i : {l : Lab // wf l ∨ sf l},
            Leslie.enabled (Lentil.angle v₂ (M.step h₂ i.1)) a → Q i.1 s.1 :=
          fun i hen => hr i.1 i.2 _ _ hR ((enabled_angle _ _ _).2 hen)
        cases hpk : s.2 with
        | some l =>
          obtain ⟨hlm, hs, hne⟩ := hn.1 l hpk
          obtain ⟨a', hs₂, hR'⟩ := step_sim M hh l hR hs
          obtain ⟨m, g, hseg, h1, h2⟩ := Leslie.Seg.single_fair (obs := Prod.fst)
            (next := (M.hspec h₂ I₂ H₂).next)
            (P := fun i : {l : Lab // wf l ∨ sf l} => some l = some i.1)
            (Or.inl (Or.inl ⟨l, hlm, hs₂⟩)) (fun i hi => by
              cases hi
              refine ⟨hs₂, ?_⟩
              rw [← hv _ _ hR', ← hv _ _ hR]
              exact hne) hQ
          exact ⟨a', m, g, hR', hseg, h1, h2⟩
        | none =>
          have noC : ∀ {a' : ρ × τ₂} (i : {l : Lab // wf l ∨ sf l}),
              (none : Option Lab) = some i.1 → Lentil.angle v₂ (M.step h₂ i.1) a a' :=
            fun _ h => nomatch h
          rcases hn.2 hpk with (⟨l, hlm, hs⟩ | hhid) | heq
          · obtain ⟨a', hs₂, hR'⟩ := step_sim M hh l hR hs
            obtain ⟨m, g, hseg, h1, h2⟩ := Leslie.Seg.single_fair (obs := Prod.fst)
              (next := (M.hspec h₂ I₂ H₂).next) (a' := a')
              (Or.inl (Or.inl ⟨l, hlm, hs₂⟩)) noC hQ
            exact ⟨a', m, g, hR', hseg, h1, h2⟩
          · obtain ⟨t₂', hs₂, hR'⟩ := hH _ _ _ hR.2 hhid.2
            have hstep : (M.hspec h₂ I₂ H₂).next a (a.1, t₂') ∨ a = (a.1, t₂') := by
              rcases hs₂ with hs₂ | rfl
              · exact Or.inl (Or.inr ⟨rfl, hs₂⟩)
              · exact Or.inr rfl
            obtain ⟨m, g, hseg, h1, h2⟩ := Leslie.Seg.single_fair (obs := Prod.fst)
              hstep noC hQ
            exact ⟨(a.1, t₂'), m, g, ⟨hhid.1.trans hR.1, hR'⟩, hseg, h1, h2⟩
          · obtain ⟨m, g, hseg, h1, h2⟩ := Leslie.Seg.single_fair (obs := Prod.fst)
              (next := (M.hspec h₂ I₂ H₂).next) (Or.inr rfl) noC hQ
            exact ⟨a, m, g, heq ▸ hR, hseg, h1, h2⟩ }
  have he : sim.concrete.safety (fun k => (b₁ k, pick k)) :=
    ⟨hb0, Leslie.always_action_iff.2 fun k => ⟨fun l hpk => hp k l hpk, fun _ => hbn k⟩⟩
  obtain ⟨b₂, hs₂, f, hx, hR, hw, hs⟩ := sim.refines _ he
  -- A label taken visibly infinitely often is scheduled infinitely often.
  have hsched : ∀ l n, l ∈ M.labels →
      (∀ k, ∃ m, m ≥ k ∧ Lentil.angle v₁ (M.step h₁ l) (b₁ m) (b₁ (m + 1))) →
      ∃ t, pick (n + t) = some l := by
    intro l n hlm hinf
    obtain ⟨m, hm, hpm⟩ := hfair l hlm hinf n
    exact ⟨m - n, by rw [Nat.add_sub_of_le hm]; exact hpm⟩
  refine ⟨b₂, ⟨hs₂, fun l hwl => ?_, fun l hsl => ?_⟩, f, hx, hR⟩
  · refine (Composed.wf_iff v₂ _ b₂).1 ((wf_iff_leslie v₂ _ b₂).2
      (hw ⟨l, Or.inl hwl⟩ fun n hq => hsched l n (hl l (Or.inl hwl)) fun k => ?_))
    obtain ⟨t, ht⟩ := hwf l hwl (n + k) fun m => by rw [Nat.add_assoc]; exact hq (k + m)
    exact ⟨n + k + t, by omega, ht⟩
  · refine (Composed.sf_iff v₂ _ b₂).1 ((sf_iff_leslie v₂ _ b₂).2
      (hs ⟨l, Or.inr hsl⟩ fun n hq => hsched l n (hl l (Or.inr hsl)) fun k => ?_))
    obtain ⟨t, ht⟩ := hsf l hsl (n + k) fun m => by
      obtain ⟨t, ht⟩ := hq (k + m)
      exact ⟨t, by rw [show n + k + (m + t) = n + (k + m + t) by omega]; exact ht⟩
    exact ⟨n + k + t, by omega, ht⟩

/-- **Fair substitution with hidden steps.** The hypotheses of `fair_subst`, with hidden steps on
both sides: the driver-bound behaviour is weakly (strongly) fair for its labels, and enabledness
is reflected on an invariant, at every world the driver passes through, between hidden steps
too. -/
theorem hidden_fair_subst {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {H₁ : τ₁ → τ₁ → Prop}
    {H₂ : τ₂ → τ₂ → Prop} {v₁ : ρ × τ₁ → V} {v₂ : ρ × τ₂ → V} {wf sf : Lab → Prop}
    {Inv : ρ × τ₁ → Prop} (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂)
    (hH : Prog.HiddenSim1 R H₁ H₂) (hl : ∀ l, wf l ∨ sf l → l ∈ M.labels)
    (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂)
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂)
    (hr : ∀ l, wf l ∨ sf l → M.Reflects R h₁ h₂ v₁ v₂ Inv l)
    {b₁ : Behavior (ρ × τ₁)} (hb : M.HFair h₁ I₁ H₁ v₁ wf sf b₁) (hinv : ∀ k, Inv (b₁ k)) :
    ∃ b₂ : Behavior (ρ × τ₂), M.HFair h₂ I₂ H₂ v₂ wf sf b₂ ∧
      ∃ f, Leslie.StutterExpands f (fun n => (b₂ n).1) (fun k => (b₁ k).1) ∧
        ∀ k, Prog.World R (b₁ k) (b₂ (f k)) :=
  hidden_served_subst (Q := fun l w => Inv w → Enabled (Lentil.angle v₁ (M.step h₁ l)) w)
    M hh hH hl hI hv (fun l h => reflectsInto_of_reflects (hr l h)) hb.1
    (fun l h => ((served_enabled_iff M h₁ v₁ l b₁).2 (hb.2.1 l h)).mono fun k hq => hq (hinv k))
    (fun l h => ((sserved_enabled_iff M h₁ v₁ l b₁).2 (hb.2.2 l h)).mono fun k hq => hq (hinv k))

/-- Hidden steps that keep the relation to the same model state are matched by no step. -/
theorem hiddenSim1_none {R : τ₁ → τ₂ → Prop} {H₁ : τ₁ → τ₁ → Prop}
    (hH : ∀ t₁ t₁' t₂, R t₁ t₂ → H₁ t₁ t₁' → R t₁' t₂) :
    Prog.HiddenSim1 R H₁ (fun _ _ => False) :=
  fun _ _ t₂ hR h => ⟨t₂, Or.inr rfl, hH _ _ _ hR h⟩

/-- **A driver with hidden steps against a model without.** The matched behaviour is a fair
behaviour of `M.toSpec h₂ I₂`, the bound model of `EffectSubst.lean`. -/
theorem hidden_fair_subst_model {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {H₁ : τ₁ → τ₁ → Prop}
    {v₁ : ρ × τ₁ → V} {v₂ : ρ × τ₂ → V} {wf sf : Lab → Prop}
    {Inv : ρ × τ₁ → Prop} (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂)
    (hH : ∀ t₁ t₁' t₂, R t₁ t₂ → H₁ t₁ t₁' → R t₁' t₂)
    (hl : ∀ l, wf l ∨ sf l → l ∈ M.labels) (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂)
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂)
    (hr : ∀ l, wf l ∨ sf l → M.Reflects R h₁ h₂ v₁ v₂ Inv l)
    {b₁ : Behavior (ρ × τ₁)} (hb : M.HFair h₁ I₁ H₁ v₁ wf sf b₁) (hinv : ∀ k, Inv (b₁ k)) :
    ∃ b₂ : Behavior (ρ × τ₂), M.Fair h₂ I₂ v₂ wf sf b₂ ∧
      ∃ f, Leslie.StutterExpands f (fun n => (b₂ n).1) (fun k => (b₁ k).1) ∧
        ∀ k, Prog.World R (b₁ k) (b₂ (f k)) := by
  obtain ⟨b₂, hb₂, h⟩ := hidden_fair_subst M hh (hiddenSim1_none hH) hl hI hv hr hb hinv
  exact ⟨b₂, (hfair_none M h₂ I₂ v₂ wf sf b₂).1 hb₂, h⟩

/-- **Stutter-invariant properties of the fair behaviours transfer**: what holds of the workload
states of every fair behaviour of the model holds of the driver's. -/
theorem hidden_obs_subst {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {H₁ : τ₁ → τ₁ → Prop}
    {H₂ : τ₂ → τ₂ → Prop} {v₁ : ρ × τ₁ → V} {v₂ : ρ × τ₂ → V} {wf sf : Lab → Prop}
    {Inv : ρ × τ₁ → Prop} (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂)
    (hH : Prog.HiddenSim1 R H₁ H₂) (hl : ∀ l, wf l ∨ sf l → l ∈ M.labels)
    (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂)
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂)
    (hr : ∀ l, wf l ∨ sf l → M.Reflects R h₁ h₂ v₁ v₂ Inv l) (φ : TemporalFormula ρ)
    (hφ : ∀ b₂, M.HFair h₂ I₂ H₂ v₂ wf sf b₂ → φ.toLentil (fun k => (b₂ k).1) 0)
    {b₁ : Behavior (ρ × τ₁)} (hb : M.HFair h₁ I₁ H₁ v₁ wf sf b₁) (hinv : ∀ k, Inv (b₁ k)) :
    φ.toLentil (fun k => (b₁ k).1) 0 := by
  obtain ⟨b₂, hb₂, f, hx, -⟩ := hidden_fair_subst M hh hH hl hI hv hr hb hinv
  exact (stutterExpands_formula hx φ).1 (hφ b₂ hb₂)

/-! ## Termination of hidden steps is a different condition -/

/-- No infinite run of hidden steps. -/
def HiddenTerminates (H : τ → τ → Prop) : Prop := ¬ ∃ c : Nat → τ, ∀ n, H (c n) (c (n + 1))

/-- If hidden steps terminate, a behaviour that never idles takes workload steps infinitely
often. Which label is not said: this is fairness of the workload's `Next` as a whole, and it is
`Served` for one label only when the model has one label. -/
theorem workload_of_terminates {M : EModel E ρ ε Lab} {h : Handler E τ ε} {I : τ → Prop}
    {H : τ → τ → Prop} {b : Behavior (ρ × τ)} (hT : HiddenTerminates H)
    (hb : (M.hspec h I H).safety b) :
    ∀ n, ∃ m, m ≥ n ∧ ∃ l ∈ M.labels, M.step h l (b m) (b (m + 1)) := by
  intro n
  apply Classical.byContradiction
  intro hno
  refine hT ⟨fun k => (b (n + k)).2, fun k => ?_⟩
  rcases Leslie.always_action_iff.1 hb.2 (n + k) with hl | hh
  · exact absurd ⟨n + k, Nat.le_add_right _ _, hl⟩ hno
  · exact hh.2

/-! ## The conditions are needed -/

/-- `goModel`'s step under a handler whose `go` always succeeds and keeps its state. -/
theorem goModel_step_pure {τ : Type} {h : Handler Go τ Empty} (hgo : h Unit .go = Act.pure ())
    (w w' : Bool × τ) : goModel.step h () w w' ↔ w' = (true, w.2) := by
  simp only [step, bound, goModel, Prog.inWorld, Prog.lift, Prog.handle, Handler.at, hgo,
    Act.toTransition, Act.run_bind, Act.run_zoom, Act.run_pure, Act.run_set]
  constructor
  · rintro ⟨_, ⟨_, _, ⟨o, rfl, he⟩, ⟨o', rfl, he'⟩⟩ | ⟨_, _, ⟨o, rfl, he⟩, _⟩⟩
    · simp only [Out.mapState, Out.ok.injEq, Lens.snd, Lens.fst] at he he'
      rw [he'.2, he.2]
    · simp [Out.mapState] at he
  · rintro rfl
    exact ⟨(), Or.inl ⟨(), w, ⟨.ok () w.2, rfl, by cases w; rfl⟩, ⟨.ok () true, rfl, rfl⟩⟩⟩

/-- Every handler simulates `goOk` through the full relation: `go` has one result. -/
theorem hsim_goOk {τ : Type} (h : Handler Go τ Empty) : Prog.HSim (fun _ _ => True) h goOk := by
  intro β c s₁ s₂ b s₁' _ _
  cases c
  exact ⟨(), Act.run_pure.2 rfl, trivial⟩

/-- A driver whose flag stays `false` is matched by no fair behaviour of the model: under
`goOk` every fair behaviour sets the flag (`fair_subst_needs_reflect`). -/
theorem go_no_fair_match {τ : Type} {b₁ : Behavior (Bool × τ)} (hf : ∀ k, (b₁ k).1 = false) :
    ¬ ∃ b₂ f, goModel.HFair goOk (fun _ => True) (fun _ _ => False) Prod.fst (fun _ => True)
        (fun _ => False) b₂ ∧
      Leslie.StutterExpands f (fun n => (b₂ n).1) (fun k => (b₁ k).1) := by
  rintro ⟨b₂, f, hb₂, hx⟩
  obtain ⟨k, hk⟩ := fair_subst_needs_reflect.2.2 b₂ ((hfair_none _ _ _ _ _ _ b₂).1 hb₂)
  obtain ⟨g, -, hg⟩ := hx.stutterRefines
  have := hg k
  simp only [hf, hk] at this
  cases this

/-- A driver of `go` that counts its retransmissions; `go` always succeeds. -/
def goRetx : Handler Go Nat Empty := fun _ c => match c with | .go => Act.pure ()

/-- The hidden step: one more retransmission. It is always enabled. -/
def retx (n n' : Nat) : Prop := n' = n + 1

/-- **`hidden_fair_subst` needs the driver's fairness (`Served`).** The driver retransmits
forever: every step of its behaviour is a hidden step, so it never idles. It simulates the model
on operations, its hidden steps are matched by none, and enabledness is reflected. `go` is
enabled throughout and never taken, and no fair behaviour of the model shows the driver's
workload states, even up to stuttering. -/
theorem hidden_fair_needs_served :
    Prog.HSim (fun _ _ => True) goRetx goOk ∧
    Prog.HiddenSim1 (fun _ _ => True) retx (fun _ _ : Unit => False) ∧
    goModel.Reflects (fun _ _ => True) goRetx goOk Prod.fst Prod.fst (fun _ => True) () ∧
    (goModel.hspec goRetx (fun _ => True) retx).safety (fun k => (false, k)) ∧
    (∀ k, Enabled (Lentil.angle Prod.fst (goModel.step goRetx ())) (false, k)) ∧
    ¬ ∃ b₂ f, goModel.HFair goOk (fun _ => True) (fun _ _ => False) Prod.fst (fun _ => True)
        (fun _ => False) b₂ ∧
      Leslie.StutterExpands f (fun n => (b₂ n).1) (fun k => ((false, k) : Bool × Nat).1) := by
  have hen : ∀ w : Bool × Nat, w.1 = false →
      Enabled (Lentil.angle Prod.fst (goModel.step goRetx ())) w := fun w hw =>
    ⟨(true, w.2), ⟨(goModel_step_pure rfl _ _).2 rfl, by simp [hw]⟩,
      fun h => by have := congrArg Prod.fst h; simp [hw] at this⟩
  refine ⟨hsim_goOk _, hiddenSim1_none fun _ _ _ _ _ => trivial, ?_,
    ⟨⟨rfl, trivial⟩, Leslie.always_action_iff.2 fun k => Or.inr ⟨rfl, rfl⟩⟩,
    fun k => hen _ rfl, go_no_fair_match fun _ => rfl⟩
  rintro w₁ w₂ - hR ⟨w₂', ⟨hs, hne⟩, -⟩
  refine hen w₁ ?_
  rw [(goModel_step_ok _ _).1 hs] at hne
  rw [hR.1]
  cases h : w₂.1
  · rfl
  · exact absurd h.symm hne

/-- **Termination of hidden steps is not enough.** With no hidden step at all, a driver that
idles is a behaviour, and the workload is starved in it. -/
theorem hidden_terminates_not_enough :
    HiddenTerminates (fun _ _ : Nat => False) ∧
    Prog.HSim (fun _ _ => True) goRetx goOk ∧
    goModel.HBehavior goRetx (fun _ => True) (fun _ _ => False) (fun _ => (false, 0)) ∧
    ¬ ∃ b₂ f, goModel.HFair goOk (fun _ => True) (fun _ _ => False) Prod.fst (fun _ => True)
        (fun _ => False) b₂ ∧
      Leslie.StutterExpands f (fun n => (b₂ n).1) (fun _ => ((false, 0) : Bool × Nat).1) :=
  ⟨fun ⟨_, h⟩ => h 0, hsim_goOk _,
    ⟨⟨rfl, trivial⟩, Leslie.always_action_iff.2 fun _ => Or.inr rfl⟩, go_no_fair_match fun _ => rfl⟩

/-- `go` once, then retransmissions forever. -/
def goThenRetx : Behavior (Bool × Nat)
  | 0 => (false, 0)
  | k + 1 => (true, k)

/-- **Termination of hidden steps is not needed.** The hidden step never terminates, and the
behaviour that takes `go` and then retransmits forever is fair: after `go` the label is
disabled. -/
theorem hidden_fair_not_needs_terminates :
    ¬ HiddenTerminates retx ∧
    goModel.HFair goRetx (fun _ => True) retx Prod.fst (fun _ => True) (fun _ => False)
      goThenRetx := by
  refine ⟨fun h => h ⟨id, fun _ => rfl⟩, hbehavior_of_safety ⟨⟨rfl, trivial⟩,
    Leslie.always_action_iff.2 fun k => ?_⟩, fun _ _ => Or.inl fun k => ⟨k + 1, by omega, ?_⟩,
    fun _ h => h.elim⟩
  · cases k with
    | zero => exact Or.inl ⟨(), List.mem_singleton.2 rfl, (goModel_step_pure rfl _ _).2 rfl⟩
    | succ k => exact Or.inr ⟨rfl, rfl⟩
  · rintro ⟨w', ⟨hs, hne⟩, -⟩
    rw [(goModel_step_pure rfl _ _).1 hs] at hne
    exact hne rfl

/-- A driver whose `go` waits for a flush: it is blocked until the flag is set. -/
def goFlush : Handler Go Bool Empty := fun _ c =>
  match c with | .go => Act.bind Act.get fun f => Act.assume (f = true)

/-- The hidden step: the flush. -/
def flush (f f' : Bool) : Prop := f = false ∧ f' = true

theorem goModel_step_flush (r : Bool) (w' : Bool × Bool) :
    ¬ goModel.step goFlush () (r, false) w' := by
  simp [step, bound, goModel, Prog.inWorld, Prog.lift, Prog.handle, Handler.at, goFlush,
    Act.toTransition, Act.run_bind, Act.run_zoom, Act.run_assume, Act.run_get, Lens.snd]

/-- **Fairness of the driver's labels is not `Served` when a hidden step enables the label.**
The driver idles before its flush. Its `WF(go)` holds, because `go` is never enabled; the model
can take `go` throughout, so `Reflects` fails, and no fair behaviour of the model matches. What
is missing is progress of the flush: `Served` relative to the model's enabledness. -/
theorem hidden_fair_needs_reflect :
    Prog.HSim (fun _ _ => True) goFlush goOk ∧
    Prog.HiddenSim1 (fun _ _ => True) flush (fun _ _ : Unit => False) ∧
    goModel.HFair goFlush (fun _ => True) flush Prod.fst (fun _ => True) (fun _ => False)
      (fun _ => (false, false)) ∧
    ¬ goModel.Reflects (fun _ _ => True) goFlush goOk Prod.fst Prod.fst (fun _ => True) () ∧
    ¬ ∃ b₂ f, goModel.HFair goOk (fun _ => True) (fun _ _ => False) Prod.fst (fun _ => True)
        (fun _ => False) b₂ ∧
      Leslie.StutterExpands f (fun n => (b₂ n).1) (fun _ => ((false, false) : Bool × Bool).1) := by
  have hdis : ¬ Enabled (Lentil.angle Prod.fst (goModel.step goFlush ())) (false, false) :=
    fun ⟨_, ⟨hs, _⟩, _⟩ => goModel_step_flush _ _ hs
  refine ⟨hsim_goOk _, hiddenSim1_none fun _ _ _ _ _ => trivial,
    ⟨⟨⟨rfl, trivial⟩, Leslie.always_action_iff.2 fun _ => Or.inr rfl⟩,
      fun _ _ => Or.inl fun k => ⟨k, Nat.le_refl _, hdis⟩, fun _ h => h.elim⟩,
    fun hr => hdis (hr (false, false) (false, ()) trivial ⟨rfl, trivial⟩ ?_),
    go_no_fair_match fun _ => rfl⟩
  exact ⟨(true, ()), ⟨(goModel_step_ok _ _).2 rfl, by simp⟩,
    fun h => by have := congrArg Prod.fst h; simp at this⟩

end EModel

end Composed
