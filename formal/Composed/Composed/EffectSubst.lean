import Composed.EffectReplay
import Composed.LentilTLA
import Composed.Leslie.Sim
import Composed.TypedTLA

/-!
# Handler substitution and conservativity at the level of behaviours

`Effects.lean` and `EffectLift.lean` compare handlers one step at a time (`runL_sim`,
`hsim_world`). This file lifts the comparison to behaviours under Typed TLA's temporal layer.

A model with effects (`EModel`) is a workload over its own state `ρ`: initial states and a
labelled family of actions that perform operations of `E`. Binding its interface to a handler
`h` over a state `τ` gives `M.toSpec h I`, an ordinary `Spec` over the world `ρ × τ` whose
actions are the handled programs, with `I` the handler's initial states.

* `behaviour_subst`, **handler substitution**: if `h₁` simulates `h₂` on good outcomes through
  `R` (`HSim R h₁ h₂`) and `R` relates initial handler states, every behaviour of `M[h₁]` has a
  behaviour of `M[h₂]` related to it at every index. The workload part is equal index by
  index, so the observed behaviours are equal; no stuttering is added, because an operation
  runs inside one atomic action.
* `fair_subst`: the same with fairness. `WF_v(l)` and `SF_v(l)` of `M[h₁]` give those of
  `M[h₂]` for views that agree on related worlds, under two side conditions: `R` is
  right-unique (a refinement mapping, so one matched behaviour serves every label at once), and
  enabledness is reflected (where `M[h₂]` can take `l`, `M[h₁]` can). `reflect_of_hsim`
  derives the second from a simulation the other way (the driver covers the model);
  `fair_subst_needs_reflect` shows it cannot be dropped.
* `obs_subst`: so every property of the observations proved of the fair behaviours of
  `M[h₂]` (the model) holds of those of `M[h₁]` (the driver). `obs_eq` is the bisimulation
  form: the observed behaviours are equal.
* `toSpec_isBehavior`, **conservativity**: the bound model is an effect-free `Spec`, and its
  behaviours are exactly the behaviours whose steps are logged lines (`RunL`) of the model's
  actions. `handle_inline`: binding is syntactic substitution, `op c ↦ h c`, into a program with
  no operations; `closed_handle` says such a program means the same under every handler.
  `ttla_step`: a Typed TLA spec read as a model with no interfaces has Typed TLA's successor
  relation (`evalAction`) under every handler, with the handler's state frozen.
-/

namespace Composed

open TypedTLA

/-! ## Models with effects -/

/-- A model with effects: a workload over `ρ`, its initial states and its labelled actions. -/
structure EModel (E : Type → Type) (ρ ε Lab : Type) where
  init : ρ → Prop
  labels : List Lab
  acts : Lab → Prog E ρ ε Unit

namespace EModel

variable {E : Type → Type} {ρ ε Lab τ τ₁ τ₂ : Type}

/-- Action `l` with the interface bound to `h`: the workload in the world, the handler on its
own part. -/
def bound (M : EModel E ρ ε Lab) (h : Handler E τ ε) (l : Lab) : Act (ρ × τ) ε Unit :=
  Prog.handle (Handler.at (Lens.snd ρ τ) h) (Prog.inWorld τ (M.acts l))

/-- The transition relation of the bound action `l`. -/
def step (M : EModel E ρ ε Lab) (h : Handler E τ ε) (l : Lab) : ρ × τ → ρ × τ → Prop :=
  (M.bound h l).toTransition

/-- `M[h]`: the model with its interface bound to `h`, from handler states `I`. An ordinary
`Spec`, with no operations left. -/
def toSpec (M : EModel E ρ ε Lab) (h : Handler E τ ε) (I : τ → Prop) : Spec (ρ × τ) ε where
  init w := M.init w.1 ∧ I w.2
  actions := M.labels.map (M.bound h)

theorem toSpec_next (M : EModel E ρ ε Lab) (h : Handler E τ ε) (I : τ → Prop) (w w' : ρ × τ) :
    (M.toSpec h I).next w w' ↔ ∃ l ∈ M.labels, M.step h l w w' := by
  simp only [Spec.next, toSpec, List.mem_map]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, ht⟩; exact ⟨l, hl, ht⟩
  · rintro ⟨l, hl, ht⟩; exact ⟨_, ⟨l, hl, rfl⟩, ht⟩

/-- `WF_v(l)` of a behaviour of `M[h]`, in Typed TLA's `WeakFair` of `⟨step l⟩_v`. -/
def WF {V : Type} (M : EModel E ρ ε Lab) (h : Handler E τ ε) (v : ρ × τ → V) (l : Lab)
    (b : Behavior (ρ × τ)) : Prop :=
  WeakFair (Lentil.angle v (M.step h l)) b

/-- `SF_v(l)`. -/
def SF {V : Type} (M : EModel E ρ ε Lab) (h : Handler E τ ε) (v : ρ × τ → V) (l : Lab)
    (b : Behavior (ρ × τ)) : Prop :=
  StrongFair (Lentil.angle v (M.step h l)) b

/-- A behaviour of `M[h]` that is weakly fair for the labels in `wf` and strongly fair for
those in `sf`. -/
def Fair {V : Type} (M : EModel E ρ ε Lab) (h : Handler E τ ε) (I : τ → Prop) (v : ρ × τ → V)
    (wf sf : Lab → Prop) (b : Behavior (ρ × τ)) : Prop :=
  (M.toSpec h I).IsBehavior b ∧ (∀ l, wf l → M.WF h v l b) ∧ ∀ l, sf l → M.SF h v l b

/-! ## Substitution -/

/-- **One step**: a simulating handler's step of action `l` is matched by a step of `l` under
the simulated handler, in related worlds. -/
theorem step_sim {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂) (l : Lab) {w₁ w₁' : ρ × τ₁} {w₂ : ρ × τ₂}
    (hR : Prog.World R w₁ w₂) (hs : M.step h₁ l w₁ w₁') :
    ∃ w₂', M.step h₂ l w₂ w₂' ∧ Prog.World R w₁' w₂' := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨tr, htr⟩ := (Prog.run_handle _ _ _ _).1 ha
  obtain ⟨o₂, ho₂, he, hR'⟩ :=
    Prog.runL_sim (Prog.hsim_world hh) htr trivial _ _ (Prog.psim_world R _) hR
  cases o₂ with
  | err _ _ => cases he
  | ok a₂ w₂' => exact ⟨w₂', ⟨a₂, (Prog.run_handle _ _ _ _).2 ⟨tr, ho₂⟩⟩, hR'⟩

/-- **Handler substitution.** If `h₁` simulates `h₂` through `R` and `R` relates initial handler
states, every behaviour of `M[h₁]` has a behaviour of `M[h₂]` related to it at every index. -/
theorem behaviour_subst {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂)
    (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂) {b₁ : Behavior (ρ × τ₁)}
    (hb : (M.toSpec h₁ I₁).IsBehavior b₁) :
    ∃ b₂ : Behavior (ρ × τ₂), (M.toSpec h₂ I₂).IsBehavior b₂ ∧
      ∀ k, Prog.World R (b₁ k) (b₂ k) := by
  obtain ⟨b₂, hP, hQ⟩ := Leslie.dep_choice
    (P := fun k w₂ => Prog.World R (b₁ k) w₂ ∧ (k = 0 → I₂ w₂.2))
    (Q := fun _ w₂ w₂' => (M.toSpec h₂ I₂).next w₂ w₂' ∨ w₂' = w₂)
    (by
      obtain ⟨t₂, hi, hr⟩ := hI _ hb.1.2
      exact ⟨((b₁ 0).1, t₂), ⟨rfl, hr⟩, fun _ => hi⟩)
    (fun k w₂ ⟨hR, _⟩ => by
      rcases hb.2 k with hn | heq
      · obtain ⟨l, hl, hs⟩ := (toSpec_next M h₁ I₁ _ _).1 hn
        obtain ⟨w₂', hs₂, hR'⟩ := step_sim M hh l hR hs
        exact ⟨w₂', Or.inl ((toSpec_next M h₂ I₂ _ _).2 ⟨l, hl, hs₂⟩), hR',
          fun h => absurd h (Nat.succ_ne_zero k)⟩
      · exact ⟨w₂, Or.inr rfl, heq ▸ hR, fun h => absurd h (Nat.succ_ne_zero k)⟩)
  refine ⟨b₂, ⟨⟨?_, (hP 0).2 rfl⟩, hQ⟩, fun k => (hP k).1⟩
  rw [← (hP 0).1.1]
  exact hb.1.1

/-- A relation that is a partial function (a refinement mapping). -/
def RightUnique {α β : Type} (R : α → β → Prop) : Prop := ∀ a b b', R a b → R a b' → b = b'

theorem world_rightUnique {R : τ₁ → τ₂ → Prop} (hu : RightUnique R) :
    RightUnique (Prog.World (ρ := ρ) R) := by
  rintro ⟨r, t⟩ ⟨r₂, t₂⟩ ⟨r₂', t₂'⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
  simp only at h1 h2 h1' h2'
  rw [← h1, ← h1', hu _ _ _ h2 h2']

/-- `M[h₂]` can take `l` (changing `v₂`) only where `M[h₁]` can (changing `v₁`). -/
def Reflects {V : Type} (M : EModel E ρ ε Lab) (R : τ₁ → τ₂ → Prop) (h₁ : Handler E τ₁ ε)
    (h₂ : Handler E τ₂ ε) (v₁ : ρ × τ₁ → V) (v₂ : ρ × τ₂ → V) (l : Lab) : Prop :=
  ∀ w₁ w₂, Prog.World R w₁ w₂ → Enabled (Lentil.angle v₂ (M.step h₂ l)) w₂ →
    Enabled (Lentil.angle v₁ (M.step h₁ l)) w₁

/-- **Handler substitution with fairness.** For a right-unique `R`, views that agree on related
worlds, and labels whose enabledness `R` reflects, the matched behaviour of `M[h₂]` is weakly
(strongly) fair for every label `M[h₁]`'s is. -/
theorem fair_subst {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {v₁ : ρ × τ₁ → V}
    {v₂ : ρ × τ₂ → V} {wf sf : Lab → Prop} (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂)
    (hu : RightUnique R) (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂)
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂)
    (hrw : ∀ l, wf l → M.Reflects R h₁ h₂ v₁ v₂ l) (hrs : ∀ l, sf l → M.Reflects R h₁ h₂ v₁ v₂ l)
    {b₁ : Behavior (ρ × τ₁)} (hb : M.Fair h₁ I₁ v₁ wf sf b₁) :
    ∃ b₂ : Behavior (ρ × τ₂), M.Fair h₂ I₂ v₂ wf sf b₂ ∧ ∀ k, Prog.World R (b₁ k) (b₂ k) := by
  obtain ⟨b₂, hb₂, hR⟩ := behaviour_subst M hh hI hb.1
  -- A visible `l` step of `b₁` is one of `b₂`.
  have hstep : ∀ l k, NonStutterStep (Lentil.angle v₁ (M.step h₁ l)) (b₁ k) (b₁ (k + 1)) →
      NonStutterStep (Lentil.angle v₂ (M.step h₂ l)) (b₂ k) (b₂ (k + 1)) := by
    rintro l k ⟨⟨hs, hne⟩, -⟩
    obtain ⟨w₂', hs₂, hR'⟩ := step_sim M hh l (hR k) hs
    have heq : w₂' = b₂ (k + 1) := world_rightUnique hu _ _ _ hR' (hR (k + 1))
    subst heq
    have hne' : v₂ (b₂ (k + 1)) ≠ v₂ (b₂ k) := by
      rw [← hv _ _ hR', ← hv _ _ (hR k)]; exact hne
    exact ⟨⟨hs₂, hne'⟩, fun h => hne' (h ▸ rfl)⟩
  -- Disabled for `b₁` is disabled for `b₂`.
  have hdis : ∀ l, M.Reflects R h₁ h₂ v₁ v₂ l → ∀ k,
      ¬ Enabled (Lentil.angle v₁ (M.step h₁ l)) (b₁ k) →
      ¬ Enabled (Lentil.angle v₂ (M.step h₂ l)) (b₂ k) :=
    fun l hr k hn he => hn (hr _ _ (hR k) he)
  refine ⟨b₂, ⟨hb₂, fun l hl => ?_, fun l hl => ?_⟩, hR⟩
  · rcases hb.2.1 l hl with h | h
    · exact Or.inl fun k => (h k).imp fun m ⟨hm, hn⟩ => ⟨hm, hdis l (hrw l hl) m hn⟩
    · exact Or.inr fun k => (h k).imp fun m ⟨hm, hs⟩ => ⟨hm, hstep l m hs⟩
  · rcases hb.2.2 l hl with ⟨k, h⟩ | h
    · exact Or.inl ⟨k, fun m hm => hdis l (hrs l hl) m (h m hm)⟩
    · exact Or.inr fun k => (h k).imp fun m ⟨hm, hs⟩ => ⟨hm, hstep l m hs⟩

/-- **Enabledness is reflected when the simulation also runs the other way** (the driver covers
the model on good outcomes). -/
theorem reflect_of_hsim {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {v₁ : ρ × τ₁ → V} {v₂ : ρ × τ₂ → V} (M : EModel E ρ ε Lab)
    (hb : Prog.HSim (fun t₂ t₁ => R t₁ t₂) h₂ h₁)
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂) (l : Lab) :
    M.Reflects R h₁ h₂ v₁ v₂ l := by
  rintro w₁ w₂ hR ⟨w₂', ⟨hs, hne⟩, -⟩
  obtain ⟨w₁', hs₁, hR'⟩ := step_sim M hb l (w₁ := w₂) (w₂ := w₁) ⟨hR.1.symm, hR.2⟩ hs
  have hR'' : Prog.World R w₁' w₂' := ⟨hR'.1.symm, hR'.2⟩
  have hne' : v₁ w₁' ≠ v₁ w₁ := by rw [hv _ _ hR'', hv _ _ hR]; exact hne
  exact ⟨w₁', ⟨hs₁, hne'⟩, fun h => hne' (h ▸ rfl)⟩

/-- **Observation properties transfer.** Whatever holds of the observations of every fair
behaviour of `M[h₂]` (the model) holds of those of every fair behaviour of `M[h₁]` (say, a
driver). With `wf = sf = ⊥` this is the safety reading, with no side condition on `R`. -/
theorem obs_subst {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {v₁ : ρ × τ₁ → V}
    {v₂ : ρ × τ₂ → V} {wf sf : Lab → Prop} (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂)
    (hu : RightUnique R) (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂)
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂)
    (hrw : ∀ l, wf l → M.Reflects R h₁ h₂ v₁ v₂ l) (hrs : ∀ l, sf l → M.Reflects R h₁ h₂ v₁ v₂ l)
    (Φ : Behavior V → Prop) (hΦ : ∀ b₂, M.Fair h₂ I₂ v₂ wf sf b₂ → Φ (fun k => v₂ (b₂ k)))
    {b₁ : Behavior (ρ × τ₁)} (hb : M.Fair h₁ I₁ v₁ wf sf b₁) : Φ (fun k => v₁ (b₁ k)) := by
  obtain ⟨b₂, hf, hR⟩ := fair_subst M hh hu hI hv hrw hrs hb
  have : (fun k => v₁ (b₁ k)) = fun k => v₂ (b₂ k) := funext fun k => hv _ _ (hR k)
  rw [this]
  exact hΦ b₂ hf

/-- **The safety reading**: no side condition on `R`. The workload states of the matched
behaviours are equal at every index. -/
theorem obs_subst_safety {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂)
    (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂) (Φ : Behavior ρ → Prop)
    (hΦ : ∀ b₂, (M.toSpec h₂ I₂).IsBehavior b₂ → Φ (fun k => (b₂ k).1))
    {b₁ : Behavior (ρ × τ₁)} (hb : (M.toSpec h₁ I₁).IsBehavior b₁) : Φ (fun k => (b₁ k).1) := by
  obtain ⟨b₂, hb₂, hR⟩ := behaviour_subst M hh hI hb
  have : (fun k => (b₁ k).1) = fun k => (b₂ k).1 := funext fun k => (hR k).1
  rw [this]
  exact hΦ b₂ hb₂

/-- **Bisimilar handlers have the same observed behaviours.** -/
theorem obs_eq {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂)
    (hb : Prog.HSim (fun t₂ t₁ => R t₁ t₂) h₂ h₁)
    (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂) (hI' : ∀ t₂, I₂ t₂ → ∃ t₁, I₁ t₁ ∧ R t₁ t₂)
    (o : Behavior ρ) :
    (∃ b₁, (M.toSpec h₁ I₁).IsBehavior b₁ ∧ o = fun k => (b₁ k).1) ↔
      ∃ b₂, (M.toSpec h₂ I₂).IsBehavior b₂ ∧ o = fun k => (b₂ k).1 := by
  constructor
  · rintro ⟨b₁, hb₁, rfl⟩
    obtain ⟨b₂, hb₂, hR⟩ := behaviour_subst M hh hI hb₁
    exact ⟨b₂, hb₂, funext fun k => (hR k).1⟩
  · rintro ⟨b₂, hb₂, rfl⟩
    obtain ⟨b₁, hb₁, hR⟩ := behaviour_subst M hb hI' hb₂
    exact ⟨b₁, hb₁, funext fun k => (hR k).1⟩

/-! ## The side condition on enabledness cannot be dropped -/

/-- One operation, `go`. -/
inductive Go : Type → Type where
  | go : Go Unit

/-- `go`, then set the flag. -/
def goModel : EModel Go Bool Empty Unit where
  init b := b = false
  labels := [()]
  acts _ := .bind (.op .go) fun _ => .act (Act.set true)

/-- The model's handler: `go` always succeeds. -/
def goOk : Handler Go Unit Empty := fun _ c => match c with | .go => Act.pure ()

/-- A handler that never answers `go`: it is blocked. -/
def goStuck : Handler Go Unit Empty := fun _ c => match c with | .go => Act.pick (.list [])

theorem goModel_step_ok (w w' : Bool × Unit) : goModel.step goOk () w w' ↔ w' = (true, ()) := by
  simp only [step, bound, goModel, Prog.inWorld, Prog.lift, Prog.handle, Handler.at, goOk,
    Act.toTransition, Act.run_bind, Act.run_zoom, Act.run_pure, Act.run_set]
  constructor
  · rintro ⟨_, ⟨_, _, ⟨o, rfl, he⟩, ⟨o', rfl, he'⟩⟩ | ⟨_, _, ⟨o, rfl, he⟩, _⟩⟩
    · simp only [Out.mapState, Out.ok.injEq, Lens.snd, Lens.fst] at he he'
      rw [he'.2]
    · simp [Out.mapState] at he
  · rintro rfl
    exact ⟨(), Or.inl ⟨(), w, ⟨.ok () (), rfl, by cases w; rfl⟩, ⟨.ok () true, rfl, rfl⟩⟩⟩

theorem goModel_step_stuck (w w' : Bool × Unit) : ¬ goModel.step goStuck () w w' := by
  simp only [step, bound, goModel, Prog.inWorld, Prog.lift, Prog.handle, Handler.at, goStuck,
    Act.toTransition, Act.run_bind, Act.run_zoom, Act.run_pick]
  rintro ⟨_, ⟨_, _, ⟨_, ⟨_, hx, _⟩, _⟩, _⟩ | ⟨_, _, ⟨_, ⟨_, hx, _⟩, _⟩, _⟩⟩ <;> exact absurd hx (List.not_mem_nil)

/-- **`fair_subst` needs `Reflects`.** A handler that is blocked simulates every handler
(`HSim` is about good outcomes) through a right-unique relation, and its fair behaviour stays at
`false`; under the model's handler every fair behaviour sets the flag. -/
theorem fair_subst_needs_reflect :
    Prog.HSim Eq goStuck goOk ∧ RightUnique (Eq : Unit → Unit → Prop) ∧
      goModel.Fair goStuck (fun _ => True) Prod.fst (fun _ => True) (fun _ => False)
        (fun _ => (false, ())) ∧
      (∀ b₂, goModel.Fair goOk (fun _ => True) Prod.fst (fun _ => True) (fun _ => False) b₂ →
        ∃ k, (b₂ k).1 = true) := by
  refine ⟨?_, fun _ _ _ h h' => h.symm.trans h', ⟨⟨⟨rfl, trivial⟩, fun _ => Or.inr rfl⟩,
    fun l _ => Or.inl fun k => ⟨k, Nat.le_refl _, ?_⟩, fun _ h => h.elim⟩, ?_⟩
  · intro β c s₁ _ b s₁' _ ho
    cases c
    simp only [goStuck, Act.run_pick] at ho
    obtain ⟨_, hx, _⟩ := ho
    exact absurd hx List.not_mem_nil
  · rintro ⟨w', ⟨hs, _⟩, _⟩
    exact goModel_step_stuck _ _ hs
  · rintro b₂ ⟨⟨⟨h0, -⟩, -⟩, hwf, -⟩
    apply Classical.byContradiction
    intro hne
    have hf : ∀ k, b₂ k = (false, ()) := fun k => by
      have : (b₂ k).1 = false := by
        cases h : (b₂ k).1
        · rfl
        · exact absurd ⟨k, h⟩ hne
      exact Prod.ext this rfl
    rcases hwf () trivial with h | h
    · obtain ⟨m, -, hn⟩ := h 0
      apply hn
      refine ⟨(true, ()), ⟨(goModel_step_ok _ _).2 rfl, ?_⟩, ?_⟩ <;> rw [hf m] <;> simp
    · obtain ⟨m, -, ⟨hs, _⟩, _⟩ := h 0
      rw [hf m, hf (m + 1)] at hs
      exact absurd ((goModel_step_ok _ _).1 hs) (by simp)

/-! ## Conservativity -/

/-- **A bound step is a logged line** of the model with effects. -/
theorem step_iff (M : EModel E ρ ε Lab) (h : Handler E τ ε) (l : Lab) (w w' : ρ × τ) :
    M.step h l w w' ↔ ∃ tr, Prog.LStep (Handler.at (Lens.snd ρ τ) h)
      (fun l => Prog.inWorld τ (M.acts l)) w (l, tr) w' := by
  simp only [step, bound, Prog.toTransition_handle, Prog.LStep]
  exact ⟨fun ⟨a, tr, h⟩ => ⟨tr, a, h⟩, fun ⟨tr, a, h⟩ => ⟨a, tr, h⟩⟩

/-- **Conservativity.** Binding the interface gives an effect-free `Spec` (`toSpec`), whose
behaviours are exactly those whose every step is a logged line of some action of the model or
a stutter: the checker's reading (the handled `Spec`) and the trace reading (logged lines) are
one set of behaviours. -/
theorem toSpec_isBehavior (M : EModel E ρ ε Lab) (h : Handler E τ ε) (I : τ → Prop)
    (b : Behavior (ρ × τ)) :
    (M.toSpec h I).IsBehavior b ↔ (M.init (b 0).1 ∧ I (b 0).2) ∧
      ∀ k, (∃ l ∈ M.labels, ∃ tr, Prog.LStep (Handler.at (Lens.snd ρ τ) h)
        (fun l => Prog.inWorld τ (M.acts l)) (b k) (l, tr) (b (k + 1))) ∨ b (k + 1) = b k := by
  simp only [Spec.IsBehavior, NextOrStutter, toSpec_next, step_iff]
  rfl

/-- Errors of the bound model are the logged runs that fail. -/
theorem toSpec_errFree (M : EModel E ρ ε Lab) (h : Handler E τ ε) (I : τ → Prop) (w : ρ × τ) :
    (M.toSpec h I).ErrFree w ↔ ∀ l ∈ M.labels, ∀ tr e w',
      ¬ Prog.RunL (Handler.at (Lens.snd ρ τ) h) (Prog.inWorld τ (M.acts l)) w tr (.err e w') := by
  simp only [Spec.ErrFree, toSpec, List.mem_map, Act.Errs, bound]
  constructor
  · intro hf l hl tr e w' hr
    exact hf _ ⟨l, hl, rfl⟩ ⟨e, w', Prog.run_of_runL hr⟩
  · rintro hf _ ⟨l, hl, rfl⟩ ⟨e, w', hr⟩
    obtain ⟨tr, hr⟩ := (Prog.run_handle _ _ _ _).1 hr
    exact hf l hl tr e w' hr

end EModel

/-! ## Binding is substitution -/

/-- The signature with no operations. -/
abbrev NoOps : Type → Type := fun _ => Empty

namespace Prog

variable {E F : Type → Type} {σ ε : Type}

/-- Replace every operation by its handler's program: syntactic substitution `op c ↦ h c`. The
result has no operations of `E` (it is a program over any signature `F`). -/
def inline (h : Handler E σ ε) : {α : Type} → Prog E σ ε α → Prog F σ ε α
  | _, .act x => .act x
  | _, .op c => .act (h _ c)
  | _, .bind x f => .bind (inline h x) fun a => inline h (f a)
  | _, .loop k a => .loop (fun a => inline h (k a)) a

/-- **Binding is substitution.** The inlined program means the same under every handler of its
own signature, and that meaning is the handled program's. -/
theorem handle_inline (h : Handler E σ ε) (h' : Handler F σ ε) :
    ∀ {α : Type} (x : Prog E σ ε α), handle h' (inline h x) = handle h x
  | _, .act _ => rfl
  | _, .op _ => rfl
  | _, .bind x f => by
      simp only [inline, handle, handle_inline h h' x, handle_inline h h' (f _)]
  | _, .loop k a => by
      simp only [inline, handle, handle_inline h h' (k _)]

/-- **A program with no operations means the same under every handler.** -/
theorem closed_handle (h₁ h₂ : Handler NoOps σ ε) :
    ∀ {α : Type} (x : Prog NoOps σ ε α), handle h₁ x = handle h₂ x
  | _, .act _ => rfl
  | _, .op c => nomatch c
  | _, .bind x f => by simp only [handle, closed_handle h₁ h₂ x, closed_handle h₁ h₂ (f _)]
  | _, .loop k a => by simp only [handle, closed_handle h₁ h₂ (k _)]

end Prog

namespace EModel

variable {E : Type → Type} {ρ ε Lab τ : Type}

/-- The model `M[h]` as a model with no interface: each bound action, inlined. -/
def inlineAt (M : EModel E ρ ε Lab) (h : Handler E τ ε) :
    EModel NoOps (ρ × τ) ε Lab where
  init w := M.init w.1
  labels := M.labels
  acts l := Prog.inline (Handler.at (Lens.snd ρ τ) h) (Prog.inWorld τ (M.acts l))

/-- **Conservativity, as substitution.** `M[h]` and the inlined model, which has no interface,
have the same actions: under any handler of the empty signature and with any (trivial)
handler state, `toSpec` gives the same `Spec` up to the trivial component. -/
theorem bound_inlineAt (M : EModel E ρ ε Lab) (h : Handler E τ ε) (h' : Handler NoOps (ρ × τ) ε)
    (l : Lab) : Prog.handle h' ((M.inlineAt h).acts l) = M.bound h l :=
  Prog.handle_inline _ h' _

/-! ## Typed TLA specs are models with no interface -/

/-- A Typed TLA spec (initial states, labelled actions), as a model with no operations. -/
def ofTTLA (init : Val → Prop) (labels : List Lab) (envOf : Val → ValEnv) (as : Lab → Action) :
    EModel E Val Unit Lab where
  init := init
  labels := labels
  acts l := .act (ofAction envOf (as l))

/-- **Typed TLA is contained exactly**: under every handler, a step of the model with no
interface is Typed TLA's successor (`evalAction`), and the handler's state does not move. -/
theorem ttla_step {init : Val → Prop} {labels : List Lab} {envOf : Val → ValEnv}
    {as : Lab → Action} (h : Handler E τ Unit) (l : Lab) (w w' : Val × τ) :
    (ofTTLA (E := E) init labels envOf as).step h l w w' ↔
      w'.1 ∈ (evalAction (envOf w.1) (as l)).1 ∧ w'.2 = w.2 := by
  simp only [step, bound, ofTTLA, Prog.inWorld, Prog.lift, Prog.handle, Act.toTransition,
    Act.run_zoom]
  constructor
  · rintro ⟨a, o, ho, he⟩
    cases o with
    | ok a' s' =>
      simp only [Out.mapState, Out.ok.injEq, Lens.fst] at he
      obtain ⟨-, rfl⟩ := he
      exact ⟨(toTransition_ofAction envOf (as l) _ _).1 ⟨a', ho⟩, rfl⟩
    | err _ _ => simp [Out.mapState] at he
  · rintro ⟨hs, h2⟩
    obtain ⟨a, ha⟩ := (toTransition_ofAction envOf (as l) w.1 w'.1).2 hs
    refine ⟨a, .ok a w'.1, ha, ?_⟩
    simp only [Out.mapState, Lens.fst, ← h2]

/-- And Typed TLA's error flag. -/
theorem ttla_errs {init : Val → Prop} {labels : List Lab} {envOf : Val → ValEnv}
    {as : Lab → Action} (h : Handler E τ Unit) (l : Lab) (w : Val × τ) :
    ((ofTTLA (E := E) init labels envOf as).bound h l).Errs w ↔
      (evalAction (envOf w.1) (as l)).2 = true := by
  simp only [bound, ofTTLA, Prog.inWorld, Prog.lift, Prog.handle, Act.Errs, Act.run_zoom]
  rw [← errs_ofAction]
  constructor
  · rintro ⟨e, w', o, ho, he⟩
    cases o with
    | ok _ _ => simp [Out.mapState] at he
    | err e' s' => exact ⟨e', s', ho⟩
  · rintro ⟨e, s', ho⟩
    exact ⟨e, (s', w.2), .err e s', ho, rfl⟩

/-- **Behaviours**: those of a Typed TLA spec read as a model with no interface, under any
handler, are Typed TLA's behaviours of `Init ∧ □[Next]` with a frozen handler state. -/
theorem ttla_isBehavior {init : Val → Prop} {labels : List Lab} {envOf : Val → ValEnv}
    {as : Lab → Action} (h : Handler E τ Unit) (I : τ → Prop) (b : Behavior (Val × τ)) :
    ((ofTTLA (E := E) init labels envOf as).toSpec h I).IsBehavior b ↔
      (init (b 0).1 ∧ I (b 0).2) ∧ (∀ k, (b k).2 = (b 0).2) ∧
        NextOrStutter (fun s s' => ∃ l ∈ labels, s' ∈ (evalAction (envOf s) (as l)).1)
          (fun k => (b k).1) := by
  simp only [Spec.IsBehavior, NextOrStutter, toSpec_next, ttla_step]
  constructor
  · rintro ⟨hi, hn⟩
    refine ⟨hi, fun k => ?_, fun k => ?_⟩
    · induction k with
      | zero => rfl
      | succ n ih =>
        rcases hn n with ⟨l, -, -, h2⟩ | heq
        · rw [h2, ih]
        · rw [heq, ih]
    · rcases hn k with ⟨l, hl, h1, -⟩ | heq
      · exact Or.inl ⟨l, hl, h1⟩
      · exact Or.inr (by rw [heq])
  · rintro ⟨hi, hfz, hn⟩
    refine ⟨hi, fun k => ?_⟩
    rcases hn k with ⟨l, hl, h1⟩ | heq
    · exact Or.inl ⟨l, hl, h1, by rw [hfz, hfz k]⟩
    · exact Or.inr (Prod.ext heq (by rw [hfz, hfz k]))

end EModel

end Composed
