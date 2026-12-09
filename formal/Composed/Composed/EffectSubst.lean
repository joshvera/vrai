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
  `M[h₂]`, for views that agree on related worlds, under two side conditions. The fair labels
  are among the model's labels (`fair_subst_needs_labels` shows this is needed); the matched
  behaviour follows a fair schedule over them (`fair_sched`), so one behaviour serves every
  label although `R` may relate a world to several. And enabledness is reflected on an
  invariant of `M[h₁]` (`Reflects`: where `M[h₂]` can take `l`, `M[h₁]` can).
  An invariant of the model's side that mentions handler states only goes in `R`; one that
  ties the model handler's state to the workload fits neither `R` nor `Inv`, and is the subject
  of `EffectReflect2.lean` (`fair_subst₂`).
  `reflect_of_hsim` derives it from a simulation the other way (the driver covers the model);
  `fair_subst_needs_reflect` shows it cannot be dropped.
* `obs_subst`: every property of the observations proved of the fair behaviours of `M[h₂]`
  (the model) holds of those of `M[h₁]` (the driver); `obs_subst_safety` without fairness needs
  no side condition. `obs_eq`, `fair_obs_eq`: with simulations both ways, the observed
  behaviours are equal.
* `errFree_subst`: `HSim` matches good outcomes only, so it is silent on errors; when the
  driver fails only where the model can (`Prog.ESimW`, carried through runs by
  `Prog.runL_sim_w`), freedom from errors of the model transfers to the driver. Divergence of a driver's operation is out of scope:
  it shows as no line, not as a behaviour.
* `toSpec_isBehavior`, **conservativity**: the bound model is an effect-free `Spec`, and its
  behaviours are exactly those whose steps are logged lines (`RunL`) of the model's actions.
  `handle_inline`: binding is syntactic substitution `op c ↦ h c` into a program with no
  operations; `closed_handle` says such a program means the same under every handler;
  `toSpec_inline` states the bound model as that spec. `handle_inline`, `closed_handle` and
  `toSpec_inline` are definitional unfoldings: both sides are built by the same fold
  (`Prog.handle`), so they hold of any definition of `handle` and cannot detect a wrong one.
  The statement against a semantics that does not use `handle` is in
  `EffectConservative.lean` (`Source.source_handle`, `Source.source_fail`,
  `EModel.ofSource_isBehavior`), for well-typed terms of the source calculus and for models
  whose actions are such terms, and for no other model. `ttla_step`, `ttla_isBehavior`: a Typed
  TLA spec read as a model with no interfaces has Typed TLA's successor relation (`evalAction`)
  and behaviours under every handler, with the handler's state frozen. The target of binding is
  `Act` (loops, errors, predicate choice), not Typed TLA's `Action`, which has no sequential
  composition. `negative_context_not_monotone`: a context that uses an action under
  `¬ ENABLED` is not monotone; operations occur only positively in `Prog`, which is why
  `behaviour_subst` needs no condition on the model.

Scope: a handler owns no actions, so its internal work happens inside the step that performs
the operation. The match is lockstep (index for index), not up to stuttering. A driver with
background steps of its own (retransmission, asynchronous `fsync`) is a model with a hidden
action; `EffectSubstHidden.lean` proves substitution for it up to stuttering, with Leslie's
`FairObsSim` (`Leslie/ObsFair.lean`).
-/

namespace Composed

open TypedTLA

/-- A fair schedule: every label of a finite list that is eligible infinitely often is picked
infinitely often, and only when eligible. -/
theorem fair_sched {L : Type} (ls : List L) (El : L → Nat → Prop) :
    ∃ pick : Nat → Option L, (∀ k l, pick k = some l → l ∈ ls ∧ El l k) ∧
      ∀ l ∈ ls, (∀ k, ∃ m, m ≥ k ∧ El l m) → ∀ k, ∃ m, m ≥ k ∧ pick m = some l := by
  classical
  let n := ls.length
  let El' : Nat → Nat → Prop := fun i m => ∃ l, ls[i % n]? = some l ∧ El l m
  let f : Nat → Nat := fun i => Nat.rec 0
    (fun i fi => if h : ∃ m, m > fi ∧ El' i m then Classical.choose h else fi + 1) i
  have fs : ∀ i, f (i + 1) =
      if h : ∃ m, m > f i ∧ El' i m then Classical.choose h else f i + 1 := fun _ => rfl
  have fmono : ∀ i, f i < f (i + 1) := by
    intro i
    rw [fs]
    split
    · next h => exact (Classical.choose_spec h).1
    · exact Nat.lt_succ_self _
  have fge : ∀ i, i ≤ f i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (fmono i))
  have flt : ∀ i j, i < j → f i < f j := by
    intro i j hij
    induction hij with
    | refl => exact fmono i
    | step _ ih => exact Nat.lt_trans ih (fmono _)
  have finj : ∀ i j, f (i + 1) = f (j + 1) → i = j := by
    intro i j h
    rcases Nat.lt_trichotomy i j with h' | h' | h'
    · exact absurd h (Nat.ne_of_lt (flt _ _ (Nat.succ_lt_succ h')))
    · exact h'
    · exact absurd h.symm (Nat.ne_of_lt (flt _ _ (Nat.succ_lt_succ h')))
  let C : Nat → L → Prop := fun k l => ∃ i, f (i + 1) = k ∧ ls[i % n]? = some l ∧ El l k
  refine ⟨fun k => if h : ∃ l, C k l then some (Classical.choose h) else none, ?_, ?_⟩
  · intro k l hk
    simp only at hk
    split at hk
    · next h =>
      cases hk
      obtain ⟨i, -, hl, he⟩ := Classical.choose_spec h
      exact ⟨List.mem_of_getElem? hl, he⟩
    · cases hk
  · intro l hl hinf k
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
    let i := j + n * k
    have hi : i % n = j := by
      show (j + n * k) % n = j
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have hget : ls[i % n]? = some ls[j] := by rw [hi]; exact List.getElem?_eq_getElem hj
    have hex : ∃ m, m > f i ∧ El' i m := by
      obtain ⟨m, hm, he⟩ := hinf (f i + 1)
      exact ⟨m, hm, _, hget, he⟩
    have hf : f (i + 1) = Classical.choose hex := by rw [fs, dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨l', hl', he'⟩ := (Classical.choose_spec hex).2
    rw [hget] at hl'
    cases hl'
    have hC : C (f (i + 1)) ls[j] := ⟨i, rfl, hget, hf ▸ he'⟩
    have hk : k ≤ f (i + 1) := by
      have h1 : k ≤ i := Nat.le_trans (Nat.le_mul_of_pos_left k hn) (Nat.le_add_left _ _)
      exact Nat.le_trans h1 (Nat.le_trans (fge i) (Nat.le_of_lt (fmono i)))
    refine ⟨f (i + 1), hk, ?_⟩
    have hE : ∃ l, C (f (i + 1)) l := ⟨_, hC⟩
    show dite _ _ _ = _
    rw [dite_eq_left_of_eq_true (eq_true hE)]
    obtain ⟨i', hfi, hl'', -⟩ := Classical.choose_spec hE
    have : i' = i := finj _ _ hfi
    subst this
    rw [hget] at hl''
    exact congrArg some (Option.some.inj hl'').symm

/-! ## Failures simulate too -/

namespace Prog

variable {E : Type → Type} {ε σ₁ σ₂ : Type}

/-- `h₁`'s failures are `h₂`'s, through `R`. `HSim` is about good outcomes only, so a driver that
always fails simulates every handler (`Forced.failing_driver_simulates`). `ESim` matches
failures with the same error and related states, so logs and error values carry over
(`runL_sim_all`); freedom from errors needs only `ESimW`. -/
def ESim (R : σ₁ → σ₂ → Prop) (h₁ : Handler E σ₁ ε) (h₂ : Handler E σ₂ ε) : Prop :=
  ∀ (β : Type) (c : E β) s₁ s₂ (e : ε) s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.err e s₁') →
    ∃ s₂', (h₂ β c).Run s₂ (.err e s₂') ∧ R s₁' s₂'

/-- **Simulation of every logged run**, good or failing, with the same log. -/
theorem runL_sim_all {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (hE : ESim R h₁ h₂) {α : Type} {x₁ : Prog E σ₁ ε α} {s₁ : σ₁}
    {tr : List (Event E)} {o₁ : Out σ₁ ε α} (hr : RunL h₁ x₁ s₁ tr o₁) :
    ∀ (x₂ : Prog E σ₂ ε α) (s₂ : σ₂), PSim R x₁ x₂ → R s₁ s₂ →
      ∃ o₂, RunL h₂ x₂ s₂ tr o₂ ∧ ORel R o₁ o₂ := by
  induction hr with
  | act hx =>
    intro x₂ s₂ hs hR
    cases hs with
    | act h =>
      obtain ⟨o₂, ho₂, hrel⟩ := h _ _ _ hR hx
      exact ⟨o₂, .act ho₂, hrel⟩
  | @op _ c s o hc =>
    intro x₂ s₂ hs hR
    cases hs
    cases o with
    | err e s' =>
      obtain ⟨s₂', ho₂, hR'⟩ := hE _ c _ _ _ _ hR hc
      exact ⟨.err e s₂', .op ho₂, rfl, hR'⟩
    | ok b s' =>
      obtain ⟨s₂', ho₂, hR'⟩ := hh _ c _ _ _ _ hR hc
      exact ⟨.ok b s₂', .op ho₂, rfl, hR'⟩
  | bindOk _ _ ih₁ ih₂ =>
    intro x₂ s₂ hs hR
    cases hs with
    | bind hx hf =>
      obtain ⟨o₂, ho₂, he, hR'⟩ := ih₁ _ _ hx hR
      cases o₂ with
      | err _ _ => cases he
      | ok a₂ t₂ =>
        cases he
        obtain ⟨o₃, ho₃, hrel⟩ := ih₂ _ _ (hf _) hR'
        exact ⟨o₃, .bindOk ho₂ ho₃, hrel⟩
  | bindErr _ ih =>
    intro x₂ s₂ hs hR
    cases hs with
    | bind hx hf =>
      obtain ⟨o₂, ho₂, he, hR'⟩ := ih _ _ hx hR
      cases o₂ with
      | ok _ _ => cases he
      | err e₂ t₂ =>
        cases he
        exact ⟨.err _ t₂, .bindErr ho₂, rfl, hR'⟩
  | @loop _ _ k₁ a s tr o _ ih =>
    intro x₂ s₂ hs hR
    cases hs with
    | @loop _ _ _ k₂ hk _ =>
      have hag : ∀ r, PSim R (again k₁ r) (again k₂ r) := by
        intro r
        cases r with
        | inl a => exact PSim.loop hk a
        | inr b =>
          refine PSim.act fun s₁ s₂ o₁ hR ho => ?_
          rw [Act.run_pure] at ho; subst ho
          exact ⟨.ok b s₂, Act.run_pure.2 rfl, rfl, hR⟩
      obtain ⟨o₂, ho₂, hrel⟩ := ih _ _ (PSim.bind (hk _) hag) hR
      exact ⟨o₂, .loop ho₂, hrel⟩

/-- Failures simulate in any world, as good outcomes do (`hsim_world`). -/
theorem esim_world {ρ τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} (hE : ESim R h₁ h₂) :
    ESim (World (ρ := ρ) R) (Handler.at (Lens.snd ρ τ₁) h₁) (Handler.at (Lens.snd ρ τ₂) h₂) := by
  intro β c w₁ w₂ e w₁' hR ho
  obtain ⟨o, ho', he⟩ := (Act.run_zoom (Lens.snd ρ τ₁) (h₁ β c) w₁ _).1 ho
  cases o with
  | ok _ _ => cases he
  | err e' t =>
    cases he
    obtain ⟨t₂, ho₂, hR'⟩ := hE β c _ _ _ _ hR.2 ho'
    exact ⟨(Lens.snd ρ τ₂).set w₂ t₂, (Act.run_zoom _ _ _ _).2 ⟨.err e t₂, ho₂, rfl⟩, hR.1, hR'⟩

/-- `h₁` fails only where `h₂` can fail too, with any error and state: a failed step has no
successor, so nothing more is needed for freedom from errors. -/
def ESimW (R : σ₁ → σ₂ → Prop) (h₁ : Handler E σ₁ ε) (h₂ : Handler E σ₂ ε) : Prop :=
  ∀ (β : Type) (c : E β) s₁ s₂ (e : ε) s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.err e s₁') →
    ∃ e' s₂', (h₂ β c).Run s₂ (.err e' s₂')

/-- **Simulation of every logged run, weakly on failures**: a run is matched with the same log,
or it fails and `h₂` has a failing run too. -/
theorem runL_sim_w {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (hE : ESimW R h₁ h₂) {α : Type} {x₁ : Prog E σ₁ ε α} {s₁ : σ₁}
    {tr : List (Event E)} {o₁ : Out σ₁ ε α} (hr : RunL h₁ x₁ s₁ tr o₁) :
    ∀ (x₂ : Prog E σ₂ ε α) (s₂ : σ₂), PSim R x₁ x₂ → R s₁ s₂ →
      (∃ o₂, RunL h₂ x₂ s₂ tr o₂ ∧ ORel R o₁ o₂) ∨
      ((∃ e s, o₁ = .err e s) ∧ ∃ tr' e' s', RunL h₂ x₂ s₂ tr' (.err e' s')) := by
  induction hr with
  | act hx =>
    intro x₂ s₂ hs hR
    cases hs with
    | act h =>
      obtain ⟨o₂, ho₂, hrel⟩ := h _ _ _ hR hx
      exact .inl ⟨o₂, .act ho₂, hrel⟩
  | @op _ c s o hc =>
    intro x₂ s₂ hs hR
    cases hs
    cases o with
    | err e s' =>
      obtain ⟨e', s₂', ho₂⟩ := hE _ c _ _ _ _ hR hc
      exact .inr ⟨⟨_, _, rfl⟩, _, e', s₂', .op ho₂⟩
    | ok b s' =>
      obtain ⟨s₂', ho₂, hR'⟩ := hh _ c _ _ _ _ hR hc
      exact .inl ⟨.ok b s₂', .op ho₂, rfl, hR'⟩
  | bindOk _ _ ih₁ ih₂ =>
    intro x₂ s₂ hs hR
    cases hs with
    | bind hx hf =>
      rcases ih₁ _ _ hx hR with ⟨o₂, ho₂, he, hR'⟩ | ⟨⟨_, _, h⟩, _⟩
      · cases o₂ with
        | err _ _ => cases he
        | ok a₂ t₂ =>
          cases he
          rcases ih₂ _ _ (hf _) hR' with ⟨o₃, ho₃, hrel⟩ | ⟨he, tr', e', s', h⟩
          · exact .inl ⟨o₃, .bindOk ho₂ ho₃, hrel⟩
          · exact .inr ⟨he, _, e', s', .bindOk ho₂ h⟩
      · cases h
  | bindErr _ ih =>
    intro x₂ s₂ hs hR
    cases hs with
    | bind hx hf =>
      rcases ih _ _ hx hR with ⟨o₂, ho₂, he, hR'⟩ | ⟨_, tr', e', s', h⟩
      · cases o₂ with
        | ok _ _ => cases he
        | err e₂ t₂ =>
          cases he
          exact .inl ⟨.err _ t₂, .bindErr ho₂, rfl, hR'⟩
      · exact .inr ⟨⟨_, _, rfl⟩, tr', e', s', .bindErr h⟩
  | @loop _ _ k₁ a s tr o _ ih =>
    intro x₂ s₂ hs hR
    cases hs with
    | @loop _ _ _ k₂ hk _ =>
      have hag : ∀ r, PSim R (again k₁ r) (again k₂ r) := by
        intro r
        cases r with
        | inl a => exact PSim.loop hk a
        | inr b =>
          refine PSim.act fun s₁ s₂ o₁ hR ho => ?_
          rw [Act.run_pure] at ho; subst ho
          exact ⟨.ok b s₂, Act.run_pure.2 rfl, rfl, hR⟩
      rcases ih _ _ (PSim.bind (hk _) hag) hR with ⟨o₂, ho₂, hrel⟩ | ⟨he, tr', e', s', h⟩
      · exact .inl ⟨o₂, .loop ho₂, hrel⟩
      · exact .inr ⟨he, tr', e', s', .loop h⟩
/-- Weak failure simulation holds in any world. -/
theorem esimW_world {ρ τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} (hE : ESimW R h₁ h₂) :
    ESimW (World (ρ := ρ) R) (Handler.at (Lens.snd ρ τ₁) h₁) (Handler.at (Lens.snd ρ τ₂) h₂) := by
  intro β c w₁ w₂ e w₁' hR ho
  obtain ⟨o, ho', he⟩ := (Act.run_zoom (Lens.snd ρ τ₁) (h₁ β c) w₁ _).1 ho
  cases o with
  | ok _ _ => cases he
  | err e' t =>
    obtain ⟨e₂, t₂, ho₂⟩ := hE β c _ _ _ _ hR.2 ho'
    exact ⟨e₂, (Lens.snd ρ τ₂).set w₂ t₂, (Act.run_zoom _ _ _ _).2 ⟨.err e₂ t₂, ho₂, rfl⟩⟩

/-- **A converse simulation from determinism.** If the driver answers wherever the model can
(`htot`) and the model handler is deterministic on good outcomes (`hdet`), `HSim R h₁ h₂` turns
around, and `EModel.reflect_of_hsim` gives `Reflects`. A nondeterministic model handler (a lossy
network) is excluded, and there `Reflects` can fail: the model's `recv` returns a message where
the driver returns none. -/
theorem hsim_conv_of_det_total {R : σ₁ → σ₂ → Prop}
    {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂)
    (htot : ∀ β (c : E β) s₁ s₂, R s₁ s₂ → (∃ b s₂', (h₂ β c).Run s₂ (.ok b s₂')) →
      ∃ b s₁', (h₁ β c).Run s₁ (.ok b s₁'))
    (hdet : ∀ β (c : E β) s₂ b b' t t', (h₂ β c).Run s₂ (.ok b t) → (h₂ β c).Run s₂ (.ok b' t') →
      b = b' ∧ t = t') :
    HSim (fun t₂ t₁ => R t₁ t₂) h₂ h₁ := by
  intro β c s₂ s₁ b s₂' hR ho
  obtain ⟨b', s₁', h1⟩ := htot β c s₁ s₂ hR ⟨b, s₂', ho⟩
  obtain ⟨s₂'', h2, hR'⟩ := hh β c s₁ s₂ b' s₁' hR h1
  obtain ⟨rfl, rfl⟩ := hdet β c s₂ _ _ _ _ ho h2
  exact ⟨s₁', h1, hR'⟩
end Prog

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

/-- `M[h₂]` can take `l` (changing `v₂`) only where `M[h₁]` can (changing `v₁`), at worlds of
`M[h₁]` that satisfy `Inv` (an invariant, or `⊤`). Invariants of the model's side over handler
states belong in `R`; those that also mention the workload need `Reflects₂`
(`EffectReflect2.lean`). -/
def Reflects {V : Type} (M : EModel E ρ ε Lab) (R : τ₁ → τ₂ → Prop) (h₁ : Handler E τ₁ ε)
    (h₂ : Handler E τ₂ ε) (v₁ : ρ × τ₁ → V) (v₂ : ρ × τ₂ → V) (Inv : ρ × τ₁ → Prop) (l : Lab) :
    Prop :=
  ∀ w₁ w₂, Inv w₁ → Prog.World R w₁ w₂ → Enabled (Lentil.angle v₂ (M.step h₂ l)) w₂ →
    Enabled (Lentil.angle v₁ (M.step h₁ l)) w₁

/-- **Handler substitution with fairness.** For views that agree on related worlds, fair
labels among the model's labels, and labels whose enabledness `R` reflects on an invariant of
`b₁`, some matched behaviour of `M[h₂]` is weakly (strongly) fair for every label `M[h₁]`'s is.
The matched behaviour follows a fair schedule (`fair_sched`) over the labels, so one behaviour
serves every label although `R` may relate a world to several. -/
theorem fair_subst {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {v₁ : ρ × τ₁ → V}
    {v₂ : ρ × τ₂ → V} {wf sf : Lab → Prop} {Inv : ρ × τ₁ → Prop} (M : EModel E ρ ε Lab)
    (hh : Prog.HSim R h₁ h₂) (hl : ∀ l, wf l ∨ sf l → l ∈ M.labels)
    (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂)
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂)
    (hr : ∀ l, wf l ∨ sf l → M.Reflects R h₁ h₂ v₁ v₂ Inv l)
    {b₁ : Behavior (ρ × τ₁)} (hb : M.Fair h₁ I₁ v₁ wf sf b₁) (hinv : ∀ k, Inv (b₁ k)) :
    ∃ b₂ : Behavior (ρ × τ₂), M.Fair h₂ I₂ v₂ wf sf b₂ ∧ ∀ k, Prog.World R (b₁ k) (b₂ k) := by
  obtain ⟨pick, hp, hfair⟩ := fair_sched M.labels
    (fun l k => NonStutterStep (Lentil.angle v₁ (M.step h₁ l)) (b₁ k) (b₁ (k + 1)))
  obtain ⟨b₂, hP, hQ⟩ := Leslie.dep_choice
    (P := fun k w₂ => Prog.World R (b₁ k) w₂ ∧ (k = 0 → I₂ w₂.2))
    (Q := fun k w₂ w₂' => ((M.toSpec h₂ I₂).next w₂ w₂' ∨ w₂' = w₂) ∧
      ∀ l, pick k = some l → M.step h₂ l w₂ w₂')
    (by
      obtain ⟨t₂, hi, hr⟩ := hI _ hb.1.1.2
      exact ⟨((b₁ 0).1, t₂), ⟨rfl, hr⟩, fun _ => hi⟩)
    (fun k w₂ ⟨hR, _⟩ => by
      cases hpk : pick k with
      | some l =>
        obtain ⟨hlm, ⟨hs, -⟩, -⟩ := hp k l hpk
        obtain ⟨w₂', hs₂, hR'⟩ := step_sim M hh l hR hs
        refine ⟨w₂', ⟨Or.inl ((toSpec_next M h₂ I₂ _ _).2 ⟨l, hlm, hs₂⟩), ?_⟩, hR',
          fun h => absurd h (Nat.succ_ne_zero k)⟩
        intro l' hl'; cases hl'; exact hs₂
      | none =>
        rcases hb.1.2 k with hn | heq
        · obtain ⟨l, hl, hs⟩ := (toSpec_next M h₁ I₁ _ _).1 hn
          obtain ⟨w₂', hs₂, hR'⟩ := step_sim M hh l hR hs
          exact ⟨w₂', ⟨Or.inl ((toSpec_next M h₂ I₂ _ _).2 ⟨l, hl, hs₂⟩), fun _ h => nomatch h⟩,
            hR', fun h => absurd h (Nat.succ_ne_zero k)⟩
        · exact ⟨w₂, ⟨Or.inr rfl, fun _ h => nomatch h⟩, heq ▸ hR,
            fun h => absurd h (Nat.succ_ne_zero k)⟩)
  have hR : ∀ k, Prog.World R (b₁ k) (b₂ k) := fun k => (hP k).1
  -- A label `b₁` takes visibly infinitely often is scheduled, so taken by `b₂`, as often.
  have hstep : ∀ l, l ∈ M.labels →
      (∀ k, ∃ m, m ≥ k ∧ NonStutterStep (Lentil.angle v₁ (M.step h₁ l)) (b₁ m) (b₁ (m + 1))) →
      ∀ k, ∃ m, m ≥ k ∧ NonStutterStep (Lentil.angle v₂ (M.step h₂ l)) (b₂ m) (b₂ (m + 1)) := by
    intro l hlm hinf k
    obtain ⟨m, hm, hpm⟩ := hfair l hlm hinf k
    obtain ⟨-, ⟨-, hne⟩, -⟩ := hp m l hpm
    have hne' : v₂ (b₂ (m + 1)) ≠ v₂ (b₂ m) := by
      rw [← hv _ _ (hR (m + 1)), ← hv _ _ (hR m)]; exact hne
    exact ⟨m, hm, ⟨(hQ m).2 l hpm, hne'⟩, fun h => hne' (h ▸ rfl)⟩
  -- Disabled for `b₁` is disabled for `b₂`.
  have hdis : ∀ l, M.Reflects R h₁ h₂ v₁ v₂ Inv l → ∀ k,
      ¬ Enabled (Lentil.angle v₁ (M.step h₁ l)) (b₁ k) →
      ¬ Enabled (Lentil.angle v₂ (M.step h₂ l)) (b₂ k) :=
    fun l hr k hn he => hn (hr _ _ (hinv k) (hR k) he)
  refine ⟨b₂, ⟨⟨⟨?_, (hP 0).2 rfl⟩, fun k => (hQ k).1⟩, fun l hwl => ?_, fun l hsl => ?_⟩, hR⟩
  · rw [← (hP 0).1.1]; exact hb.1.1.1
  · rcases hb.2.1 l hwl with h | h
    · exact Or.inl fun k => (h k).imp fun m ⟨hm, hn⟩ => ⟨hm, hdis l (hr l (Or.inl hwl)) m hn⟩
    · exact Or.inr (hstep l (hl l (Or.inl hwl)) h)
  · rcases hb.2.2 l hsl with ⟨k, h⟩ | h
    · exact Or.inl ⟨k, fun m hm => hdis l (hr l (Or.inr hsl)) m (h m hm)⟩
    · exact Or.inr (hstep l (hl l (Or.inr hsl)) h)

/-- **Enabledness is reflected when the simulation also runs the other way** (the driver covers
the model on good outcomes), at every world. -/
theorem reflect_of_hsim {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {v₁ : ρ × τ₁ → V} {v₂ : ρ × τ₂ → V} (M : EModel E ρ ε Lab)
    (hb : Prog.HSim (fun t₂ t₁ => R t₁ t₂) h₂ h₁)
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂) (Inv : ρ × τ₁ → Prop) (l : Lab) :
    M.Reflects R h₁ h₂ v₁ v₂ Inv l := by
  rintro w₁ w₂ - hR ⟨w₂', ⟨hs, hne⟩, -⟩
  obtain ⟨w₁', hs₁, hR'⟩ := step_sim M hb l (w₁ := w₂) (w₂ := w₁) ⟨hR.1.symm, hR.2⟩ hs
  have hR'' : Prog.World R w₁' w₂' := ⟨hR'.1.symm, hR'.2⟩
  have hne' : v₁ w₁' ≠ v₁ w₁ := by rw [hv _ _ hR'', hv _ _ hR]; exact hne
  exact ⟨w₁', ⟨hs₁, hne'⟩, fun h => hne' (h ▸ rfl)⟩

/-- **Observation properties transfer.** Whatever holds of the observations of every fair
behaviour of `M[h₂]` (the model) holds of those of every fair behaviour of `M[h₁]` (say, a
driver). Without fairness, `obs_subst_safety` needs no side condition at all. -/
theorem obs_subst {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {v₁ : ρ × τ₁ → V}
    {v₂ : ρ × τ₂ → V} {wf sf : Lab → Prop} {Inv : ρ × τ₁ → Prop} (M : EModel E ρ ε Lab)
    (hh : Prog.HSim R h₁ h₂) (hl : ∀ l, wf l ∨ sf l → l ∈ M.labels)
    (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂)
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂)
    (hr : ∀ l, wf l ∨ sf l → M.Reflects R h₁ h₂ v₁ v₂ Inv l)
    (Φ : Behavior V → Prop) (hΦ : ∀ b₂, M.Fair h₂ I₂ v₂ wf sf b₂ → Φ (fun k => v₂ (b₂ k)))
    {b₁ : Behavior (ρ × τ₁)} (hb : M.Fair h₁ I₁ v₁ wf sf b₁) (hinv : ∀ k, Inv (b₁ k)) :
    Φ (fun k => v₁ (b₁ k)) := by
  obtain ⟨b₂, hf, hR⟩ := fair_subst M hh hl hI hv hr hb hinv
  have : (fun k => v₁ (b₁ k)) = fun k => v₂ (b₂ k) := funext fun k => hv _ _ (hR k)
  rw [this]
  exact hΦ b₂ hf

/-- **Bisimilar handlers have the same fair observed behaviours.** -/
theorem fair_obs_eq {V : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} {v₁ : ρ × τ₁ → V}
    {v₂ : ρ × τ₂ → V} {wf sf : Lab → Prop} (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂)
    (hb : Prog.HSim (fun t₂ t₁ => R t₁ t₂) h₂ h₁) (hl : ∀ l, wf l ∨ sf l → l ∈ M.labels)
    (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂) (hI' : ∀ t₂, I₂ t₂ → ∃ t₁, I₁ t₁ ∧ R t₁ t₂)
    (hv : ∀ w₁ w₂, Prog.World R w₁ w₂ → v₁ w₁ = v₂ w₂) (o : Behavior V) :
    (∃ b₁, M.Fair h₁ I₁ v₁ wf sf b₁ ∧ o = fun k => v₁ (b₁ k)) ↔
      ∃ b₂, M.Fair h₂ I₂ v₂ wf sf b₂ ∧ o = fun k => v₂ (b₂ k) := by
  have hv' : ∀ w₂ w₁, Prog.World (fun t₂ t₁ => R t₁ t₂) w₂ w₁ → v₂ w₂ = v₁ w₁ :=
    fun w₂ w₁ h => (hv w₁ w₂ ⟨h.1.symm, h.2⟩).symm
  constructor
  · rintro ⟨b₁, hb₁, rfl⟩
    obtain ⟨b₂, hb₂, hR⟩ := fair_subst M hh hl hI hv
      (fun l _ => reflect_of_hsim M hb hv (fun _ => True) l) hb₁ (fun _ => trivial)
    exact ⟨b₂, hb₂, funext fun k => hv _ _ (hR k)⟩
  · rintro ⟨b₂, hb₂, rfl⟩
    obtain ⟨b₁, hb₁, hR⟩ := fair_subst M hb hl hI' hv'
      (fun l _ => reflect_of_hsim M hh hv' (fun _ => True) l) hb₂ (fun _ => trivial)
    exact ⟨b₁, hb₁, funext fun k => hv' _ _ (hR k)⟩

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

/-! ## Errors -/

/-- A failing step of `M[h₁]` is matched by a failing step of `M[h₂]`. -/
theorem errs_sim {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂) (hE : Prog.ESimW R h₁ h₂) (l : Lab)
    {w₁ : ρ × τ₁} {w₂ : ρ × τ₂} (hR : Prog.World R w₁ w₂) (h : (M.bound h₁ l).Errs w₁) :
    (M.bound h₂ l).Errs w₂ := by
  obtain ⟨e, w₁', hr⟩ := h
  obtain ⟨tr, htr⟩ := (Prog.run_handle _ _ _ _).1 hr
  rcases Prog.runL_sim_w (Prog.hsim_world hh) (Prog.esimW_world hE) htr _ _
    (Prog.psim_world R _) hR with ⟨o₂, ho₂, he, -⟩ | ⟨-, tr', e', w₂', h⟩
  · cases o₂ with
    | ok _ _ => cases he
    | err e₂ w₂' => exact ⟨e₂, w₂', (Prog.run_handle _ _ _ _).2 ⟨tr, ho₂⟩⟩
  · exact ⟨e', w₂', (Prog.run_handle _ _ _ _).2 ⟨tr', h⟩⟩

/-- **Freedom from errors transfers** when failures simulate too: if no behaviour of the model
`M[h₂]` reaches an error, no behaviour of the driver `M[h₁]` does (`Prog.ESimW`: the driver fails
only where the model can). -/
theorem errFree_subst {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    {I₁ : τ₁ → Prop} {I₂ : τ₂ → Prop} (M : EModel E ρ ε Lab) (hh : Prog.HSim R h₁ h₂)
    (hE : Prog.ESimW R h₁ h₂) (hI : ∀ t₁, I₁ t₁ → ∃ t₂, I₂ t₂ ∧ R t₁ t₂)
    (hsafe : ∀ b₂, (M.toSpec h₂ I₂).IsBehavior b₂ → ∀ k, (M.toSpec h₂ I₂).ErrFree (b₂ k))
    {b₁ : Behavior (ρ × τ₁)} (hb : (M.toSpec h₁ I₁).IsBehavior b₁) :
    ∀ k, (M.toSpec h₁ I₁).ErrFree (b₁ k) := by
  obtain ⟨b₂, hb₂, hR⟩ := behaviour_subst M hh hI hb
  intro k a ha herr
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
  exact hsafe b₂ hb₂ k _ (List.mem_map.2 ⟨l, hl, rfl⟩) (errs_sim M hh hE l (hR k) herr)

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

theorem goModel_step_ok (w w' : Bool × Unit) : goModel.step goOk () w w' ↔ w' = (true, ()) :=
  goModel_step_pure rfl w w'

theorem goModel_step_stuck (w w' : Bool × Unit) : ¬ goModel.step goStuck () w w' := by
  simp only [step, bound, goModel, Prog.inWorld, Prog.lift, Prog.handle, Handler.at, goStuck,
    Act.toTransition, Act.run_bind, Act.run_zoom, Act.run_pick]
  rintro ⟨_, ⟨_, _, ⟨_, ⟨_, hx, _⟩, _⟩, _⟩ | ⟨_, _, ⟨_, ⟨_, hx, _⟩, _⟩, _⟩⟩ <;> exact absurd hx (List.not_mem_nil)

/-- **`fair_subst` needs `Reflects`.** A handler that is blocked simulates every handler
(`HSim` is about good outcomes) through `Eq`, and its fair behaviour stays at
`false`; under the model's handler every fair behaviour sets the flag. -/
theorem fair_subst_needs_reflect :
    Prog.HSim Eq goStuck goOk ∧
      goModel.Fair goStuck (fun _ => True) Prod.fst (fun _ => True) (fun _ => False)
        (fun _ => (false, ())) ∧
      (∀ b₂, goModel.Fair goOk (fun _ => True) Prod.fst (fun _ => True) (fun _ => False) b₂ →
        ∃ k, (b₂ k).1 = true) := by
  refine ⟨?_, ⟨⟨⟨rfl, trivial⟩, fun _ => Or.inr rfl⟩,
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

/-! ## Fair labels must be the model's labels -/

inductive AB : Type → Type where
  | a : AB Unit
  | b : AB Unit

/-- label `false`: `a` then toggle; label `true`: `b` then toggle. Only `false` is in `labels`. -/
def tog : EModel AB Bool Empty Bool where
  init _ := True
  labels := [false]
  acts l := .bind (.op (if l then .b else .a)) fun _ => .act (Act.modify not)

def togOk : Handler AB Unit Empty := fun _ c => match c with | .a => Act.pure () | .b => Act.pure ()
/-- `a` keeps the flag, `b` raises it. -/
def togFlag : Handler AB Bool Empty := fun _ c => match c with | .a => Act.pure () | .b => Act.set true

theorem tog_step {τ : Type} (h : Handler AB τ Empty) (l : Bool) (w w' : Bool × τ) :
    tog.step h l w w' ↔
      ∃ t', (h Unit (if l then .b else .a)).Run w.2 (.ok () t') ∧ w' = (!w.1, t') := by
  simp only [step, bound, tog, Prog.inWorld, Prog.lift, Prog.handle, Handler.at,
    Act.toTransition, Act.run_bind, Act.run_zoom, Act.modify, Act.run_det]
  constructor
  · rintro ⟨_, ⟨_, _, ⟨o, ho, he⟩, ⟨o', rfl, he'⟩⟩ | ⟨e, _⟩⟩
    · cases o with
      | err e _ => exact e.elim
      | ok u t' =>
        simp only [Out.mapState, Out.ok.injEq, Lens.snd, Lens.fst] at he he'
        obtain ⟨-, rfl⟩ := he
        exact ⟨t', ho, he'.2⟩
    · exact e.elim
  · rintro ⟨t', ho, rfl⟩
    exact ⟨(), Or.inl ⟨(), (w.1, t'), ⟨.ok () t', ho, rfl⟩, ⟨_, rfl, rfl⟩⟩⟩

theorem tog_step₁ (l : Bool) (w w' : Bool × Unit) : tog.step togOk l w w' ↔ w' = (!w.1, ()) := by
  rw [tog_step]
  cases l <;> simp [togOk, Act.run_pure] <;> exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

theorem tog_step₂f (w w' : Bool × Bool) : tog.step togFlag false w w' ↔ w' = (!w.1, w.2) := by
  rw [tog_step]; simp [togFlag, Act.run_pure]

theorem tog_step₂t (w w' : Bool × Bool) : tog.step togFlag true w w' ↔ w' = (!w.1, true) := by
  rw [tog_step]; simp [togFlag, Act.run_set]

def togB : Behavior (Bool × Unit) := fun k => (k % 2 == 1, ())

theorem togB_step (k : Nat) : togB (k + 1) = (!(togB k).1, ()) := by
  simp only [togB, Prod.mk.injEq, and_true]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [Nat.add_mod, h]

/-- **`fair_subst` needs its fair labels among the model's.** Label `true` is fair but not in
`labels`: every other hypothesis holds, the `togOk` behaviour is fair for every label (it takes
`false`, whose steps are also `true` steps under `togOk`), and no behaviour of the model under
`togFlag` is fair. -/
theorem fair_subst_needs_labels :
    Prog.HSim (fun _ _ => True) togOk togFlag ∧
    (∀ _t₁ : Unit, True → ∃ t₂ : Bool, t₂ = false ∧ True) ∧
    (∀ l, tog.Reflects (fun _ _ => True) togOk togFlag Prod.fst Prod.fst (fun _ => True) l) ∧
    tog.Fair togOk (fun _ => True) Prod.fst (fun _ => True) (fun _ => False) togB ∧
    ¬ ∃ b₂, tog.Fair togFlag (· = false) Prod.fst (fun _ => True) (fun _ => False) b₂ := by
  refine ⟨?_, fun _ _ => ⟨false, rfl, trivial⟩, ?_, ⟨⟨⟨trivial, trivial⟩, fun k => Or.inl ?_⟩,
    fun l _ => Or.inr fun k => ⟨k, Nat.le_refl _, ?_⟩, fun _ h => h.elim⟩, ?_⟩
  · intro β c s₁ s₂ b s₁' _ _
    cases c
    · exact ⟨s₂, Act.run_pure.2 rfl, trivial⟩
    · exact ⟨true, Act.run_set.2 rfl, trivial⟩
  · rintro l w₁ w₂ - - -
    refine ⟨(!w₁.1, ()), ⟨(tog_step₁ l _ _).2 rfl, by simp⟩, fun h => ?_⟩
    have := congrArg Prod.fst h; simp at this
  · exact (toSpec_next tog togOk _ _ _).2 ⟨false, List.mem_singleton.2 rfl, (tog_step₁ _ _ _).2 (togB_step k)⟩
  · refine ⟨⟨(tog_step₁ l _ _).2 (togB_step k), ?_⟩, fun h => ?_⟩
    · rw [togB_step]; simp
    · have := congrArg Prod.fst h; rw [togB_step] at this; simp at this
  · rintro ⟨b₂, ⟨⟨⟨-, h0⟩, hn⟩, hwf, -⟩⟩
    have hf : ∀ k, (b₂ k).2 = false := by
      intro k
      induction k with
      | zero => exact h0
      | succ n ih =>
        rcases hn n with hs | heq
        · obtain ⟨l, hl, hs⟩ := (toSpec_next tog togFlag _ _ _).1 hs
          cases List.mem_singleton.1 hl
          rw [(tog_step₂f _ _).1 hs]; exact ih
        · rw [heq]; exact ih
    rcases hwf true trivial with h | h
    · obtain ⟨m, -, hne⟩ := h 0
      refine hne ⟨(!(b₂ m).1, true), ⟨(tog_step₂t _ _).2 rfl, by simp⟩, fun h => ?_⟩
      have := congrArg Prod.fst h; simp at this
    · obtain ⟨m, -, ⟨hs, -⟩, -⟩ := h 0
      have := (tog_step₂t _ _).1 hs
      have h2 := hf (m + 1)
      rw [this] at h2; cases h2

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

/-! ## Binding is substitution

The three theorems of this section (`handle_inline`, `closed_handle`, `toSpec_inline`) are
definitional unfoldings. `inline` and `handle` are the same fold over `Prog`, so each proof is
`rfl` or `simp` with the definitions, and each statement holds of any definition of `handle`: a
`handle` that runs every operation twice satisfies `handle_inline` with the matching `inline`
(`Examples.ConservativeMutants.handle2_inline`). They say that binding commutes with inlining,
not that `handle` is the intended meaning of binding.

The statement against another representation is `Source.source_handle` in
`EffectConservative.lean`: for a term of the source calculus, the runs of the handled
translation are the runs of `Source.SEval`, a big-step semantics with environments and handles
as values that mentions neither `Prog` nor `handle`. It is `Source.adequacy` without the logs,
composed with `Prog.run_handle`; `Source.source_fail` adds the state a failing run leaves.
`SEval` was written by the same authors and shares `Act.Run` and `Act.zoom` with `handle`.
`Examples/ConservativeMutants.lean` refutes five wrong variants of `handle` and `Handler.at`
against the two statements, and has one that passes both (`handleShape`, wrong only outside
the image of `Source.trans`): the statements cover models whose actions are source terms
(`EModel.ofSource`) and no other. The hypothesis is `Source.WT`: the term does not alias the
live handle. `instance_enabled_not_distributive` below shows what aliasing costs where nothing
forbids it. -/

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

/-- **Binding is substitution** (a definitional unfolding). The inlined program means the same
under every handler of its own signature, and that meaning is the handled program's. -/
theorem handle_inline (h : Handler E σ ε) (h' : Handler F σ ε) :
    ∀ {α : Type} (x : Prog E σ ε α), handle h' (inline h x) = handle h x
  | _, .act _ => rfl
  | _, .op _ => rfl
  | _, .bind x f => by
      simp only [inline, handle, handle_inline h h' x, handle_inline h h' (f _)]
  | _, .loop k a => by
      simp only [inline, handle, handle_inline h h' (k _)]

/-- **A program with no operations means the same under every handler** (a definitional
unfolding: `handle` reads the handler at `op` only). -/
theorem closed_handle (h₁ h₂ : Handler NoOps σ ε) :
    ∀ {α : Type} (x : Prog NoOps σ ε α), handle h₁ x = handle h₂ x
  | _, .act _ => rfl
  | _, .op c => nomatch c
  | _, .bind x f => by simp only [handle, closed_handle h₁ h₂ x, closed_handle h₁ h₂ (f _)]
  | _, .loop k a => by simp only [handle, closed_handle h₁ h₂ (k _)]

end Prog

namespace EModel

variable {E : Type → Type} {ρ ε Lab τ : Type}

/-- **Conservativity, as substitution** (a definitional unfolding, by `handle_inline`). `M[h]`
is, as a `Spec`, the spec whose actions are the inlined programs (no operations left) read
under any handler of the empty signature. For the statement against the source semantics, for
models whose actions are source terms, see `EModel.ofSource_isBehavior` in
`EffectConservative.lean`. -/
theorem toSpec_inline (M : EModel E ρ ε Lab) (h : Handler E τ ε) (I : τ → Prop)
    (h' : Handler NoOps (ρ × τ) ε) :
    M.toSpec h I = Spec.mk (fun w => M.init w.1 ∧ I w.2) (M.labels.map fun l =>
      Prog.handle h' (Prog.inline (Handler.at (Lens.snd ρ τ) h) (Prog.inWorld τ (M.acts l)))) := by
  simp only [toSpec, Prog.handle_inline]
  rfl

/-- **TLA+ `INSTANCE` does not distribute over `ENABLED`** (Specifying Systems, Section 17.8,
p. 336, the module with `C ≜ B(A)`). Module `N` has variables `u, v`, `A ≜ u' = u ∧ v' ≠ v`,
`B(d) ≜ ENABLED d`, `C ≜ B(A)`; `I ≜ INSTANCE N WITH u ← x, v ← x`. Instantiation renames the
primes bound by `ENABLED` before substituting, so `I!C` is `ENABLED` of `A` at `(x, x)`, which
holds; `I!B(I!A)` is `ENABLED` of `A` substituted, `x' = x ∧ x' ≠ x`, which does not. So
inlining a definition and instantiating do not commute in TLA+, and neither do `WF` and `SF`,
which are defined from `ENABLED`. In Vrai the workload cannot alias the handler's state (the
world is a product), binding is inlining on the nose (`toSpec_inline`), and `ENABLED` is
computed on the bound spec. The source calculus has no product to rely on, so the same
separation is the hypothesis `Source.WT` of `Source.source_handle`
(`EffectConservative.lean`): the live handle is used linearly and no data position reads it. -/
theorem instance_enabled_not_distributive (x : Nat) :
    let A : Nat × Nat → Nat × Nat → Prop := fun s t => t.1 = s.1 ∧ t.2 ≠ s.2
    -- `I!C`: `ENABLED A` in `N`, then `u, v ← x`.
    (∃ t, A (x, x) t) ∧
    -- `I!B(I!A)`: `u, v ← x` in `A`, then `ENABLED`.
    ¬ ∃ x', A (x, x) (x', x') :=
  ⟨⟨(x, x + 1), rfl, by simp⟩, fun ⟨_, h1, h2⟩ => h2 h1⟩

/-- **A context that uses an action negatively is not monotone.** With
`C A s s' := ¬ ENABLED A ∧ s' = s + 1`, `⊥ ⊆ ⊤` but `C ⊥` has a step `C ⊤` lacks. TLA+ lets a
defined higher-order operator use an action parameter this way, with no polarity discipline. A
`Prog` uses an operation only by running it, so safety substitution (`behaviour_subst`) holds for
every model; `ENABLED` returns negatively only through fairness, where `Reflects` is the price
(`fair_subst_needs_reflect`). -/
theorem negative_context_not_monotone :
    let C : (Nat → Nat → Prop) → Nat → Nat → Prop := fun A s s' => (¬ ∃ t, A s t) ∧ s' = s + 1
    (∀ s s', (fun _ _ => False : Nat → Nat → Prop) s s' → (fun _ _ => True : Nat → Nat → Prop) s s') ∧
      C (fun _ _ => False) 0 1 ∧ ¬ C (fun _ _ => True) 0 1 :=
  ⟨fun _ _ h => h.elim, ⟨fun ⟨_, h⟩ => h, rfl⟩, fun ⟨h, _⟩ => h ⟨0, trivial⟩⟩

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
