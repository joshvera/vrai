import Composed.Act

/-!
# Veil's actions in the step layer

Veil (verse-lab/veil b1128cc5, Lean 4.35) and Loom cannot be imported on Lean 4.36, so this
file transcribes their definitions at Veil's instance and proves theorems about the
transcription. Loom is cited at 78928ab, the vendored commit; Veil pins Loom dc269f2, whose
`NonDetT'` has the same three constructors and the same two `wp`s.

* `ExecM ρ σ α` is `VeilExecM m ρ σ α = ReaderT ρ (ExceptT Int (StateT σ DivM)) α`
  (`Veil/Frontend/DSL/Action/Semantics/Definitions.lean:56`), unfolded to a function. `DivM` is
  Loom's (`Loom/MonadAlgebras/Instances/Basic.lean:18-20`).
* `Prog ρ σ α` is `VeilM m ρ σ α = NonDetT (VeilExecM m ρ σ) α` (`Definitions.lean:58`;
  `Loom/MonadAlgebras/NonDetT'/Basic.lean:14-17`). It has choice and no loop: a loop is a base
  computation, which can return `DivM.div`.
* `wpD hd D` is `DemonicChoice.NonDetT.wp` (`NonDetT'/Basic.lean:69-72`) and `wpAng hd D` is
  `AngelicChoice.NonDetT.wp` (`154-157`), over the base monad's `wp`: the reader passes `ρ`
  (`Instances/ReaderT.lean:8`), an exception `e` has postcondition `hd e` whatever the state
  (`Instances/ExceptT.lean:17-22`), the state is threaded (`Instances/StateT.lean:8`), and
  `DivM.div` has postcondition `D`: `True` under `PartialCorrectness` and `False` under
  `TotalCorrectness` (`Instances/Basic.lean:61-65, 96-100`).
* Veil's four readings (`Definitions.lean:153-198`) are instances: `DemonSucc` is
  `wpD (fun _ => True) True`, `DemonFail` is `wpD (fun _ => False) True`, `IgnoreEx hd` is
  `wpD hd True`, and `AngelFail` is `wpAng (fun _ => False) False`.

The image `ofVeil r x` fixes the read-only theory `r`, maps an exception to an error outcome
in the state the computation left, and maps `DivM.div` to the loop that never ends. With that
image every one of Veil's readings is the step layer's, with no side condition:

* `wpD_iff`: Veil's demonic `wp` with divergence postcondition `D` is `(Diverges → D) ∧ wlp`
  with error postcondition `hd`. So `DemonSucc`, `DemonFail` and `IgnoreEx hd` (`D = True`) are
  `wlp` (`wpD_true_iff`), and the demonic total reading (`D = False`) is `wp`
  (`wpD_false_iff`).
* `wpAng_iff`: `AngelFail` is the angelic `wpA` in which errors fail.
* `toTransition_iff`, `enabled_iff`: `VeilM.toTransition` and `VeilM.enabled` are the step
  layer's `toTransition` and enabledness.
* `toTransitionDerived_iff`: Veil's derived form, the complement of a demonic `wp`, is the same
  relation; in the step layer this is `wlp_iff_not_wpA`.
* `operational_iff`: `VeilExecM.operational` is `Run` on base computations.

No rollback or no-exception condition is needed: no reading observes the state of an
exception, because `hd` takes only the exception. A choice with no witness is a miracle on
both sides (Loom's demonic `wp` has no fallback, unlike Velvet's), so the image needs no map
to `fail`. What does not hold is stronger than Veil claims:

* `demonFail_not_total`: a `DemonFail` triple does not give total correctness. Divergence
  satisfies it, as it satisfies `wlp` and not `wp`.
* `exception_keeps_state`: an exception does not roll the state back in
  `VeilExecM.operational`, whatever the comment at `Definitions.lean:142-151` says. Atomicity
  holds for transitions only because an exception is no transition.
-/

namespace Composed.Veil

/-- Transcribed: Loom's `DivM`, `Loom/MonadAlgebras/Instances/Basic.lean:18-20`. -/
inductive DivM (α : Type) where
  | res (x : α) : DivM α
  | div : DivM α

/-- Transcribed: `VeilExecM m ρ σ α`, `Definitions.lean:56`, unfolded. -/
abbrev ExecM (ρ σ α : Type) := ρ → σ → DivM (Except Int α × σ)

/-- Transcribed: `VeilM m ρ σ α = NonDetT (VeilExecM m ρ σ) α`, `Definitions.lean:58` and
`Loom/MonadAlgebras/NonDetT'/Basic.lean:14-17`. -/
inductive Prog (ρ σ α : Type) : Type 1 where
  | pure (a : α) : Prog ρ σ α
  | vis {β : Type} (c : ExecM ρ σ β) (f : β → Prog ρ σ α) : Prog ρ σ α
  | pickCont (τ : Type) (p : τ → Prop) (f : τ → Prog ρ σ α) : Prog ρ σ α

variable {ρ σ α β : Type}

/-- `ExceptT`'s part of the base `wp`: the handler decides an exception
(`Loom/MonadAlgebras/Instances/ExceptT.lean:17-22`). -/
def exceptPost (hd : Int → Prop) (P : β → Prop) : Except Int β → Prop
  | .ok b => P b
  | .error e => hd e

/-- The base monad's `wp` on a result: `D` for divergence
(`Loom/MonadAlgebras/Instances/Basic.lean:61-65, 96-100`). -/
def basePost (hd : Int → Prop) (D : Prop) (P : β → σ → Prop) : DivM (Except Int β × σ) → Prop
  | .div => D
  | .res p => exceptPost hd (fun b => P b p.2) p.1

/-- Transcribed: `DemonicChoice.NonDetT.wp`, `NonDetT'/Basic.lean:69-72`. A choice with no
witness satisfies it: there is no fallback, unlike Velvet's. -/
def wpD (hd : Int → Prop) (D : Prop) : Prog ρ σ α → (α → ρ → σ → Prop) → ρ → σ → Prop
  | .pure a, Q, r, s => Q a r s
  | .vis c f, Q, r, s => basePost hd D (fun b s' => wpD hd D (f b) Q r s') (c r s)
  | .pickCont _ p f, Q, r, s => ∀ a, p a → wpD hd D (f a) Q r s

/-- Transcribed: `AngelicChoice.NonDetT.wp`, `NonDetT'/Basic.lean:154-157`. -/
def wpAng (hd : Int → Prop) (D : Prop) : Prog ρ σ α → (α → ρ → σ → Prop) → ρ → σ → Prop
  | .pure a, Q, r, s => Q a r s
  | .vis c f, Q, r, s => basePost hd D (fun b s' => wpAng hd D (f b) Q r s') (c r s)
  | .pickCont _ p f, Q, r, s => ∃ a, p a ∧ wpAng hd D (f a) Q r s

/-- Transcribed: `VeilM.toTransition`, `Definitions.lean:247-250`: an `AngelFail` triple from
`(r₀, s₀)` to `(r₀, s₁)`. -/
def toTransition (x : Prog ρ σ α) (r₀ : ρ) (s₀ s₁ : σ) : Prop :=
  ∀ r s, r = r₀ ∧ s = s₀ →
    wpAng (fun _ => False) False x (fun _ r s => r = r₀ ∧ s = s₁) r s

/-- Transcribed: `VeilM.enabled`, `Definitions.lean:227-228`. -/
def enabled (x : Prog ρ σ α) (r : ρ) (s : σ) : Prop :=
  wpAng (fun _ => False) False x (fun _ _ _ => True) r s

/-- Transcribed: `VeilM.toTransitionDerived`, `Definitions.lean:307-312`, with
`Cont.inv c post` read as the complement of `c` at the complement of `post`, as
`VeilM.enabledDerived` (`230-232`) spells it out. -/
def toTransitionDerived (x : Prog ρ σ α) (r₀ : ρ) (s₀ s₁ : σ) : Prop :=
  ¬ wpD (fun _ => True) True x (fun _ r s => ¬ (r = r₀ ∧ s = s₁)) r₀ s₀

/-- Transcribed: `VeilExecM.operational`, `Definitions.lean:276-280`. -/
def operational (c : ExecM ρ σ α) (r₀ : ρ) (s₀ s₁ : σ) (res : Except Int α) : Prop :=
  match c r₀ s₀ with
  | .div => False
  | .res p => res = p.1 ∧ p.2 = s₁

/-- The outcome of a base computation that returns. -/
def resOut : Except Int β × σ → Out σ Int β
  | (.ok b, s) => .ok b s
  | (.error e, s) => .err e s

/-- The image of a base computation's result: divergence is the loop that never ends, and an
exception is an error in the state the computation left. -/
def baseOf : DivM (Except Int β × σ) → Act σ Int β
  | .div => Act.diverge
  | .res p => Act.det fun _ => resOut p

/-- The image of a base computation, with the theory already applied. -/
def base (c : σ → DivM (Except Int β × σ)) : Act σ Int β :=
  Act.bind Act.get fun s => baseOf (c s)

/-- The image of a Veil action in the step layer, at theory `r`. -/
def ofVeil (r : ρ) : Prog ρ σ α → Act σ Int α
  | .pure a => Act.pure a
  | .vis c f => Act.bind (base (c r)) fun b => ofVeil r (f b)
  | .pickCont _ p f => Act.bind (Act.pick (.pred p)) fun a => ofVeil r (f a)

section pieces
variable {hd : Int → Prop} {s : σ}

theorem basePost_congr {D : Prop} {P P' : β → σ → Prop} {y : DivM (Except Int β × σ)}
    (h : ∀ b t, P b t ↔ P' b t) : basePost hd D P y ↔ basePost hd D P' y := by
  cases y with
  | div => exact Iff.rfl
  | res p =>
    cases p with
    | mk x t =>
      cases x with
      | ok b => exact h b t
      | error e => exact Iff.rfl

theorem wlp_baseOf {y : DivM (Except Int β × σ)} {P : β → σ → Prop} :
    (baseOf y).wlp P (fun e _ => hd e) s ↔ basePost hd True P y := by
  cases y with
  | div => exact ⟨fun _ => True.intro, fun _ o ho => absurd ho Act.not_run_diverge⟩
  | res p =>
    cases p with
    | mk x t =>
      cases x with
      | ok b => exact Act.wlp_det
      | error e => exact Act.wlp_det

theorem wp_baseOf {y : DivM (Except Int β × σ)} {P : β → σ → Prop} :
    (baseOf y).wp P (fun e _ => hd e) s ↔ basePost hd False P y := by
  cases y with
  | div =>
    constructor
    · intro h
      exact Act.diverges_diverge h.1
    · intro h
      exact False.elim h
  | res p =>
    cases p with
    | mk x t =>
      cases x with
      | ok b => exact Act.wp_det
      | error e => exact Act.wp_det

theorem wpA_baseOf {y : DivM (Except Int β × σ)} {P : β → σ → Prop} :
    (baseOf y).wpA P (fun e _ => hd e) s ↔ basePost hd False P y := by
  cases y with
  | div =>
    constructor
    · intro h
      obtain ⟨o, ho, _⟩ := h
      exact absurd ho Act.not_run_diverge
    · intro h
      exact False.elim h
  | res p =>
    cases p with
    | mk x t =>
      cases x with
      | ok b => exact Act.wpA_det
      | error e => exact Act.wpA_det

theorem wlp_base {c : σ → DivM (Except Int β × σ)} {P : β → σ → Prop} :
    (base c).wlp P (fun e _ => hd e) s ↔ basePost hd True P (c s) :=
  (Act.wlp_bind.trans Act.wlp_get).trans wlp_baseOf

theorem wp_base {c : σ → DivM (Except Int β × σ)} {P : β → σ → Prop} :
    (base c).wp P (fun e _ => hd e) s ↔ basePost hd False P (c s) :=
  (Act.wp_bind.trans Act.wp_get).trans wp_baseOf

theorem wpA_base {c : σ → DivM (Except Int β × σ)} {P : β → σ → Prop} :
    (base c).wpA P (fun e _ => hd e) s ↔ basePost hd False P (c s) :=
  (Act.wpA_bind.trans Act.wpA_get).trans wpA_baseOf

end pieces

/-- **Veil's demonic readings with divergence allowed.** `DemonSucc` (`hd = fun _ => True`),
`DemonFail` (`hd = fun _ => False`) and `IgnoreEx hd` are the step layer's `wlp` with error
postcondition `hd`. -/
theorem wpD_true_iff (hd : Int → Prop) :
    ∀ (x : Prog ρ σ α) (Q : α → ρ → σ → Prop) (r : ρ) (s : σ),
      wpD hd True x Q r s ↔ (ofVeil r x).wlp (fun a t => Q a r t) (fun e _ => hd e) s := by
  intro x
  induction x with
  | pure a =>
    intro Q r s
    exact ⟨fun h => Act.wlp_pure.2 h,
      fun h => (Act.wlp_pure (b := a) (Q := fun a t => Q a r t) (E := fun e _ => hd e)
        (s := s)).1 h⟩
  | vis c f ih =>
    intro Q r s
    show basePost hd True (fun b s' => wpD hd True (f b) Q r s') (c r s) ↔
      (Act.bind (base (c r)) fun b => ofVeil r (f b)).wlp
        (fun a t => Q a r t) (fun e _ => hd e) s
    exact (basePost_congr (fun b t => ih b Q r t)).trans (Act.wlp_bind.trans wlp_base).symm
  | pickCont τ p f ih =>
    intro Q r s
    show (∀ a, p a → wpD hd True (f a) Q r s) ↔
      (Act.bind (Act.pick (.pred p)) fun a => ofVeil r (f a)).wlp
        (fun a t => Q a r t) (fun e _ => hd e) s
    exact ⟨fun h => Act.wlp_bind.2 (Act.wlp_pick.2 (fun a ha => (ih a Q r s).1 (h a ha))),
      fun h a ha => (ih a Q r s).2 (Act.wlp_pick.1 (Act.wlp_bind.1 h) a ha)⟩

/-- **Veil's demonic reading with divergence forbidden** is the step layer's total `wp`. -/
theorem wpD_false_iff (hd : Int → Prop) :
    ∀ (x : Prog ρ σ α) (Q : α → ρ → σ → Prop) (r : ρ) (s : σ),
      wpD hd False x Q r s ↔ (ofVeil r x).wp (fun a t => Q a r t) (fun e _ => hd e) s := by
  intro x
  induction x with
  | pure a =>
    intro Q r s
    exact ⟨fun h => Act.wp_pure.2 h,
      fun h => (Act.wp_pure (b := a) (Q := fun a t => Q a r t) (E := fun e _ => hd e)
        (s := s)).1 h⟩
  | vis c f ih =>
    intro Q r s
    show basePost hd False (fun b s' => wpD hd False (f b) Q r s') (c r s) ↔
      (Act.bind (base (c r)) fun b => ofVeil r (f b)).wp
        (fun a t => Q a r t) (fun e _ => hd e) s
    exact (basePost_congr (fun b t => ih b Q r t)).trans (Act.wp_bind.trans wp_base).symm
  | pickCont τ p f ih =>
    intro Q r s
    show (∀ a, p a → wpD hd False (f a) Q r s) ↔
      (Act.bind (Act.pick (.pred p)) fun a => ofVeil r (f a)).wp
        (fun a t => Q a r t) (fun e _ => hd e) s
    exact ⟨fun h => Act.wp_bind.2 (Act.wp_pick.2 (fun a ha => (ih a Q r s).1 (h a ha))),
      fun h a ha => (ih a Q r s).2 (Act.wp_pick.1 (Act.wp_bind.1 h) a ha)⟩

/-- **Veil's demonic `wp` in the step layer**, at any divergence postcondition `D`: divergence
of the image implies `D`, and every outcome of the image satisfies the postcondition, with
`hd` for an error. -/
theorem wpD_iff (hd : Int → Prop) (D : Prop) (x : Prog ρ σ α) (Q : α → ρ → σ → Prop) (r : ρ)
    (s : σ) :
    wpD hd D x Q r s ↔
      ((ofVeil r x).Diverges s → D) ∧
        (ofVeil r x).wlp (fun a t => Q a r t) (fun e _ => hd e) s := by
  by_cases hD : D
  · have hDT : D = True := propext ⟨fun _ => True.intro, fun _ => hD⟩
    subst hDT
    exact (wpD_true_iff hd x Q r s).trans ⟨fun h => ⟨fun _ => True.intro, h⟩, fun h => h.2⟩
  · have hDF : D = False := propext ⟨hD, False.elim⟩
    subst hDF
    exact (wpD_false_iff hd x Q r s).trans
      ⟨fun h => ⟨fun hd' => hd' h.1, h.2⟩, fun h => ⟨Classical.byContradiction h.1, h.2⟩⟩

/-- **Veil's angelic reading.** `AngelFail` (`hd = fun _ => False`) is the step layer's
angelic `wpA` in which errors fail; divergence fails on both sides. -/
theorem wpAng_iff (hd : Int → Prop) :
    ∀ (x : Prog ρ σ α) (Q : α → ρ → σ → Prop) (r : ρ) (s : σ),
      wpAng hd False x Q r s ↔ (ofVeil r x).wpA (fun a t => Q a r t) (fun e _ => hd e) s := by
  intro x
  induction x with
  | pure a =>
    intro Q r s
    exact ⟨fun h => Act.wpA_pure.2 h,
      fun h => (Act.wpA_pure (b := a) (Q := fun a t => Q a r t) (E := fun e _ => hd e)
        (s := s)).1 h⟩
  | vis c f ih =>
    intro Q r s
    show basePost hd False (fun b s' => wpAng hd False (f b) Q r s') (c r s) ↔
      (Act.bind (base (c r)) fun b => ofVeil r (f b)).wpA
        (fun a t => Q a r t) (fun e _ => hd e) s
    exact (basePost_congr (fun b t => ih b Q r t)).trans (Act.wpA_bind.trans wpA_base).symm
  | pickCont τ p f ih =>
    intro Q r s
    show (∃ a, p a ∧ wpAng hd False (f a) Q r s) ↔
      (Act.bind (Act.pick (.pred p)) fun a => ofVeil r (f a)).wpA
        (fun a t => Q a r t) (fun e _ => hd e) s
    constructor
    · intro h
      obtain ⟨a, ha, h1⟩ := h
      exact Act.wpA_bind.2 (Act.wpA_pick.2 ⟨a, ha, (ih a Q r s).1 h1⟩)
    · intro h
      obtain ⟨a, ha, h1⟩ := Act.wpA_pick.1 (Act.wpA_bind.1 h)
      exact ⟨a, ha, (ih a Q r s).2 h1⟩

/-- **Veil's transition relation is the step layer's.** `VeilM.toTransition x r` is
`toTransition` of the image at theory `r`. -/
theorem toTransition_iff (x : Prog ρ σ α) (r : ρ) (s s' : σ) :
    toTransition x r s s' ↔ (ofVeil r x).toTransition s s' := by
  rw [Act.toTransition_iff_wpA]
  constructor
  · intro h
    have h1 := (wpAng_iff (fun _ => False) x (fun _ r' t => r' = r ∧ t = s') r s).1
      (h r s ⟨rfl, rfl⟩)
    exact Act.wpA_mono (fun _ _ h => h.2) (fun _ _ h => h) h1
  · intro h r' s0 hrs
    obtain ⟨hr, hs⟩ := hrs
    subst hr
    subst hs
    exact (wpAng_iff (fun _ => False) x (fun _ r'' t => r'' = r' ∧ t = s') r' s0).2
      (Act.wpA_mono (fun _ _ h => ⟨rfl, h⟩) (fun _ _ h => h) h)

/-- `VeilM.enabled` is enabledness of the image. -/
theorem enabled_iff (x : Prog ρ σ α) (r : ρ) (s : σ) :
    enabled x r s ↔ ∃ s', (ofVeil r x).toTransition s s' := by
  rw [Act.enabled_iff_wpA]
  exact wpAng_iff (fun _ => False) x (fun _ _ _ => True) r s

/-- Veil's derived transition, the complement of a demonic `wp` in which exceptions succeed,
is the same relation (`VeilM.toTransitionDerived_sound`, `Semantics/Theorems.lean:246-249`). -/
theorem toTransitionDerived_iff (x : Prog ρ σ α) (r : ρ) (s s' : σ) :
    toTransitionDerived x r s s' ↔ (ofVeil r x).toTransition s s' := by
  rw [Act.toTransition_iff_wpA]
  have h1 := wpD_true_iff (fun _ => True) x (fun _ r' t => ¬ (r' = r ∧ t = s')) r s
  have h2 := Act.wlp_iff_not_wpA (x := ofVeil r x)
    (Q := fun _ t => ¬ (r = r ∧ t = s')) (E := fun _ _ => True) (s := s)
  constructor
  · intro h
    have h3 : ¬ ¬ (ofVeil r x).wpA (fun _ t => ¬ ¬ (r = r ∧ t = s')) (fun _ _ => ¬ True) s :=
      fun hn => h (h1.2 (h2.2 hn))
    have h4 := Classical.byContradiction h3
    exact Act.wpA_mono (fun _ _ hq => (Classical.byContradiction hq).2)
      (fun _ _ he => he True.intro) h4
  · intro h hw
    exact (h2.1 (h1.1 hw))
      (Act.wpA_mono (fun _ _ hq hn => hn ⟨rfl, hq⟩) (fun _ _ he => False.elim he) h)

/-- `VeilExecM.operational` is `Run` on the image of a base computation: both keep the state
an exception was raised in. -/
theorem operational_iff (c : ExecM ρ σ α) (r : ρ) (s s' : σ) (res : Except Int α) :
    operational c r s s' res ↔ (base (c r)).Run s (resOut (res, s')) := by
  show (match c r s with
      | .div => False
      | .res p => res = p.1 ∧ p.2 = s') ↔ (Act.bind Act.get fun s => baseOf (c r s)).Run s _
  rw [Act.run_get_bind]
  cases c r s with
  | div => exact ⟨fun h => False.elim h, fun h => absurd h Act.not_run_diverge⟩
  | res p =>
    cases p with
    | mk x t =>
      constructor
      · intro h
        have h' : res = x ∧ t = s' := h
        obtain ⟨h1, h2⟩ := h'
        subst h1
        subst h2
        exact Act.run_det.2 rfl
      · intro h
        have h1 : resOut (res, s') = resOut (x, t) := Act.run_det.1 h
        cases res with
        | ok a =>
          cases x with
          | ok b =>
            have h2 : (Out.ok a s' : Out σ Int α) = Out.ok b t := h1
            cases h2
            exact ⟨rfl, rfl⟩
          | error e =>
            have h2 : (Out.ok a s' : Out σ Int α) = Out.err e t := h1
            cases h2
        | error e =>
          cases x with
          | ok b =>
            have h2 : (Out.err e s' : Out σ Int α) = Out.ok b t := h1
            cases h2
          | error e' =>
            have h2 : (Out.err e s' : Out σ Int α) = Out.err e' t := h1
            cases h2
            exact ⟨rfl, rfl⟩

/-! ## What does not hold -/

/-- A base computation that diverges. -/
def divAct : Prog Unit Unit Unit := Prog.vis (fun _ _ => DivM.div) Prog.pure

/-- **`DemonFail` is not total correctness.** A divergent action satisfies the `DemonFail`
triple with postcondition `False`, and its image diverges; so `succeedsAndPreservesInvariants`
says nothing about termination. -/
theorem demonFail_not_total :
    wpD (fun _ => False) True divAct (fun _ _ _ => False) () () ∧
      (ofVeil () divAct).Diverges () ∧
      ¬ (ofVeil () divAct).wp (fun _ _ => False) (fun _ _ => False) () := by
  have hd : (ofVeil () divAct).Diverges () := by
    intro ht
    have h0 : (Act.bind (Act.bind Act.get fun _ : Unit => (Act.diverge : Act Unit Int Unit))
        fun b => ofVeil () (Prog.pure b)).Halts () := ht
    have h1 := (Act.halts_bind.1 (Act.halts_bind.1 h0).1).2 () () (Act.run_get.2 rfl)
    exact Act.diverges_diverge h1
  exact ⟨True.intro, hd, fun h => hd h.1⟩

/-- A base computation that writes `1` and then throws. -/
def setThenThrow : ExecM Unit Nat Unit := fun _ _ => DivM.res (Except.error 0, 1)

/-- **An exception keeps the state.** `VeilExecM.operational` relates the pre-state `0` to
the post-state `1` with the exception, not to `0`: nothing is rolled back. The same holds of
`Run`, by `operational_iff`. The action has no transition either way. -/
theorem exception_keeps_state :
    operational setThenThrow () 0 1 (Except.error 0) ∧
      ¬ operational setThenThrow () 0 0 (Except.error 0) ∧
      ∀ s', ¬ toTransition (Prog.vis setThenThrow Prog.pure) () 0 s' := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · intro h
    have h' : Except.error 0 = (Except.error 0 : Except Int Unit) ∧ (1 : Nat) = 0 := h
    exact absurd h'.2 (by decide)
  · intro s' h
    have h1 : False := h () 0 ⟨rfl, rfl⟩
    exact h1

end Composed.Veil
