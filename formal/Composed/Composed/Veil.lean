import Composed.Act

/-!
# Veil's actions in the step layer

Veil (verse-lab/veil b1128cc5, Lean 4.35) and Loom cannot be imported on Lean 4.36, so this
file transcribes their definitions at Veil's instance and proves theorems about the
transcription. Loom is cited at dc269f2, the commit Veil b1128cc5 pins. Universes are fixed
at `Type`, and the phantom `Mode` index of `VeilExecM` and `VeilM` is dropped.
The Lean 4.35 package `formal/Interop/Veil` imports Veil at b1128cc5 and proves the
transcription equal to it (`InteropVeil.demonic_wp_eq`, `angelic_wp_eq`, `toTransition_eq`,
...), so the theorems here hold of Veil's own definitions.

* `ExecM ρ σ α` is `VeilExecM m ρ σ α = ReaderT ρ (ExceptT Int (StateT σ DivM)) α`
  (`Veil/Frontend/DSL/Action/Semantics/Definitions.lean:56`), unfolded to a function. `DivM` is
  Loom's (`Loom/Control/Div.lean:12-14`).
* `Prog ρ σ α` is `VeilM m ρ σ α = NonDetT (VeilExecM m ρ σ) α` (`Definitions.lean:58`;
  `Loom/MonadAlgebras/NonDetT'/Basic.lean:14-17`). It has choice and no loop: a loop is a base
  computation, which can return `DivM.div`.
* `wpD hd D` is `DemonicChoice.NonDetT.wp` (`NonDetT'/Basic.lean:93-96`) and `wpAng hd D` is
  `AngelicChoice.NonDetT.wp` (`219-222`), over the base monad's `wp`: the reader passes `ρ`
  (`Instances/ReaderT.lean:11-14`), an exception `e` has postcondition `hd e` whatever the
  state (`Instances/ExceptT.lean:24-27`), the state is threaded (`Instances/StateT.lean:11-14`),
  and `DivM.div` has postcondition `D`: `True` under `PartialCorrectness`
  (`Instances/Basic.lean:73-76`) and `False` under `TotalCorrectness` (`DivM.total`, `55-58`,
  installed at `105`).
* Veil's four readings (`Definitions.lean:141-197`) are instances: `DemonSucc` is
  `wpD (fun _ => True) True`, `DemonFail` is `wpD (fun _ => False) True`, `IgnoreEx hd` is
  `wpD hd True`, and `AngelFail` is `wpAng (fun _ => False) False`.

The image `ofVeil r x` fixes the read-only theory `r`, maps an exception to an error outcome
in the state the computation left, and maps `DivM.div` to the loop that never ends. With that
image Veil's readings are the step layer's, with no side condition:

* `wpD_iff`: Veil's demonic `wp` with divergence postcondition `D` is `Act.wpD D` of the
  image with error postcondition `hd`, that is `(Diverges → D) ∧ wlp` (`Act.wpD_iff`). So
  `DemonSucc`, `DemonFail` and `IgnoreEx hd` (`D = True`) are `wlp` (`Act.wpD_true`), and the
  demonic total reading (`D = False`) is `wp`, by definition of `Act.wp`.
* `wpAng_iff`: `AngelFail` is the angelic `wpA` in which errors fail. The angelic `wp` is
  related at `D = False` only; angelic partial correctness (`wpAng hd True`), which is none
  of the four readings, has no counterpart here.
* `toTransition_iff`, `enabled_iff`: `VeilM.toTransition` and `VeilM.enabled` are the step
  layer's `toTransition` and enabledness.
* `toTransitionDerived_iff`: Veil's derived form, the complement of a demonic `wp`, is the same
  relation; in the step layer this is `wlp_iff_not_wpA`.
* `operational_iff`: `VeilExecM.operational` is `Run` on base computations.

No rollback or no-exception condition is needed: no reading observes the state of an
exception, because `hd` takes only the exception. A choice with no witness is a miracle on
both sides (Loom's demonic `wp` has no fallback, unlike Velvet's), so the image needs no map
to `fail`.

`Act.eval` says nothing about these images: `ofVeil` maps `pickCont` to a choice over a
predicate, so `eval` returns `none` there, and `wp_iff_eval` and `eval_complete` do not apply.
`Finite.lean` gives the image `ofVeilL`, with the same runs, that `eval` covers when every
`pickCont` has a list of its witnesses.

Two reading aids, which refute nothing Veil states:

* `demonFail_partial`: `DemonFail` is partial correctness, as its definition says
  (`open PartialCorrectness`, `Definitions.lean:168`): a divergent action satisfies it. Veil's
  comment claims only that the action never throws and preserves the invariant.
* `exception_keeps_state`: an unfolding of `VeilExecM.operational`, which relates an exception
  to the state the computation left. The comment at `Definitions.lean:145-156` says that the
  changes of an action that throws are discarded; that holds of transitions, because an
  exception is no transition, and is not a rollback in `operational`.
-/

namespace Composed.Veil

/-- Transcribed: Loom's `DivM`, `Loom/Control/Div.lean:12-14`. -/
inductive DivM (α : Type) where
  | res (x : α) : DivM α
  | div : DivM α

/-- Transcribed: `VeilExecM m ρ σ α`, `Definitions.lean:56`, unfolded. The `Mode` index `m`
is a phantom there (`linter.unusedVariables false`, line 54) and is dropped. -/
abbrev ExecM (ρ σ α : Type) := ρ → σ → DivM (Except Int α × σ)

/-- Transcribed: `VeilM m ρ σ α = NonDetT (VeilExecM m ρ σ) α`, `Definitions.lean:58` and
`Loom/MonadAlgebras/NonDetT'/Basic.lean:14-17`. -/
inductive Prog (ρ σ α : Type) : Type 1 where
  | pure (a : α) : Prog ρ σ α
  | vis {β : Type} (c : ExecM ρ σ β) (f : β → Prog ρ σ α) : Prog ρ σ α
  | pickCont (τ : Type) (p : τ → Prop) (f : τ → Prog ρ σ α) : Prog ρ σ α

variable {ρ σ α β : Type}

/-- `ExceptT`'s part of the base `wp`: the handler decides an exception (`MAlgExcept`,
`Loom/MonadAlgebras/Instances/ExceptT.lean:24-27`). -/
def exceptPost (hd : Int → Prop) (P : β → Prop) : Except Int β → Prop
  | .ok b => P b
  | .error e => hd e

/-- The base monad's `wp` on a result: `D` for divergence (`⊤` in the partial algebra,
`Loom/MonadAlgebras/Instances/Basic.lean:73-76`; `⊥` in `DivM.total`, `55-58`). -/
def basePost (hd : Int → Prop) (D : Prop) (P : β → σ → Prop) : DivM (Except Int β × σ) → Prop
  | .div => D
  | .res p => exceptPost hd (fun b => P b p.2) p.1

/-- Transcribed: `DemonicChoice.NonDetT.wp`, `NonDetT'/Basic.lean:93-96`. A choice with no
witness satisfies it: there is no fallback, unlike Velvet's. -/
def wpD (hd : Int → Prop) (D : Prop) : Prog ρ σ α → (α → ρ → σ → Prop) → ρ → σ → Prop
  | .pure a, Q, r, s => Q a r s
  | .vis c f, Q, r, s => basePost hd D (fun b s' => wpD hd D (f b) Q r s') (c r s)
  | .pickCont _ p f, Q, r, s => ∀ a, p a → wpD hd D (f a) Q r s

/-- Transcribed: `AngelicChoice.NonDetT.wp`, `NonDetT'/Basic.lean:219-222`. -/
def wpAng (hd : Int → Prop) (D : Prop) : Prog ρ σ α → (α → ρ → σ → Prop) → ρ → σ → Prop
  | .pure a, Q, r, s => Q a r s
  | .vis c f, Q, r, s => basePost hd D (fun b s' => wpAng hd D (f b) Q r s') (c r s)
  | .pickCont _ p f, Q, r, s => ∃ a, p a ∧ wpAng hd D (f a) Q r s

/-- Transcribed: `VeilM.toTransition`, `Definitions.lean:285-287`: an `AngelFail` triple from
`(r₀, s₀)` to `(r₀, s₁)`. -/
def toTransition (x : Prog ρ σ α) (r₀ : ρ) (s₀ s₁ : σ) : Prop :=
  ∀ r s, r = r₀ ∧ s = s₀ →
    wpAng (fun _ => False) False x (fun _ r s => r = r₀ ∧ s = s₁) r s

/-- Transcribed: `VeilM.enabled`, `Definitions.lean:268-269`. -/
def enabled (x : Prog ρ σ α) (r : ρ) (s : σ) : Prop :=
  wpAng (fun _ => False) False x (fun _ _ _ => True) r s

/-- Transcribed: `VeilM.toTransitionDerived`, `Definitions.lean:348-352`, with
`Cont.inv c post` read as the complement of `c` at the complement of `post`, as
`VeilM.enabledDerived` (`271-273`) spells it out. -/
def toTransitionDerived (x : Prog ρ σ α) (r₀ : ρ) (s₀ s₁ : σ) : Prop :=
  ¬ wpD (fun _ => True) True x (fun _ r s => ¬ (r = r₀ ∧ s = s₁)) r₀ s₀

/-- Transcribed: `VeilExecM.operational`, `Definitions.lean:318-322`. -/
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

theorem wpD_baseOf {D : Prop} {y : DivM (Except Int β × σ)} {P : β → σ → Prop} :
    (baseOf y).wpD D P (fun e _ => hd e) s ↔ basePost hd D P y := by
  cases y with
  | div =>
    constructor
    · intro h
      rcases h.1 with hD | hh
      · exact hD
      · exact False.elim (Act.diverges_diverge hh)
    · intro h
      exact ⟨Or.inl h, fun o ho => absurd ho Act.not_run_diverge⟩
  | res p =>
    cases p with
    | mk x t =>
      cases x with
      | ok b => exact Act.wpD_det
      | error e => exact Act.wpD_det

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

theorem wpD_base {D : Prop} {c : σ → DivM (Except Int β × σ)} {P : β → σ → Prop} :
    (base c).wpD D P (fun e _ => hd e) s ↔ basePost hd D P (c s) := by
  have h1 : (base c).wpD D P (fun e _ => hd e) s ↔
      (baseOf (c s)).wpD D P (fun e _ => hd e) s := Act.wpD_bind.trans Act.wpD_det
  exact h1.trans wpD_baseOf

theorem wpA_base {c : σ → DivM (Except Int β × σ)} {P : β → σ → Prop} :
    (base c).wpA P (fun e _ => hd e) s ↔ basePost hd False P (c s) :=
  (Act.wpA_bind.trans Act.wpA_get).trans wpA_baseOf

end pieces

/-- **Veil's demonic `wp` in the step layer**, at any divergence postcondition `D`: it is
`Act.wpD D` of the image with `hd` for an error. `DemonSucc` (`hd = fun _ => True`),
`DemonFail` (`hd = fun _ => False`) and `IgnoreEx hd` have `D = True`, where the right-hand
side is `wlp` (`Act.wpD_true`); at `D = False` it is the total `wp`. -/
theorem wpD_iff (hd : Int → Prop) (D : Prop) :
    ∀ (x : Prog ρ σ α) (Q : α → ρ → σ → Prop) (r : ρ) (s : σ),
      wpD hd D x Q r s ↔ (ofVeil r x).wpD D (fun a t => Q a r t) (fun e _ => hd e) s := by
  intro x
  induction x with
  | pure a =>
    intro Q r s
    exact ⟨fun h => Act.wpD_pure.2 h,
      fun h => (Act.wpD_pure (D := D) (b := a) (Q := fun a t => Q a r t)
        (E := fun e _ => hd e) (s := s)).1 h⟩
  | vis c f ih =>
    intro Q r s
    show basePost hd D (fun b s' => wpD hd D (f b) Q r s') (c r s) ↔
      (Act.bind (base (c r)) fun b => ofVeil r (f b)).wpD D
        (fun a t => Q a r t) (fun e _ => hd e) s
    exact (basePost_congr (fun b t => ih b Q r t)).trans (Act.wpD_bind.trans wpD_base).symm
  | pickCont τ p f ih =>
    intro Q r s
    show (∀ a, p a → wpD hd D (f a) Q r s) ↔
      (Act.bind (Act.pick (.pred p)) fun a => ofVeil r (f a)).wpD D
        (fun a t => Q a r t) (fun e _ => hd e) s
    exact ⟨fun h => Act.wpD_bind.2 (Act.wpD_pick.2 (fun a ha => (ih a Q r s).1 (h a ha))),
      fun h a ha => (ih a Q r s).2 (Act.wpD_pick.1 (Act.wpD_bind.1 h) a ha)⟩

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
  have h1 := (wpD_iff (fun _ => True) True x (fun _ r' t => ¬ (r' = r ∧ t = s')) r s).trans
    Act.wpD_true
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

/-! ## Reading aids -/

/-- A base computation that diverges. -/
def divAct : Prog Unit Unit Unit := Prog.vis (fun _ _ => DivM.div) Prog.pure

/-- **`DemonFail` is partial correctness.** A divergent action satisfies the `DemonFail`
triple with postcondition `False`, and its image diverges and is not totally correct. Veil
does not claim otherwise: `DemonFail` opens `PartialCorrectness` (`Definitions.lean:168`). -/
theorem demonFail_partial :
    wpD (fun _ => False) True divAct (fun _ _ _ => False) () () ∧
      (ofVeil () divAct).Diverges () ∧
      ¬ (ofVeil () divAct).wp (fun _ _ => False) (fun _ _ => False) () := by
  have hd : (ofVeil () divAct).Diverges () := by
    intro ht
    have h0 : (Act.bind (Act.bind Act.get fun _ : Unit => (Act.diverge : Act Unit Int Unit))
        fun b => ofVeil () (Prog.pure b)).Halts () := ht
    have h1 := (Act.halts_bind.1 (Act.halts_bind.1 h0).1).2 () () (Act.run_get.2 rfl)
    exact Act.diverges_diverge h1
  exact ⟨True.intro, hd, fun h => hd (Act.wp_halts h)⟩

/-- A base computation that writes `1` and then throws. -/
def setThenThrow : ExecM Unit Nat Unit := fun _ _ => DivM.res (Except.error 0, 1)

/-- **An exception keeps the state**, by unfolding. `VeilExecM.operational` relates the
pre-state `0` to the post-state `1` with the exception, not to `0`. The same holds of `Run`,
by `operational_iff`. The action has no transition either way, which is the sense in which
its changes are discarded. -/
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
