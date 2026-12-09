import Composed.EffectConservative

/-!
# Mutants of `handle` against the source semantics, and models through `ofSource`

`EffectConservative.lean` states conservativity of binding against `Source.SEval` as
`Source.Conservative` (outcomes) and `Source.ConservativeFail` (the state a failure leaves).
This file tests the two statements on wrong interpreters.

* Refuted by `Conservative`: `handle2` (an operation handled twice), `handleReset` (every round
  of a loop restarts from the state before the loop), `handleSwallow` (a failure swallowed),
  `Handler.at` on `Lens.fst` (the handler on the workload's component).
* Passes `Conservative`, refuted by `ConservativeFail`: `handleJunk` (the handler's state
  overwritten on failure).
* Passes both, for every handler: `handleShape`, which is `handle` on the image of
  `Source.trans` and wrong on a loop whose round is not a `bind`. It is the named limit of the
  result: the statements cover models through `EModel.ofSource` only. `Prog.run_handle`
  refutes it (`handleShape_not_run_handle`).

Every refutation has `WT` and `Rel` inside the refuted statement; the witness is a well-typed
term, whose source runs are found by inversion.

Models: `tickModel` has an infinite behaviour without stutters whose steps are source runs
(`tickModel_behaviour`), so `EModel.ofSource_isBehavior` is not vacuous; `goSource` is
`EModel.goModel` (`EffectSubst.lean`) with its action as a term, and has the same steps and
behaviours (`goSource_step`, `goSource_isBehavior`).
-/

namespace Composed.Examples.ConservativeMutants

open Prog Source
open TypedTLA (Behavior NextOrStutter)

variable {ρ ε D : Type}

/-! ## The terms of the refutations -/

/-- One operation. -/
inductive Tick : Type → Type where
  | tick : Tick Unit

/-- A counter: `tick` adds one. -/
def cnt : Handler Tick Nat ε := fun _ c => match c with | .tick => Act.modify (· + 1)

/-- `let (h₂, x₃) = h₀.tick(); ret x₁ h₂`: one operation on the live handle `0`, returning the
datum of variable `1`. -/
def tickT (enc : Unit → D) : Tm Tick ρ ε D :=
  .op 2 3 (fun _ => Tick.tick) enc 0 [] (.ret 1 2)

theorem tickT_wt (enc : Unit → D) : WT (ρ := ρ) (ε := ε) [1] 0 (tickT enc) :=
  .op (by simp) (by simp) (by decide) (.ret (by simp))

/-- Every source run of `tickT` under the counter returns the datum of variable `1` and the
handle incremented once (inversion of `SEval`). -/
theorem tickT_source {ob : Nat → D} {enc : Unit → D} {env : Env D Nat} {s : ρ}
    {tr : List (Event Tick)} {o : Out ρ ε (D × Nat)} {t : Nat} {b : D}
    (h : SEval cnt ob (tickT enc) env s tr o) (h0 : env 0 = .hnd t) (h1 : env 1 = .data b) :
    o = .ok (b, t + 1) s := by
  unfold tickT at h
  cases h with
  | opOk hh hc hk =>
    rw [h0] at hh
    cases hh
    simp only [cnt, Act.modify] at hc
    cases Act.run_det.1 hc
    cases hk with
    | ret hh' =>
      simp only [upd, Nat.reduceEqDiff, ↓reduceIte, Val.hnd.injEq] at hh'
      subst hh'
      simp [upd, h1, Val.obs]
  | opErr hh hc =>
    simp only [cnt, Act.modify] at hc
    cases Act.run_det.1 hc

/-- The counter in the world: `tick` adds one to the handler's component. -/
theorem run_tick (w : ρ × Nat) :
    (Handler.at (Lens.snd ρ Nat) (cnt (ε := ε)) Unit Tick.tick).Run w (.ok () (w.1, w.2 + 1)) :=
  (Act.run_zoom _ _ _ _).2 ⟨.ok () (w.2 + 1), Act.run_det.2 rfl, rfl⟩

/-- A workload's `pure` in the world returns. -/
theorem run_ret {τ α : Type} (a : α) (w : ρ × τ) :
    (Act.zoom (Lens.fst ρ τ) (Act.pure a) : Act (ρ × τ) ε α).Run w (.ok a w) :=
  (run_world_pure a w _).2 rfl

/-- The environment of the refutations: data everywhere, the handle `t` in variable `0`. -/
abbrev env0 (d : D) (t : Nat) : Env D Nat := initEnv (fun _ => d) 0 t

theorem rel_env0 (d : D) (t : Nat) : Rel [1] 0 (env0 d t) (fun _ => d) t :=
  rel_initEnv _ _ (by simp)

/-! ## Refuted mutants

Each is a wrong `handle`, or a wrong placement of the handler, of the type of the original.
Each refutation is `¬ Conservative ..` or `¬ ConservativeFail ..` of the variant: the statement
of `source_handle` or `source_fail`, with `WT` and `Rel` as hypotheses and every term
quantified, is false of it. The witness is a well-typed term; its source runs are found by
inversion, and the variant has a run with another outcome. -/

/-! ### (a) An operation handled twice -/

/-- `handle`, except that an operation runs its handler twice. -/
def handle2 {E : Type → Type} {σ : Type} (h : Handler E σ ε) :
    {α : Type} → Prog E σ ε α → Act σ ε α
  | _, .act x => x
  | _, .op c => Act.bind (h _ c) fun _ => h _ c
  | _, .bind x f => Act.bind (handle2 h x) (fun a => handle2 h (f a))
  | _, .loop k a => Act.loop (fun a => handle2 h (k a)) a

/-- `Prog.inline` for `handle2`: an operation becomes its handler's program, twice. -/
def inline2 {E F : Type → Type} {σ : Type} (h : Handler E σ ε) :
    {α : Type} → Prog E σ ε α → Prog F σ ε α
  | _, .act x => .act x
  | _, .op c => .act (Act.bind (h _ c) fun _ => h _ c)
  | _, .bind x f => .bind (inline2 h x) fun a => inline2 h (f a)
  | _, .loop k a => .loop (fun a => inline2 h (k a)) a

/-- **The definitional statement holds of the variant.** `Prog.handle_inline` with `handle2`
and `inline2` in place of `handle` and `inline`, by the same proof: "binding is substitution"
does not tell `handle` from `handle2`. -/
theorem handle2_inline {E F : Type → Type} {σ : Type} (h : Handler E σ ε) (h' : Handler F σ ε) :
    ∀ {α : Type} (x : Prog E σ ε α), handle2 h' (inline2 h x) = handle2 h x
  | _, .act _ => rfl
  | _, .op _ => rfl
  | _, .bind x f => by
      simp only [inline2, handle2, handle2_inline h h' x, handle2_inline h h' (f _)]
  | _, .loop k a => by
      simp only [inline2, handle2, handle2_inline h h' (k _)]

/-- Under `handle2`, one `tick` leaves the counter at 2. -/
theorem handle2_run : (handle2 (Handler.at (Lens.snd Unit Nat) (cnt (ε := Empty)))
    (inWorld Nat (trans (tickT id) fun _ => ()))).Run ((), 0) (.ok () ((), 2)) :=
  Act.Run.bindOk (Act.Run.bindOk (run_tick ((), 0)) (run_tick ((), 1))) (run_ret _ _)

/-- **`handle2` is refuted**: the source run of one `tick` returns the handle 1, the variant
has a run that ends with 2. -/
theorem handle2_refuted : ¬ Conservative (ρ := Unit) (ε := Empty) cnt (fun _ => ())
    (handle2 (Handler.at (Lens.snd Unit Nat) cnt)) := by
  intro h
  obtain ⟨tr, hs⟩ := (h (tickT id) [1] 0 _ _ 0 (tickT_wt id) (rel_env0 () 0) ()
    (.ok ((), 2) ())).2 ⟨_, handle2_run, rfl⟩
  have := tickT_source (b := ()) hs rfl rfl
  simp at this

/-! ### (b) A loop whose rounds each restart from the state before the loop -/

/-- `handle`, except that every round of a loop starts in the state the loop was entered in:
what the earlier rounds did to the state is lost. -/
def handleReset {E : Type → Type} {σ : Type} (h : Handler E σ ε) :
    {α : Type} → Prog E σ ε α → Act σ ε α
  | _, .act x => x
  | _, .op c => h _ c
  | _, .bind x f => Act.bind (handleReset h x) (fun a => handleReset h (f a))
  | _, .loop k a => Act.bind Act.get fun s₀ =>
      Act.loop (fun a => Act.bind (Act.set s₀) fun _ => handleReset h (k a)) a

/-- Go round once more after the first round, stop after the second. -/
def twice : Bool → Bool ⊕ Bool
  | false => .inl true
  | true => .inr true

/-- A loop of two rounds, one `tick` each; variable `1` is the loop's datum. -/
def loop2 : Tm Tick ρ ε Bool := .iter twice 1 0 (tickT fun _ => false)

theorem loop2_wt : WT (ρ := ρ) (ε := ε) [1] 0 loop2 :=
  .iter (by simp) (by decide) (tickT_wt _)

/-- Every source run of `loop2` from the handle 0 returns the handle 2 (inversion of `SEval`:
two rounds, by `tickT_source`). -/
theorem loop2_source {ob : Nat → Bool} {s : ρ} {tr : List (Event Tick)}
    {o : Out ρ ε (Bool × Nat)} (h : SEval cnt ob loop2 (env0 false 0) s tr o) :
    o = .ok (true, 2) s := by
  unfold loop2 at h
  cases h with
  | iterAgain hb hdec hl =>
    cases tickT_source (b := false) hb rfl rfl
    cases hdec
    cases hl with
    | iterAgain hb' hdec' _ =>
      cases tickT_source (t := 1) (b := true) hb' rfl rfl
      cases hdec'
    | iterDone hb' hdec' =>
      cases tickT_source (t := 1) (b := true) hb' rfl rfl
      cases hdec'
      rfl
    | iterErr hb' => cases tickT_source (t := 1) (b := true) hb' rfl rfl
  | iterDone hb hdec =>
    cases tickT_source (b := false) hb rfl rfl
    cases hdec
  | iterErr hb => cases tickT_source (b := false) hb rfl rfl

/-- Under `handleReset`, the second round starts from the counter 0 again, so the two rounds
leave it at 1. -/
theorem handleReset_run : (handleReset (Handler.at (Lens.snd Unit Nat) (cnt (ε := Empty)))
    (inWorld Nat (trans loop2 fun _ => false))).Run ((), 0) (.ok true ((), 1)) :=
  Act.Run.bindOk (Act.run_get.2 rfl)
    (Act.Run.loop (Act.Run.bindOk
      (Act.Run.bindOk (Act.run_set.2 rfl)
        (Act.Run.bindOk (Act.Run.bindOk (run_tick ((), 0)) (run_ret false _)) (run_ret _ _)))
      (Act.Run.loop (Act.Run.bindOk
        (Act.Run.bindOk (Act.run_set.2 rfl)
          (Act.Run.bindOk (Act.Run.bindOk (run_tick ((), 0)) (run_ret true _)) (run_ret _ _)))
        (Act.run_pure.2 rfl)))))

/-- **`handleReset` is refuted**: the source run of the two-round loop returns the handle 2,
the variant has a run that ends with 1. -/
theorem handleReset_refuted : ¬ Conservative (ρ := Unit) (ε := Empty) cnt (fun _ => false)
    (handleReset (Handler.at (Lens.snd Unit Nat) cnt)) := by
  intro h
  obtain ⟨tr, hs⟩ := (h loop2 [1] 0 _ _ 0 loop2_wt (rel_env0 false 0) ()
    (.ok (true, 1) ())).2 ⟨_, handleReset_run, rfl⟩
  have := loop2_source hs
  simp at this

/-! ### (c) A failure swallowed -/

/-- Run `x`; where it fails, return `d` from the state the failure was raised in. -/
def recover {σ α : Type} (d : α) (x : Act σ ε α) : Act σ ε α :=
  .step fun s => .pred fun o =>
    (∃ a s', x.Run s (.ok a s') ∧ o = .ok a s') ∨ ∃ e s', x.Run s (.err e s') ∧ o = .ok d s'

/-- `handle`, except that a failing operation does not end the run: the sequence continues
with the default result `dflt c`. -/
def handleSwallow {E : Type → Type} {σ : Type} (dflt : (β : Type) → E β → β)
    (h : Handler E σ ε) : {α : Type} → Prog E σ ε α → Act σ ε α
  | _, .act x => x
  | _, .op c => recover (dflt _ c) (h _ c)
  | _, .bind x f => Act.bind (handleSwallow dflt h x) (fun a => handleSwallow dflt h (f a))
  | _, .loop k a => Act.loop (fun a => handleSwallow dflt h (k a)) a

/-- A handler whose `tick` always fails. -/
def boom : Handler Tick Nat Unit := fun _ c => match c with | .tick => Act.fail ()

/-- The default result of each operation. -/
def tickDflt : (β : Type) → Tick β → β
  | _, .tick => ()

/-- Every source run of `tickT` under `boom` fails (inversion of `SEval`). -/
theorem tickT_boom {ob : Nat → D} {enc : Unit → D} {env : Env D Nat} {s : ρ}
    {tr : List (Event Tick)} {o : Out ρ Unit (D × Nat)}
    (h : SEval boom ob (tickT enc) env s tr o) : o = .err () s := by
  unfold tickT at h
  cases h with
  | opOk hh hc hk =>
    simp only [boom] at hc
    cases Act.run_fail.1 hc
  | opErr hh hc => rfl

/-- `boom` in the world: `tick` fails and leaves the world as it was. -/
theorem run_boom (w : ρ × Nat) :
    (Handler.at (Lens.snd ρ Nat) boom Unit Tick.tick).Run w (.err () w) :=
  (Act.run_zoom _ _ _ _).2 ⟨.err () w.2, Act.run_fail.2 rfl, rfl⟩

/-- Under `handleSwallow`, the failing `tick` is followed by the rest of the action, which ends
well. -/
theorem handleSwallow_run : (handleSwallow tickDflt (Handler.at (Lens.snd Unit Nat) boom)
    (inWorld Nat (trans (tickT id) fun _ => ()))).Run ((), 0) (.ok () ((), 0)) :=
  Act.Run.bindOk (Act.Run.step (Or.inr ⟨(), ((), 0), run_boom _, rfl⟩)) (run_ret _ _)

/-- **`handleSwallow` is refuted**: every source run of a `tick` that fails is a failure, the
variant has a run that ends well. -/
theorem handleSwallow_refuted : ¬ Conservative (ρ := Unit) boom (fun _ => ())
    (handleSwallow tickDflt (Handler.at (Lens.snd Unit Nat) boom)) := by
  intro h
  obtain ⟨tr, hs⟩ := (h (tickT id) [1] 0 _ _ 0 (tickT_wt id) (rel_env0 () 0) ()
    (.ok ((), 0) ())).2 ⟨_, handleSwallow_run, rfl⟩
  cases tickT_boom hs

/-! ### (d) The handler on the wrong component -/

/-- With `ρ = τ = Nat` and the handler placed by `Lens.fst`, one `tick` increments the
workload's component and leaves the handler's. -/
theorem wrongLens_run : (handle (Handler.at (Lens.fst Nat Nat) (cnt (ε := Empty)))
    (inWorld Nat (trans (tickT id) fun _ => ()))).Run (0, 0) (.ok () (1, 0)) :=
  Act.Run.bindOk
    ((Act.run_zoom _ _ _ _).2 ⟨.ok () 1, Act.run_det.2 rfl, rfl⟩) (run_ret _ _)

/-- **`Handler.at` on the wrong lens is refuted**: the source run of one `tick` returns the
handle 1 and the workload state 0, the variant has a run that returns the handle 0 and the
workload state 1. The two types agree, so only the statement tells the lenses apart. -/
theorem wrongLens_refuted : ¬ Conservative (ρ := Nat) (ε := Empty) cnt (fun _ => ())
    (handle (Handler.at (Lens.fst Nat Nat) cnt)) := by
  intro h
  obtain ⟨tr, hs⟩ := (h (tickT id) [1] 0 _ _ 0 (tickT_wt id) (rel_env0 () 0) 0
    (.ok ((), 0) 1)).2 ⟨_, wrongLens_run, rfl⟩
  have := tickT_source (b := ()) hs rfl rfl
  simp at this

/-! ### (e) The handler's state overwritten on failure

This variant passes `Conservative`: `SEval` ends a failing run in the workload state alone, and
`src` forgets the handler's component of a failing world outcome. It is refuted by
`ConservativeFail`, the statement of `source_fail`. -/

/-- Run `x`; where it fails, apply `g` to the state the failure was raised in. -/
def scrErr {σ α : Type} (g : σ → σ) (x : Act σ ε α) : Act σ ε α :=
  .step fun s => .pred fun o =>
    (∃ a s', x.Run s (.ok a s') ∧ o = .ok a s') ∨ ∃ e s', x.Run s (.err e s') ∧ o = .err e (g s')

/-- `handle`, except that a failing run leaves `g` of its final state. -/
def handleJunk {E : Type → Type} {σ α : Type} (g : σ → σ) (h : Handler E σ ε)
    (x : Prog E σ ε α) : Act σ ε α :=
  scrErr g (handle h x)

/-- **`handleJunk` passes the statement about outcomes**, for every handler and every junk
value written to the handler's component. -/
theorem handleJunk_conservative {E : Type → Type} {τ : Type} (hd : Handler E τ ε) (ob : τ → D)
    (junk : τ) : Conservative (ρ := ρ) hd ob
      (handleJunk (fun w => (w.1, junk)) (Handler.at (Lens.snd ρ τ) hd)) := by
  intro e Γ ℓ δ env t hwt hrel s o
  rw [source_handle ob hwt hrel]
  constructor
  · rintro ⟨O, hr, rfl⟩
    cases O with
    | ok a w => exact ⟨.ok a w, Act.Run.step (Or.inl ⟨a, w, hr, rfl⟩), rfl⟩
    | err e w => exact ⟨.err e (w.1, junk), Act.Run.step (Or.inr ⟨e, w, hr, rfl⟩), rfl⟩
  · rintro ⟨O, hr, rfl⟩
    rcases Act.run_step.1 hr with ⟨a, w, hx, rfl⟩ | ⟨e, w, hx, rfl⟩
    · exact ⟨_, hx, rfl⟩
    · exact ⟨_, hx, rfl⟩

/-- Every failing source run of `tickT` under `boom` leaves the handle it was given (inversion
of `SFail`). -/
theorem tickT_fail {ob : Nat → D} {enc : Unit → D} {env : Env D Nat} {ℓ : Var} {s s' : ρ}
    {tr : List (Event Tick)} {err : Unit} {t t' : Nat}
    (h : SFail boom ob ℓ (tickT enc) env s tr err s' t') (h0 : env 0 = .hnd t) : t' = t := by
  unfold tickT at h
  cases h with
  | opErr hh hc =>
    rw [h0] at hh
    cases hh
    simp only [boom] at hc
    cases Act.run_fail.1 hc
    rfl
  | opOk hh hc hk =>
    simp only [boom] at hc
    cases Act.run_fail.1 hc

/-- Under `handleJunk`, the failing `tick` leaves 99 in the handler's component. -/
theorem handleJunk_run : (handleJunk (fun w => (w.1, 99)) (Handler.at (Lens.snd Unit Nat) boom)
    (inWorld Nat (trans (tickT id) fun _ => ()))).Run ((), 0) (.err () ((), 99)) :=
  Act.Run.step (Or.inr ⟨(), ((), 0), Act.Run.bindErr (run_boom _), rfl⟩)

/-- **`handleJunk` is refuted** by the statement about the failure state: the failing source
run of one `tick` leaves the handle 0, the variant fails with 99. -/
theorem handleJunk_refuted : ¬ ConservativeFail (ρ := Unit) boom (fun _ => ())
    (handleJunk (fun w => (w.1, 99)) (Handler.at (Lens.snd Unit Nat) boom)) := by
  intro h
  obtain ⟨tr, hs⟩ := (h (tickT id) [1] 0 _ _ 0 (tickT_wt id) (rel_env0 () 0) () () ()
    99).2 handleJunk_run
  have := tickT_fail hs rfl
  simp at this

/-! ## A surviving mutant: wrong outside the image of `trans`

`Conservative` and `ConservativeFail` quantify over terms, so they constrain an interpreter on
the programs `inWorld τ (trans e δ)` only. `handleShape` is `handle` on every such program and
wrong on a program of another shape. No theorem of `EffectConservative.lean` refutes it. What
refutes it is `Prog.run_handle`, whose other side, `RunL`, is a relation on `Prog` and not on
terms. -/

/-- Is the program a `bind`? -/
def isBind {E : Type → Type} {σ : Type} : {α : Type} → Prog E σ ε α → Bool
  | _, .bind _ _ => true
  | _, _ => false

/-- `handle`, except that a loop whose first round is not syntactically a `bind` runs every
operation of its body twice (`handle2`). A translated loop's round is a `bind`
(`Source.iterK`). -/
def handleShape {E : Type → Type} {σ : Type} (h : Handler E σ ε) :
    {α : Type} → Prog E σ ε α → Act σ ε α
  | _, .act x => x
  | _, .op c => h _ c
  | _, .bind x f => Act.bind (handleShape h x) (fun a => handleShape h (f a))
  | _, .loop k a =>
      if isBind (k a) then Act.loop (fun a => handleShape h (k a)) a
      else Act.loop (fun a => handle2 h (k a)) a

/-- On the image of `trans` the variant is `handle`. -/
theorem handleShape_trans {E : Type → Type} {τ : Type} (h : Handler E (ρ × τ) ε) :
    ∀ (e : Tm E ρ ε D) (δ : Var → D),
      handleShape h (inWorld τ (trans e δ)) = handle h (inWorld τ (trans e δ)) := by
  intro e
  induction e with
  | ret x hh => intro δ; rfl
  | act x a ys k ih => intro δ; simp only [Source.trans, lift, handleShape, handle, ih]
  | op h' x c enc hh ys k ih => intro δ; simp only [Source.trans, lift, handleShape, handle, ih]
  | cp y x k ih => intro δ; exact ih _
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro δ
    simp only [Source.trans]
    split
    · exact ih₁ _
    · exact ih₂ _
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    intro δ; simp only [Source.trans, lift, handleShape, handle, ih₁, ih₂]
  | iter dec x hh body ih =>
    intro δ
    simp only [Source.trans, lift, iterK, handleShape, handle, isBind, ih, ite_true]
  | forge τ' hh mk ys k ih => intro δ; exact ih _

/-- **`handleShape` passes the statement about outcomes**, for every handler. -/
theorem handleShape_conservative {E : Type → Type} {τ : Type} (hd : Handler E τ ε)
    (ob : τ → D) :
    Conservative (ρ := ρ) hd ob (handleShape (Handler.at (Lens.snd ρ τ) hd)) := by
  intro e Γ ℓ δ env t hwt hrel s o
  rw [handleShape_trans]
  exact source_handle ob hwt hrel s o

/-- **`handleShape` passes the statement about the failure state**, for every handler. -/
theorem handleShape_conservativeFail {E : Type → Type} {τ : Type} (hd : Handler E τ ε)
    (ob : τ → D) :
    ConservativeFail (ρ := ρ) hd ob (handleShape (Handler.at (Lens.snd ρ τ) hd)) := by
  intro e Γ ℓ δ env t hwt hrel s s' err t'
  rw [handleShape_trans]
  exact source_fail ob hwt hrel s s' err t'

/-- One operation, whose result is a loop's decision. -/
inductive Stop : Type → Type where
  | stop : Stop (Unit ⊕ Unit)

/-- `stop` counts and ends the loop. -/
def stopH : Handler Stop Nat Empty := fun _ c => match c with
  | .stop => Act.det fun n => .ok (.inr ()) (n + 1)

/-- A model's action that is no term's translation: a loop whose round is one operation. -/
def once : Prog Stop Unit Empty Unit := .loop (fun _ : Unit => .op Stop.stop) ()

theorem run_stop (w : Unit × Nat) : (Handler.at (Lens.snd Unit Nat) stopH _ Stop.stop).Run w
    (.ok (.inr ()) (w.1, w.2 + 1)) :=
  (Act.run_zoom _ _ _ _).2 ⟨.ok (.inr ()) (w.2 + 1), Act.run_det.2 rfl, rfl⟩

/-- Under `handle`, `once` performs one `stop`. -/
theorem once_handle {O : Out (Unit × Nat) Empty Unit}
    (h : (handle (Handler.at (Lens.snd Unit Nat) stopH) (inWorld Nat once)).Run ((), 0) O) :
    O = .ok () ((), 1) := by
  have h' : (Act.loop (fun _ : Unit => Handler.at (Lens.snd Unit Nat) stopH _ Stop.stop)
      ()).Run ((), 0) O := h
  rcases Act.run_bind.1 (Act.run_loop.1 h') with ⟨a, s', hx, hf⟩ | ⟨e, _, _, _⟩
  · obtain ⟨o', ho', he⟩ := (Act.run_zoom _ _ _ _).1 hx
    cases Act.run_det.1 ho'
    cases he
    exact Act.run_pure.1 hf
  · exact e.elim

/-- **`handleShape` is wrong on `once`**: it has a run with two `stop`s. -/
theorem handleShape_run :
    (handleShape (Handler.at (Lens.snd Unit Nat) stopH) (inWorld Nat once)).Run ((), 0)
      (.ok () ((), 2)) :=
  Act.Run.loop (Act.Run.bindOk (Act.Run.bindOk (run_stop ((), 0)) (run_stop ((), 1)))
    (Act.run_pure.2 rfl))

theorem handleShape_wrong :
    ¬ ∀ O, (handleShape (Handler.at (Lens.snd Unit Nat) stopH) (inWorld Nat once)).Run ((), 0) O ↔
      (handle (Handler.at (Lens.snd Unit Nat) stopH) (inWorld Nat once)).Run ((), 0) O := by
  intro h
  have := once_handle ((h _).1 handleShape_run)
  simp at this

/-- **`handleShape` fails `Prog.run_handle`**: on `once`, its runs are not the logged runs. The
statement that covers every program is the one against `RunL`. -/
theorem handleShape_not_run_handle :
    ¬ ∀ O, (handleShape (Handler.at (Lens.snd Unit Nat) stopH) (inWorld Nat once)).Run ((), 0) O ↔
      ∃ tr, RunL (Handler.at (Lens.snd Unit Nat) stopH) (inWorld Nat once) ((), 0) tr O := by
  intro h
  obtain ⟨tr, hr⟩ := (h _).1 handleShape_run
  have := once_handle (run_of_runL hr)
  simp at this

/-! ## Models through `ofSource` -/

/-- A model with one action, the term `tickT`. -/
def tickModel : EModel Tick Unit Empty Unit :=
  EModel.ofSource (fun _ => True) [()] (fun _ => tickT id) (fun _ => ())

/-- The source run of `tickT` from the handle `n`. -/
theorem tickT_run (n : Nat) : SEval (ρ := Unit) (ε := Empty) cnt (fun _ => ()) (tickT id)
    (env0 () n) () [⟨Tick.tick, ()⟩] (.ok ((), n + 1) ()) :=
  SEval.opOk (t := n) rfl (Act.run_det.2 rfl) (SEval.ret rfl)

/-- The bound model counts: a step from `n` to `n + 1`, obtained from the source run. -/
theorem tickModel_step (n : Nat) : tickModel.step cnt () ((), n) ((), n + 1) :=
  (EModel.ofSource_step (Γ := [1]) (ℓ := 0) (by simp) (fun _ => tickT_wt id) cnt
    (fun _ => ()) () _ _).2 ⟨_, (), tickT_run n⟩

/-- **`ofSource_isBehavior` is not vacuous**: the bound model has a behaviour that never
stutters, each of whose steps is a source run of `tickT`. -/
theorem tickModel_behaviour : ∃ b : Behavior (Unit × Nat),
    (tickModel.toSpec cnt (· = 0)).IsBehavior b ∧ ∀ k, b (k + 1) ≠ b k := by
  refine ⟨fun k => ((), k), (EModel.ofSource_isBehavior (Γ := [1]) (ℓ := 0) (by simp)
    (fun _ => tickT_wt id) cnt (fun _ => ()) _ _).2
    ⟨⟨trivial, rfl⟩, fun k => Or.inl ⟨(), by simp, _, (), tickT_run k⟩⟩, fun k h => ?_⟩
  exact Nat.succ_ne_self k (congrArg Prod.snd h)

/-- `EffectSubst.lean`'s `goModel` action as a term: `let (h₂, x₃) = h₀.go(); let x₄ = set true;
ret x₁ h₂`. -/
def goT : Tm EModel.Go Bool Empty Unit :=
  .op 2 3 (fun _ => EModel.Go.go) id 0 [] (.act 4 (fun _ => Act.set true) [] (.ret 1 2))

theorem goT_wt : WT [1] 0 goT :=
  .op (by simp) (by simp) (by decide) (.act (by simp) (by decide) (.ret (by simp)))

/-- `goModel`, with its action given as the term `goT`. -/
def goSource : EModel EModel.Go Bool Empty Unit :=
  EModel.ofSource (fun b => b = false) [()] (fun _ => goT) (fun _ => ())

theorem goSource_step {τ : Type} (h : Handler EModel.Go τ Empty) (l : Unit) (w w' : Bool × τ) :
    goSource.step h l w w' ↔ EModel.goModel.step h l w w' := by
  simp only [EModel.step, EModel.bound, goSource, EModel.ofSource, EModel.goModel, goT,
    Source.trans, Prog.discard, Prog.inWorld, Prog.lift, Prog.handle, Act.toTransition,
    Act.run_bind, run_world_pure]
  constructor
  · rintro ⟨_, ⟨_, _, ⟨_, _, h₁, ⟨_, _, h₂, he⟩ | ⟨e, _⟩⟩ | ⟨e, _⟩, he'⟩ | ⟨e, _⟩⟩
    · cases he'
      cases he
      exact ⟨_, Or.inl ⟨_, _, h₁, h₂⟩⟩
    all_goals exact e.elim
  · rintro ⟨_, ⟨_, _, h₁, h₂⟩ | ⟨e, _⟩⟩
    · exact ⟨(), Or.inl ⟨(), _, Or.inl ⟨_, _, h₁, Or.inl ⟨_, _, h₂, rfl⟩⟩, rfl⟩⟩
    · exact e.elim

/-- **`goModel` and its reading through `ofSource` are the same spec, up to its steps**: the
same behaviours under every handler and from every set of initial handler states. -/
theorem goSource_isBehavior {τ : Type} (h : Handler EModel.Go τ Empty) (I : τ → Prop)
    (b : Behavior (Bool × τ)) :
    (goSource.toSpec h I).IsBehavior b ↔ (EModel.goModel.toSpec h I).IsBehavior b := by
  simp only [Spec.IsBehavior, NextOrStutter, EModel.toSpec_next, goSource_step]
  rfl

/-- So the behaviours of `goModel`, bound, are those whose steps are source runs of `goT`. -/
theorem goModel_isBehavior_source {τ : Type} (h : Handler EModel.Go τ Empty) (ob : τ → Unit)
    (I : τ → Prop) (b : Behavior (Bool × τ)) :
    (EModel.goModel.toSpec h I).IsBehavior b ↔ ((b 0).1 = false ∧ I (b 0).2) ∧
      ∀ k, (∃ tr d, SEval h ob goT (initEnv (fun _ => ()) 0 (b k).2) (b k).1 tr
        (.ok (d, (b (k + 1)).2) (b (k + 1)).1)) ∨ b (k + 1) = b k := by
  rw [← goSource_isBehavior, goSource,
    EModel.ofSource_isBehavior (Γ := [1]) (ℓ := 0) (by simp) (fun _ => goT_wt) h ob]
  simp

end Composed.Examples.ConservativeMutants
