import Composed.EffectSubst
import Composed.EffectSource

/-!
# Conservativity against a semantics that does not use `handle`

`EffectSubst.lean` states conservativity as `toSpec_isBehavior`, `handle_inline`,
`closed_handle` and `toSpec_inline`. Those are definitional unfoldings: both sides are built by
the same fold over `Prog` (`Prog.handle`), so they hold of any definition of `handle` whatever,
a wrong one included. This file states conservativity against `Source.SEval`
(`EffectSource.lean`), which is defined without `Prog`, `handle`, `Handler.at` or a world:
a big-step relation on terms of the linear let-normal calculus `Tm`, in which a handle is a
value in the environment and an operation applies the handler to the state that the handle
holds.

## What is proved

For `WT Γ ℓ e` and `Rel Γ ℓ env δ t` (the hypotheses of `Source.adequacy`):

* `Source.source_handle`: the outcomes of the source runs of `e` are exactly the outcomes, read
  through `src`, of the runs of `handle (Handler.at (Lens.snd ρ τ) hd) (inWorld τ (trans e δ))`
  from `(s, t)`. The left side is `SEval`; the right side is the `Act` that the checker runs.
  It is `Source.adequacy` (induction on `SEval` one way, on `WT` the other) composed with
  `Prog.run_handle` (induction on runs).
* `EModel.ofSource`, `EModel.ofSource_step`: a model whose actions are source terms; a step of
  the bound model from `w` to `w'` is a source run of the labelled term from the handle `w.2`
  and workload state `w.1` that ends well with the handle `w'.2` and workload state `w'.1`.
* `EModel.ofSource_isBehavior`: the behaviours of `(ofSource ..).toSpec h I` are those that
  start in an initial world and whose every step is such a source run of some labelled term, or
  a stutter.
* `EModel.ofSource_errFree`: the bound model is free of errors at `w` iff no source run of a
  labelled term from `w` fails.

## Mutants

The statement of `source_handle` distinguishes `handle` and `Handler.at` from wrong variants.
`Source.Mutant` has four, each with a well-typed term on which the statement of
`source_handle`, with the variant in place of the original, is false. The source side of each
refutation is by inversion of `SEval`; the variant's side is one constructed run.

| variant | what is wrong | refuted by |
|---|---|---|
| `handle2` | an operation runs its handler twice | `handle2_refuted` |
| `handleStale` | a loop handles the first round with `h`, later rounds with another handler | `handleStale_refuted` |
| `handleSwallow` | a failing operation is caught and the run continues with a default result | `handleSwallow_refuted` |
| `Handler.at (Lens.fst τ τ)` | the handler runs on the workload's component (`ρ = τ`) | `wrongLens_refuted` |

`WT` excludes none of the four program shapes. The definitional statement does not separate
them: `handle2_inline` is `Prog.handle_inline` with `handle2` in place of `handle` and the
matching `inline2`, and it has the same proof.

## Why `WT` is a hypothesis

`SEval` runs ill-typed terms too, and for those the statement is false: a term that restores an
old handle has a source run that no workload in the world has
(`Examples.NetSource.restore_not_adequate`). `WT` says the live handle is used linearly and is
not aliased by data. It is the counterpart of the product world, in which the workload cannot
name the handler's state; TLA+ `INSTANCE` has no such separation, which is why instantiation
does not distribute over `ENABLED` (`EModel.instance_enabled_not_distributive`).

## Scope

* The independence is of representation, not of authorship. `SEval` has environments and
  handles as values where `handle` has a fold over `Prog` and a lens into a product state; the
  two were written by the same hand, and both use `Act.Run` for the step layer and for the
  handler's own program. A wrong `Act.Run`, `Act.zoom` on handler programs, or handler is
  invisible here.
* Handles live in the environment. The surface language keeps an interface value in a state
  field and an action loads and stores it (`let (net, r) = self.net.send(..)`); the load and
  the store are not modelled, and neither is the reading of the surface as terms of `Tm`.
* One live handle, first-order terms: the limits of `EffectSource.lean` apply.
* An action of `ofSource` returns no result: the datum its term returns is discarded
  (`Source.discard`), as `EModel.acts` has type `Prog E ρ ε Unit`.
* A source run is finite. Divergence is on neither side of `source_handle`.
-/

namespace Composed

open Prog

namespace Source

variable {E : Type → Type} {ρ ε D τ : Type}

/-- **Conservativity against the source semantics.** For a well-typed term, the outcomes of its
source runs (handler applied to the state a handle holds; no `Prog`, no `handle`) are exactly
the outcomes of the handled translation in the world, read through `src`. -/
theorem source_handle {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var}
    {δ : Var → D} {env : Env D τ} {t : τ} (hwt : WT Γ ℓ e) (hrel : Rel Γ ℓ env δ t) (s : ρ)
    (o : Out ρ ε (D × τ)) :
    (∃ tr, SEval hd ob e env s tr o) ↔
      ∃ O, (handle (Handler.at (Lens.snd ρ τ) hd) (inWorld τ (trans e δ))).Run (s, t) O ∧
        src O = o := by
  constructor
  · rintro ⟨tr, h⟩
    obtain ⟨O, hr, he⟩ := (adequacy ob hwt hrel s tr o).1 h
    exact ⟨O, run_of_runL hr, he⟩
  · rintro ⟨O, hr, he⟩
    obtain ⟨tr, htr⟩ := (run_handle _ _ _ _).1 hr
    exact ⟨tr, (adequacy ob hwt hrel s tr o).2 ⟨O, htr, he⟩⟩

/-- A program with its result dropped: the form of an action of a model. -/
def discard {α : Type} (x : Prog E ρ ε α) : Prog E ρ ε Unit :=
  .bind x fun _ => .act (Act.pure ())

/-- Good runs of a program followed by a step that only returns. -/
theorem runL_discard_ok {σ α : Type} {h : Handler E σ ε} {x : Prog E σ ε α} {p : Act σ ε Unit}
    (hp : ∀ s o, p.Run s o ↔ o = .ok () s) {s s' : σ} {tr : List (Event E)} :
    RunL h (.bind x fun _ => .act p) s tr (.ok () s') ↔ ∃ a, RunL h x s tr (.ok a s') := by
  constructor
  · intro hr
    cases hr with
    | bindOk hx hf =>
      cases hf with
      | act hq =>
        cases (hp _ _).1 hq
        rw [List.append_nil]
        exact ⟨_, hx⟩
  · rintro ⟨a, hx⟩
    have := RunL.bindOk (f := fun _ => Prog.act p) hx (.act ((hp s' _).2 rfl))
    rwa [List.append_nil] at this

/-- Failing runs of a program followed by a step that only returns. -/
theorem runL_discard_err {σ α : Type} {h : Handler E σ ε} {x : Prog E σ ε α} {p : Act σ ε Unit}
    (hp : ∀ s o, p.Run s o ↔ o = .ok () s) {s s' : σ} {tr : List (Event E)} {err : ε} :
    RunL h (.bind x fun _ => .act p) s tr (.err err s') ↔ RunL h x s tr (.err err s') := by
  constructor
  · intro hr
    cases hr with
    | bindOk hx hf =>
      cases hf with
      | act hq => cases (hp _ _).1 hq
    | bindErr hx => exact hx
  · intro hx
    exact .bindErr hx

/-- The workload's `pure ()`, in the world. -/
theorem run_unit_world (w : ρ × τ) (o : Out (ρ × τ) ε Unit) :
    (Act.zoom (Lens.fst ρ τ) (Act.pure ())).Run w o ↔ o = .ok () w :=
  (Act.run_zoom_pure _ _ _ _).trans Act.run_pure

/-- An action in the world: its term's translation, then the workload's `pure ()`. -/
theorem inWorld_discard {α : Type} (x : Prog E ρ ε α) :
    inWorld τ (discard x) =
      .bind (inWorld τ x) fun _ => .act (Act.zoom (Lens.fst ρ τ) (Act.pure ())) := rfl

/-- Good runs of an action in the world are the good runs of its term's translation. -/
theorem runL_discard_world_ok {hd : Handler E τ ε} {α : Type} {x : Prog E ρ ε α}
    {w w' : ρ × τ} {tr : List (Event E)} :
    RunL (worldH ρ hd) (inWorld τ (discard x)) w tr (.ok () w') ↔
      ∃ a, RunL (worldH ρ hd) (inWorld τ x) w tr (.ok a w') := by
  rw [inWorld_discard]
  exact runL_discard_ok run_unit_world

/-- Failing runs of an action in the world are the failing runs of its term's translation. -/
theorem runL_discard_world_err {hd : Handler E τ ε} {α : Type} {x : Prog E ρ ε α}
    {w w' : ρ × τ} {tr : List (Event E)} {err : ε} :
    RunL (worldH ρ hd) (inWorld τ (discard x)) w tr (.err err w') ↔
      RunL (worldH ρ hd) (inWorld τ x) w tr (.err err w') := by
  rw [inWorld_discard]
  exact runL_discard_err run_unit_world

end Source

namespace EModel

open Source
open TypedTLA (Behavior NextOrStutter)

variable {E : Type → Type} {ρ ε D τ Lab : Type}

/-- A model whose actions are source terms, read from the data environment `δ`. The datum a
term returns is discarded. -/
def ofSource (init : ρ → Prop) (labels : List Lab) (e : Lab → Tm E ρ ε D) (δ : Var → D) :
    EModel E ρ ε Lab where
  init := init
  labels := labels
  acts l := Source.discard (trans (e l) δ)

/-- **A bound step is a good source run.** With the live handle `ℓ` holding the handler's
component of the world, the bound action `l` steps from `w` to `w'` iff the term `e l` has a
source run from the workload state `w.1` that returns the handle `w'.2` and ends in `w'.1`. -/
theorem ofSource_step {init : ρ → Prop} {labels : List Lab} {e : Lab → Tm E ρ ε D}
    {δ : Var → D} {Γ : List Var} {ℓ : Var} (hl : ℓ ∉ Γ) (hwt : ∀ l, WT Γ ℓ (e l))
    (h : Handler E τ ε) (ob : τ → D) (l : Lab) (w w' : ρ × τ) :
    (ofSource init labels e δ).step h l w w' ↔
      ∃ tr d, SEval h ob (e l) (initEnv δ ℓ w.2) w.1 tr (.ok (d, w'.2) w'.1) := by
  simp only [step, bound, toTransition_handle]
  constructor
  · rintro ⟨⟨⟩, tr, hr⟩
    obtain ⟨d, hd⟩ := runL_discard_world_ok.1 hr
    exact ⟨tr, d, (adequacy_ok ob (hwt l) (rel_initEnv δ w.2 hl) _ _ _ _ _).2 hd⟩
  · rintro ⟨tr, d, hs⟩
    exact ⟨(), tr, runL_discard_world_ok.2
      ⟨d, (adequacy_ok ob (hwt l) (rel_initEnv δ w.2 hl) _ _ _ _ _).1 hs⟩⟩

/-- **Conservativity for behaviours, against the source semantics.** The behaviours of the
bound model are exactly those that start in an initial world and whose every step is a good
source run of some labelled term, from the handle and workload state of the world before to
those of the world after, or a stutter. -/
theorem ofSource_isBehavior {init : ρ → Prop} {labels : List Lab} {e : Lab → Tm E ρ ε D}
    {δ : Var → D} {Γ : List Var} {ℓ : Var} (hl : ℓ ∉ Γ) (hwt : ∀ l, WT Γ ℓ (e l))
    (h : Handler E τ ε) (ob : τ → D) (I : τ → Prop) (b : Behavior (ρ × τ)) :
    ((ofSource init labels e δ).toSpec h I).IsBehavior b ↔ (init (b 0).1 ∧ I (b 0).2) ∧
      ∀ k, (∃ l ∈ labels, ∃ tr d, SEval h ob (e l) (initEnv δ ℓ (b k).2) (b k).1 tr
        (.ok (d, (b (k + 1)).2) (b (k + 1)).1)) ∨ b (k + 1) = b k := by
  simp only [Spec.IsBehavior, NextOrStutter, toSpec_next, ofSource_step hl hwt h ob]
  rfl

/-- **Errors, against the source semantics.** The bound model cannot fail at `w` iff no source
run of a labelled term fails from the handle `w.2` and the workload state `w.1`. -/
theorem ofSource_errFree {init : ρ → Prop} {labels : List Lab} {e : Lab → Tm E ρ ε D}
    {δ : Var → D} {Γ : List Var} {ℓ : Var} (hl : ℓ ∉ Γ) (hwt : ∀ l, WT Γ ℓ (e l))
    (h : Handler E τ ε) (ob : τ → D) (I : τ → Prop) (w : ρ × τ) :
    ((ofSource init labels e δ).toSpec h I).ErrFree w ↔
      ∀ l ∈ labels, ∀ tr err s', ¬ SEval h ob (e l) (initEnv δ ℓ w.2) w.1 tr (.err err s') := by
  rw [toSpec_errFree]
  constructor
  · intro hf l hm tr err s' hs
    obtain ⟨t', hr⟩ := (adequacy_err ob (hwt l) (rel_initEnv δ w.2 hl) _ _ _ _).1 hs
    exact hf l hm tr err (s', t') (runL_discard_world_err.2 hr)
  · intro hf l hm tr err w' hr
    exact hf l hm tr err w'.1 ((adequacy_err ob (hwt l) (rel_initEnv δ w.2 hl) _ _ _ _).2
      ⟨w'.2, runL_discard_world_err.1 hr⟩)

end EModel

/-! ## Mutants

Each variant below is a wrong `handle` or a wrong placement of the handler. Each refutation is
the conclusion of `source_handle` at a well-typed term and a related environment, with the
variant in place of the original, negated. The term's source runs are found by inversion of
`SEval`; the variant is shown to have a run with another outcome. -/

namespace Source.Mutant

variable {ρ ε D : Type}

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

/-- A workload's `pure` in the world. -/
theorem run_ret {τ α : Type} (a : α) (w : ρ × τ) :
    (Act.zoom (Lens.fst ρ τ) (Act.pure a) : Act (ρ × τ) ε α).Run w (.ok a w) :=
  (Act.run_zoom_pure _ _ _ _).2 (Act.run_pure.2 rfl)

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
theorem handle2_refuted : ¬ ∀ o : Out Unit Empty (Unit × Nat),
    (∃ tr, SEval cnt (fun _ => ()) (tickT id) (initEnv (fun _ => ()) 0 (0 : Nat)) () tr o) ↔
      ∃ O, (handle2 (Handler.at (Lens.snd Unit Nat) cnt)
        (inWorld Nat (trans (tickT id) fun _ => ()))).Run ((), 0) O ∧ src O = o := by
  intro h
  obtain ⟨tr, hs⟩ := (h (.ok ((), 2) ())).2 ⟨_, handle2_run, rfl⟩
  have := tickT_source (b := ()) hs rfl rfl
  simp at this

/-! ### (b) A loop handled in its first round only -/

/-- `handle h`, except that a loop runs its first round under `h` and every later round under
`h₀`. With `h₀ := h` it is `handle h` with each loop unfolded once. -/
def handleStale {E : Type → Type} {σ : Type} (h h₀ : Handler E σ ε) :
    {α : Type} → Prog E σ ε α → Act σ ε α
  | _, .act x => x
  | _, .op c => h _ c
  | _, .bind x f => Act.bind (handleStale h h₀ x) (fun a => handleStale h h₀ (f a))
  | _, .loop k a => Act.bind (handleStale h h₀ (k a)) (Act.again fun a => handle h₀ (k a))

/-- An interpretation of `tick` that does nothing. -/
def nop : Handler Tick Nat ε := fun _ c => match c with | .tick => Act.pure ()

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
    {o : Out ρ ε (Bool × Nat)}
    (h : SEval cnt ob loop2 (initEnv (fun _ => false) 0 (0 : Nat)) s tr o) :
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

/-- Under `handleStale` with the later rounds as `nop`, the two rounds leave the counter at
1. -/
theorem handleStale_run : (handleStale (Handler.at (Lens.snd Unit Nat) (cnt (ε := Empty)))
    (Handler.at (Lens.snd Unit Nat) nop)
    (inWorld Nat (trans loop2 fun _ => false))).Run ((), 0) (.ok true ((), 1)) :=
  Act.Run.bindOk
    (Act.Run.bindOk (Act.Run.bindOk (run_tick ((), 0)) (run_ret false _)) (run_ret _ _))
    (Act.Run.loop (Act.Run.bindOk
      (Act.Run.bindOk
        (Act.Run.bindOk
          ((Act.run_zoom _ _ _ _).2 ⟨.ok () 1, Act.run_pure.2 rfl, rfl⟩) (run_ret true _))
        (run_ret _ _))
      (Act.run_pure.2 rfl)))

/-- **`handleStale` is refuted**: the source run of the two-round loop returns the handle 2,
the variant has a run that ends with 1. -/
theorem handleStale_refuted : ¬ ∀ o : Out Unit Empty (Bool × Nat),
    (∃ tr, SEval cnt (fun _ => false) loop2 (initEnv (fun _ => false) 0 (0 : Nat)) () tr o) ↔
      ∃ O, (handleStale (Handler.at (Lens.snd Unit Nat) cnt) (Handler.at (Lens.snd Unit Nat) nop)
        (inWorld Nat (trans loop2 fun _ => false))).Run ((), 0) O ∧ src O = o := by
  intro h
  obtain ⟨tr, hs⟩ := (h (.ok (true, 1) ())).2 ⟨_, handleStale_run, rfl⟩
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

/-- Under `handleSwallow`, the failing `tick` is followed by the rest of the action, which ends
well. -/
theorem handleSwallow_run : (handleSwallow tickDflt (Handler.at (Lens.snd Unit Nat) boom)
    (inWorld Nat (trans (tickT id) fun _ => ()))).Run ((), 0) (.ok () ((), 0)) :=
  Act.Run.bindOk
    (Act.Run.step (Or.inr ⟨(), ((), 0),
      (Act.run_zoom _ _ _ _).2 ⟨.err () 0, Act.run_fail.2 rfl, rfl⟩, rfl⟩))
    (run_ret _ _)

/-- **`handleSwallow` is refuted**: every source run of a `tick` that fails is a failure, the
variant has a run that ends well. -/
theorem handleSwallow_refuted : ¬ ∀ o : Out Unit Unit (Unit × Nat),
    (∃ tr, SEval boom (fun _ => ()) (tickT id) (initEnv (fun _ => ()) 0 (0 : Nat)) () tr o) ↔
      ∃ O, (handleSwallow tickDflt (Handler.at (Lens.snd Unit Nat) boom)
        (inWorld Nat (trans (tickT id) fun _ => ()))).Run ((), 0) O ∧ src O = o := by
  intro h
  obtain ⟨tr, hs⟩ := (h (.ok ((), 0) ())).2 ⟨_, handleSwallow_run, rfl⟩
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
theorem wrongLens_refuted : ¬ ∀ o : Out Nat Empty (Unit × Nat),
    (∃ tr, SEval cnt (fun _ => ()) (tickT id) (initEnv (fun _ => ()) 0 (0 : Nat)) 0 tr o) ↔
      ∃ O, (handle (Handler.at (Lens.fst Nat Nat) cnt)
        (inWorld Nat (trans (tickT id) fun _ => ()))).Run (0, 0) O ∧ src O = o := by
  intro h
  obtain ⟨tr, hs⟩ := (h (.ok ((), 0) 1)).2 ⟨_, wrongLens_run, rfl⟩
  have := tickT_source (b := ()) hs rfl rfl
  simp at this

end Source.Mutant

end Composed
