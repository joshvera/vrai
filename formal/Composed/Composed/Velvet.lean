import Composed.Act

/-!
# Velvet's demonic programs in the step layer

Velvet (verse-lab/velvet ce0dc5c, Lean 4.35) cannot be imported on Lean 4.36, so this file
transcribes its definitions at one instance and proves theorems about the transcription. The
instance is `DemonicT (StateT σ Option)`: assertions are `σ → Prop`, and the exception
postcondition `epost : Unit → Prop` is a single proposition, written `E` here. Universes are
fixed at `Type`. The Lean 4.35 package `formal/Interop/Velvet` imports Velvet at ce0dc5c and
proves the transcription equal to it (`InteropVelvet.wp_iff_trans`, `toTrans_ofTrans`), so
the theorems here hold of Velvet's own `NonDetT.wp`.

* `Prog σ α` is `NonDetT .demonic (StateT σ Option) α` (`Velvet/Core/NonDet/Defs.lean:38-42`)
  without the `Findable` instance of `pickCont`, which only `NonDetT.run` uses.
* `wp E x Q` is `NonDetT.wp x Q E` (`Velvet/Core/NonDet/WP.lean:76-100`), with the lattice
  operations of `σ → Prop` unfolded: `⨆` is `∃`, `⊓` is `∧`, `⊑` is `∀ s, _ → _`, `⌜p⌝` is `p`.
  The demonic `choice` is `NondetMode.choice` (`WP.lean:21-26`), and `div_pre epost` is `E`
  (`Velvet/Core/Partial/Instances.lean:111-112` for `Option`, `143-145` for `StateT`). The `wp`
  of a base computation `c : StateT σ Option β` is `Std.WP`'s: `Q b s'` when `c s = some (b, s')`
  and `E` when `c s = none` (Lean core, not vendored; `Option.wp_bot`, `Instances.lean:50-62`,
  is the `none` case).

Velvet has one slot, `E`, for three things: a base computation that returns `none`, a choice
with no witness, and a loop that may not terminate. The step layer keeps them apart. The image
`ofVelvet` maps `none` and a choice with no witness to `fail ()`; divergence stays divergence.
In `Option`, `none` is also the bottom of the CCPO, so it could as well be read as divergence;
the choice of `fail` is harmless here, since Velvet asks for `E` either way and so does
`wpD E` with error postcondition `E`.

Velvet's `wp` of a loop is not a fixpoint but a rule: an invariant, and either `E` or a
measure `β → Nat` on the loop variable alone. So the relation is:

* `wp_sound`: Velvet's `wp` implies `Act.wpD E` of the image with error postcondition `E`,
  that is `(Diverges → E) ∧ wlp` (`Act.wpD_iff`). At `E = False` this is total correctness
  `wp`; at `E = True` it is `wlp`.
* `wp_iff`: the two are equal when `E` holds or the program is loop-free.
* With loops and `E = False` the converse fails, for two separate reasons:
  - `wp_false_incomplete_state`: the measure cannot read the state. A deterministic loop
    with loop variable `Unit` that counts the state down to `0` halts, and Velvet's rule
    asks for `measure () < measure ()`.
  - `wp_false_incomplete`: the measure is in `Nat`. A loop that picks any `n : Nat` in its
    first round and then counts down in the loop variable halts on every run, and has no
    measure in `Nat`. The pick is inside the loop.
* `loop_var_incomplete`: the step layer's own rule `Act.wpD_loop_var` has the second gap and
  not the first. Its measure reads the state (`wp_false_incomplete_state` uses it), and is in
  `Nat`, so it does not prove the image of `pickThenCount`; `Act.wpD_loop` does.
* `naive_false_assume`, `naive_false_spin`: without the map of an empty choice to `fail`, or
  without the divergence conjunct, the statement is false at `E = False`.

`Act.eval` says nothing about these images: `pickOrFail` is a choice over a predicate, so
`eval` returns `none` at every `pickCont`. `Finite.lean` gives the image `ofVelvetL`, with the
same runs, that `eval` covers when every `pickCont` has a list of its witnesses.
-/

namespace Composed.Velvet

/-- Transcribed: `NonDetT .demonic (StateT σ Option) α`, `Velvet/Core/NonDet/Defs.lean:38-42`.
A base computation `StateT σ Option β` is a function `σ → Option (β × σ)`. -/
inductive Prog (σ : Type) : Type → Type 1 where
  | pure {α : Type} (a : α) : Prog σ α
  | vis {α β : Type} (c : σ → Option (β × σ)) (f : β → Prog σ α) : Prog σ α
  | pickCont {α : Type} (τ : Type) (p : τ → Prop) (f : τ → Prog σ α) : Prog σ α
  | repeatCont {α β : Type} (init : β) (f : β → Prog σ (ForInStep β)) (cont : β → Prog σ α) :
      Prog σ α

/-- `Std.WP`'s `wp` of a base computation's result: the postcondition, or `E` on `none`. -/
def optPost {σ β : Type} (E : Prop) (P : β → σ → Prop) : Option (β × σ) → Prop
  | none => E
  | some p => P p.1 p.2

/-- The postcondition of a loop body: `Y` after `.yield`, `D` after `.done`. -/
def stepPost {σ β : Type} (Y D : β → σ → Prop) : ForInStep β → σ → Prop
  | .yield b, s => Y b s
  | .done b, s => D b s

/-- Transcribed: `NonDetT.wp` at `mode := .demonic`, `Velvet/Core/NonDet/WP.lean:76-100`. A
loop is justified by an invariant whose states permit divergence (`inv b ⊑ div_pre epost`,
line 91), or by an invariant and a measure that decreases (lines 92-99). The measure is
`measure : β → Nat` (line 93): a function of the loop variable, which cannot read the
state. -/
def wp {σ : Type} (E : Prop) : {α : Type} → Prog σ α → (α → σ → Prop) → σ → Prop
  | _, .pure a, post, s => post a s
  | _, .vis c f, post, s => optPost E (fun b s' => wp E (f b) post s') (c s)
  | _, .pickCont _ p f, post, s => (¬ (∃ a, p a) → E) ∧ ∀ a, p a → wp E (f a) post s
  | _, .repeatCont (β := β) init f cont, post, s =>
      (∃ (inv : β → σ → Prop) (sp : β → ForInStep β → σ → Prop),
        (∀ b s, inv b s → wp E (f b) (sp b) s) ∧
        inv init s ∧
        (∀ b b' s, sp b (.yield b') s → inv b' s) ∧
        (∀ b b' s, sp b (.done b') s → wp E (cont b') post s) ∧
        (∀ b s, inv b s → E)) ∨
      (∃ (inv : ForInStep β → σ → Prop) (measure : β → Nat),
        (∀ b s, inv (.yield b) s →
          wp E (f b) (stepPost (fun b' s => inv (.yield b') s ∧ measure b' < measure b)
            (fun b' s => inv (.done b') s)) s) ∧
        inv (.yield init) s ∧
        (∀ b s, inv (.done b) s → wp E (cont b) post s))

variable {σ α β τ : Type}

/-! ## The image -/

/-- The outcome of a base computation: `none` is a failure in the current state. -/
def baseOut (r : Option (β × σ)) (s : σ) : Out σ Unit β :=
  match r with
  | none => .err () s
  | some p => .ok p.1 p.2

/-- The image of a base computation. -/
def base (c : σ → Option (β × σ)) : Act σ Unit β := Act.det fun s => baseOut (c s) s

/-- Choose a witness of `p`, or fail when there is none. -/
def pickOrFail (p : τ → Prop) : Act σ Unit τ := .step fun s => .pred fun o =>
  (∃ x, p x ∧ o = .ok x s) ∨ ((¬ ∃ x, p x) ∧ o = .err () s)

/-- `ForInStep` as the step layer's loop result: `.yield` goes round again. -/
def ofStep : ForInStep β → β ⊕ β
  | .yield b => .inl b
  | .done b => .inr b

/-- A loop body that returns `ForInStep`, as one that returns a sum. -/
def body (x : Act σ Unit (ForInStep β)) : Act σ Unit (β ⊕ β) :=
  Act.bind x fun r => Act.pure (ofStep r)

/-- The image of a Velvet program in the step layer. -/
def ofVelvet {σ : Type} : {α : Type} → Prog σ α → Act σ Unit α
  | _, .pure a => Act.pure a
  | _, .vis c f => Act.bind (base c) fun b => ofVelvet (f b)
  | _, .pickCont _ p f => Act.bind (pickOrFail p) fun a => ofVelvet (f a)
  | _, .repeatCont init f cont =>
      Act.bind (Act.loop (fun b => body (ofVelvet (f b))) init) fun b => ofVelvet (cont b)

/-- Programs without `repeatCont`. -/
inductive LoopFree {σ : Type} : {α : Type} → Prog σ α → Prop where
  | pure {α : Type} {a : α} : LoopFree (Prog.pure a : Prog σ α)
  | vis {α β : Type} {c : σ → Option (β × σ)} {f : β → Prog σ α} (h : ∀ b, LoopFree (f b)) :
      LoopFree (Prog.vis c f)
  | pickCont {α τ : Type} {p : τ → Prop} {f : τ → Prog σ α} (h : ∀ a, LoopFree (f a)) :
      LoopFree (Prog.pickCont τ p f)

section pieces
variable {E : Prop} {s : σ}

theorem optPost_mono {P P' : β → σ → Prop} {r : Option (β × σ)}
    (h : ∀ b t, P b t → P' b t) : optPost E P r → optPost E P' r := by
  cases r with
  | none => exact fun he => he
  | some p => exact h p.1 p.2

theorem post_baseOut {P : β → σ → Prop} {r : Option (β × σ)} :
    (baseOut r s).post P (fun _ _ => E) ↔ optPost E P r := by
  cases r with
  | none => exact Iff.rfl
  | some p => exact Iff.rfl

theorem wpD_base {D : Prop} {c : σ → Option (β × σ)} {P : β → σ → Prop} :
    (base c).wpD D P (fun _ _ => E) s ↔ optPost E P (c s) :=
  Act.wpD_det.trans post_baseOut

theorem run_pickOrFail {p : τ → Prop} {o : Out σ Unit τ} :
    (pickOrFail p).Run s o ↔ (∃ x, p x ∧ o = .ok x s) ∨ ((¬ ∃ x, p x) ∧ o = .err () s) :=
  Act.run_step

theorem wlp_pickOrFail {p : τ → Prop} {P : τ → σ → Prop} :
    (pickOrFail p).wlp P (fun _ _ => E) s ↔ (¬ (∃ a, p a) → E) ∧ ∀ a, p a → P a s := by
  constructor
  · intro h
    exact ⟨fun hne => h (.err () s) (run_pickOrFail.2 (Or.inr ⟨hne, rfl⟩)),
      fun a ha => h (.ok a s) (run_pickOrFail.2 (Or.inl ⟨a, ha, rfl⟩))⟩
  · intro h o ho
    obtain ⟨h1, h2⟩ := h
    rcases run_pickOrFail.1 ho with ⟨x, hx, hxo⟩ | ⟨hne, hxo⟩
    · subst hxo
      exact h2 x hx
    · subst hxo
      exact h1 hne

theorem wpD_pickOrFail {D : Prop} {p : τ → Prop} {P : τ → σ → Prop} :
    (pickOrFail p).wpD D P (fun _ _ => E) s ↔ (¬ (∃ a, p a) → E) ∧ ∀ a, p a → P a s :=
  ⟨fun h => wlp_pickOrFail.1 h.2, fun h => ⟨Or.inr Act.Halts.step, wlp_pickOrFail.2 h⟩⟩

theorem sumPost_ofStep {Y D : β → σ → Prop} (r : ForInStep β) (t : σ) :
    Act.sumPost Y D (ofStep r) t ↔ stepPost Y D r t := by
  cases r with
  | yield b => exact Iff.rfl
  | done b => exact Iff.rfl

theorem wpD_body {D : Prop} {x : Act σ Unit (ForInStep β)} {Y Z : β → σ → Prop}
    {F : Unit → σ → Prop} :
    (body x).wpD D (Act.sumPost Y Z) F s ↔ x.wpD D (stepPost Y Z) F s := by
  constructor
  · intro h
    have h1 : (Act.bind x fun r => Act.pure (ofStep r)).wpD D (Act.sumPost Y Z) F s := h
    refine Act.wpD_mono ?_ (fun _ _ he => he) (Act.wpD_bind.1 h1)
    intro r t hr
    exact (sumPost_ofStep r t).1 (Act.wpD_pure.1 hr)
  · intro h
    have h1 : (Act.bind x fun r => Act.pure (ofStep r)).wpD D (Act.sumPost Y Z) F s := by
      refine Act.wpD_bind.2 (Act.wpD_mono ?_ (fun _ _ he => he) h)
      intro r t hr
      exact Act.wpD_pure.2 ((sumPost_ofStep r t).2 hr)
    exact h1

end pieces

/-! ## Soundness -/

/-- **Velvet's `wp` is sound for the step layer**, at any `E`: it implies `Act.wpD E` of the
image, where `E` is the postcondition of an error and of divergence. At `E = False` the
right-hand side is total correctness `wp`. -/
theorem wp_sound : ∀ {α : Type} (x : Prog σ α) (E : Prop) (Q : α → σ → Prop) (s : σ),
    wp E x Q s → (ofVelvet x).wpD E Q (fun _ _ => E) s := by
  intro α x
  induction x with
  | pure a =>
    intro E Q s h
    exact Act.wpD_pure.2 h
  | vis c f ih =>
    intro E Q s h
    have h' : optPost E (fun b s' => wp E (f b) Q s') (c s) := h
    show (Act.bind (base c) fun b => ofVelvet (f b)).wpD E Q (fun _ _ => E) s
    exact Act.wpD_bind.2 (wpD_base.2 (optPost_mono (fun b t hb => ih b E Q t hb) h'))
  | pickCont τ p f ih =>
    intro E Q s h
    have h' : (¬ (∃ a, p a) → E) ∧ ∀ a, p a → wp E (f a) Q s := h
    show (Act.bind (pickOrFail p) fun a => ofVelvet (f a)).wpD E Q (fun _ _ => E) s
    exact Act.wpD_bind.2 (wpD_pickOrFail.2 ⟨h'.1, fun a ha => ih a E Q s (h'.2 a ha)⟩)
  | repeatCont init f cont ihf ihc =>
    intro E Q s h
    show (Act.bind (Act.loop (fun b => body (ofVelvet (f b))) init)
      fun b => ofVelvet (cont b)).wpD E Q (fun _ _ => E) s
    refine Act.wpD_bind.2 ?_
    rcases h with ⟨inv, sp, h1, h2, h3, h4, h5⟩ | ⟨inv, m, h1, h2, h3⟩
    · refine ⟨Or.inl (h5 init s h2), Act.wlp_loop_inv (I := inv) ?_ h2⟩
      intro b t hI
      have hb : (body (ofVelvet (f b))).wpD E
          (Act.sumPost inv fun b' u => (ofVelvet (cont b')).wpD E Q (fun _ _ => E) u)
          (fun _ _ => E) t := by
        refine wpD_body.2 (Act.wpD_mono ?_ (fun _ _ he => he) (ihf b E (sp b) t (h1 b t hI)))
        intro r u hr
        cases r with
        | yield b' => exact h3 b b' u hr
        | done b' => exact ihc b' E Q u (h4 b b' u hr)
      exact hb.2
    · refine Act.wpD_loop_var (I := fun b t => inv (.yield b) t) (m := fun b _ => m b) ?_ h2
      intro b t hI
      refine wpD_body.2 (Act.wpD_mono ?_ (fun _ _ he => he) (ihf b E _ t (h1 b t hI)))
      intro r u hr
      cases r with
      | yield b' => exact hr
      | done b' => exact ihc b' E Q u (h3 b' u hr)

/-! ## Completeness, where it holds -/

/-- When `E` holds or the program is loop-free, `Act.wpD E` of the image gives Velvet's `wp`.
With `E`, the `wpD` of a loop is itself an invariant for Velvet's partial loop rule. -/
theorem wp_complete : ∀ {α : Type} (x : Prog σ α) (E : Prop), E ∨ LoopFree x →
    ∀ (Q : α → σ → Prop) (s : σ), (ofVelvet x).wpD E Q (fun _ _ => E) s → wp E x Q s := by
  intro α x
  induction x with
  | pure a =>
    intro E _ Q s h
    exact (Act.wpD_pure (D := E) (b := a) (Q := Q) (E := fun _ _ => E) (s := s)).1 h
  | vis c f ih =>
    intro E hx Q s h
    have hf : ∀ b, E ∨ LoopFree (f b) := by
      rcases hx with hE | hlf
      · exact fun _ => Or.inl hE
      · cases hlf with
        | vis hf => exact fun b => Or.inr (hf b)
    have h1 : (Act.bind (base c) fun b => ofVelvet (f b)).wpD E Q (fun _ _ => E) s := h
    show optPost E (fun b s' => wp E (f b) Q s') (c s)
    exact optPost_mono (fun b t hb => ih b E (hf b) Q t hb) (wpD_base.1 (Act.wpD_bind.1 h1))
  | pickCont τ p f ih =>
    intro E hx Q s h
    have hf : ∀ a, E ∨ LoopFree (f a) := by
      rcases hx with hE | hlf
      · exact fun _ => Or.inl hE
      · cases hlf with
        | pickCont hf => exact fun a => Or.inr (hf a)
    have h1 : (Act.bind (pickOrFail p) fun a => ofVelvet (f a)).wpD E Q (fun _ _ => E) s := h
    have h2 := wpD_pickOrFail.1 (Act.wpD_bind.1 h1)
    show (¬ (∃ a, p a) → E) ∧ ∀ a, p a → wp E (f a) Q s
    exact ⟨h2.1, fun a ha => ih a E (hf a) Q s (h2.2 a ha)⟩
  | repeatCont init f cont ihf ihc =>
    intro E hx Q s h
    have hE : E := by
      rcases hx with hE | hlf
      · exact hE
      · cases hlf
    have h1 : (Act.bind (Act.loop (fun b => body (ofVelvet (f b))) init)
        fun b => ofVelvet (cont b)).wpD E Q (fun _ _ => E) s := h
    have h2 := Act.wpD_bind.1 h1
    have hgoal : ∃ (inv : _ → σ → Prop) (sp : _ → ForInStep _ → σ → Prop),
        (∀ b s, inv b s → wp E (f b) (sp b) s) ∧
        inv init s ∧
        (∀ b b' s, sp b (.yield b') s → inv b' s) ∧
        (∀ b b' s, sp b (.done b') s → wp E (cont b') Q s) ∧
        (∀ b s, inv b s → E) := by
      refine ⟨fun b t => (Act.loop (fun b => body (ofVelvet (f b))) b).wpD E
          (fun b' s' => (ofVelvet (cont b')).wpD E Q (fun _ _ => E) s') (fun _ _ => E) t,
        fun _ => stepPost
          (fun b t => (Act.loop (fun b => body (ofVelvet (f b))) b).wpD E
            (fun b' s' => (ofVelvet (cont b')).wpD E Q (fun _ _ => E) s') (fun _ _ => E) t)
          (fun b' s' => (ofVelvet (cont b')).wpD E Q (fun _ _ => E) s'),
        ?_, h2, ?_, ?_, fun _ _ _ => hE⟩
      · intro b t hI
        exact ihf b E (Or.inl hE) _ t (wpD_body.1 (Act.wpD_loop.1 hI))
      · intro b b' t h'
        exact h'
      · intro b b' t h'
        exact ihc b' E (Or.inl hE) Q t h'
    exact Or.inl hgoal

/-- **Velvet's `wp` in the step layer.** When `E` holds (partial correctness) or the program
is loop-free, Velvet's `wp` is `Act.wpD E` of the image: divergence of the image implies `E`,
and every outcome of the image satisfies the postcondition, with `E` for an error. -/
theorem wp_iff {α : Type} (x : Prog σ α) (E : Prop) (hx : E ∨ LoopFree x) (Q : α → σ → Prop)
    (s : σ) : wp E x Q s ↔ (ofVelvet x).wpD E Q (fun _ _ => E) s :=
  ⟨wp_sound x E Q s, wp_complete x E hx Q s⟩

/-! ## Counterexamples -/

/-- `assume False`: a choice with no witness (`NonDetT.assume'`, `Defs.lean:118-119`). -/
def assumeFalse : Prog Unit Unit := Prog.pickCont Unit (fun _ => False) (fun _ => Prog.pure ())

/-- `while true do skip`. -/
def spin : Prog Unit Unit :=
  Prog.repeatCont () (fun _ => Prog.pure (ForInStep.yield ())) (fun b => Prog.pure b)

/-- **The naive image is wrong.** If an empty choice stays an empty choice (`Act.pick`, the
miracle) instead of becoming `fail`, total correctness holds of `assume False` in the step
layer and Velvet's `wp` at `E = False` does not: it asks for `E` when a choice has no
witness. -/
theorem naive_false_assume :
    (Act.pick (.pred fun _ : Unit => False) : Act Unit Unit Unit).wp
        (fun _ _ => True) (fun _ _ => False) () ∧
      ¬ wp False assumeFalse (fun _ _ => True) () := by
  constructor
  · exact Act.wpD_pick.2 (fun _ ha => False.elim ha)
  · intro h
    have h' : (¬ (∃ _a : Unit, False) → False) ∧
        ∀ a : Unit, False → wp False (Prog.pure ()) (fun _ _ => True) () := h
    exact h'.1 (fun hex => hex.elim (fun _ hf => hf))

/-- **The divergence conjunct is needed.** `while true do skip` satisfies the `wlp` of its
image with any postcondition, and Velvet's `wp` at `E = False` with none: the partial loop
rule needs `E`, and no measure decreases. -/
theorem naive_false_spin :
    (ofVelvet spin).wlp (fun _ _ => False) (fun _ _ => False) () ∧
      (ofVelvet spin).Diverges () ∧
      ¬ wp False spin (fun _ _ => True) () := by
  have hnot : ¬ wp False spin (fun _ _ => True) () := by
    intro h
    rcases h with ⟨inv, sp, h1, h2, h3, h4, h5⟩ | ⟨inv, m, h1, h2, h3⟩
    · exact h5 () () h2
    · have h' : inv (.yield ()) () ∧ m () < m () := h1 () () h2
      exact Nat.lt_irrefl _ h'.2
  have hdiv : (ofVelvet spin).Diverges () := by
    intro hh
    have hh' : (Act.bind (Act.loop (fun b => body (ofVelvet
        (Prog.pure (ForInStep.yield ()) : Prog Unit (ForInStep Unit)))) ())
        fun b => ofVelvet (Prog.pure b)).Halts () := hh
    refine Act.diverges_loop (R := fun _ _ => True) ?_ True.intro (Act.halts_bind.1 hh').1
    intro a t _
    refine ⟨(), t, ?_, True.intro⟩
    have h1 : (Act.pure (ForInStep.yield ()) : Act Unit Unit (ForInStep Unit)).Run t
        (.ok (ForInStep.yield ()) t) := Act.run_pure.2 rfl
    have h2 : (Act.pure (ofStep (ForInStep.yield ())) : Act Unit Unit (Unit ⊕ Unit)).Run t
        (.ok (Sum.inl ()) t) := Act.run_pure.2 rfl
    exact Act.Run.bindOk h1 h2
  refine ⟨?_, hdiv, hnot⟩
  show (Act.bind (Act.loop (fun b => body (ofVelvet
      (Prog.pure (ForInStep.yield ()) : Prog Unit (ForInStep Unit)))) ())
      fun b => ofVelvet (Prog.pure b)).wlp (fun _ _ => False) (fun _ _ => False) ()
  refine Act.wlp_bind.2 (Act.wlp_loop_inv (I := fun _ _ => True) ?_ True.intro)
  intro a t _
  have hb : (body (Act.pure (ForInStep.yield ()) : Act Unit Unit (ForInStep Unit))).wpD True
      (Act.sumPost (fun _ _ => True) fun b s' =>
        (ofVelvet (Prog.pure b : Prog Unit Unit)).wlp (fun _ _ => False) (fun _ _ => False) s')
      (fun _ _ => False) t :=
    wpD_body.2 (Act.wpD_pure.2 True.intro)
  exact hb.2

/-! ### The measure cannot read the state -/

/-- Whether to go round again, from the state before the decrement. -/
def stateStep : Nat → ForInStep Unit
  | 0 => .done ()
  | _ + 1 => .yield ()

/-- One round: decrement the state, and stop if it was `0`. -/
def stateBody : Prog Nat (ForInStep Unit) :=
  Prog.vis (fun s => some (s, s - 1)) fun n => Prog.pure (stateStep n)

/-- `while state ≠ 0 do state := state - 1`, with loop variable `Unit`. Deterministic: it has
no `pickCont`. -/
def countState : Prog Nat Unit :=
  Prog.repeatCont () (fun _ => stateBody) (fun b => Prog.pure b)

private theorem stateBody_wp {P : ForInStep Unit → Nat → Prop} {t : Nat}
    (h : P (stateStep t) (t - 1)) : (ofVelvet stateBody).wp P (fun _ _ => False) t := by
  have h2 : (Act.pure (stateStep t) : Act Nat Unit (ForInStep Unit)).wp P (fun _ _ => False)
      (t - 1) := Act.wpD_pure.2 h
  have h1 : (Act.bind (base fun s : Nat => some (s, s - 1)) fun n =>
      ofVelvet (Prog.pure (stateStep n) : Prog Nat (ForInStep Unit))).wp P
      (fun _ _ => False) t := by
    refine Act.wpD_bind.2 (wpD_base.2 ?_)
    exact h2
  exact h1

/-- **Velvet's `wp` at `E = False` is not complete for total correctness: the state.**
`countState` is deterministic and halts from every state: the step layer's variant rule
proves it with the state as the measure. Velvet's `wp` fails from state `1`: its total loop
rule takes `measure : Unit → Nat`, and one round asks for `measure () < measure ()`. -/
theorem wp_false_incomplete_state :
    (∀ t, (ofVelvet countState).wp (fun _ _ => True) (fun _ _ => False) t) ∧
      ¬ wp False countState (fun _ _ => True) 1 := by
  constructor
  · intro t
    have h1 : (Act.bind (Act.loop (fun _ : Unit => body (ofVelvet stateBody)) ())
        fun b => ofVelvet (Prog.pure b : Prog Nat Unit)).wp
        (fun _ _ => True) (fun _ _ => False) t := by
      refine Act.wpD_bind.2
        (Act.wpD_loop_var (I := fun _ _ => True) (m := fun _ u => u) ?_ True.intro)
      intro b u _
      refine wpD_body.2 (stateBody_wp ?_)
      cases u with
      | zero =>
        have h0 : (Act.pure () : Act Nat Unit Unit).wp (fun _ _ => True) (fun _ _ => False)
            (0 - 1) := Act.wpD_pure.2 True.intro
        exact h0
      | succ n =>
        have hn : True ∧ n + 1 - 1 < n + 1 := ⟨True.intro, by omega⟩
        exact hn
    exact h1
  · intro h
    rcases h with ⟨inv, sp, h1, h2, h3, h4, h5⟩ | ⟨inv, m, h1, h2, h3⟩
    · exact h5 () 1 h2
    · have hp : inv (ForInStep.yield ()) (1 - 1) ∧ m () < m () := h1 () 1 h2
      exact Nat.lt_irrefl _ hp.2

/-! ### The measure is in `Nat` -/

/-- A loop over `Option Nat`: from `none`, pick any `n` and go to `some n`; from `some (n+1)`
go to `some n`; stop at `some 0`. -/
def countBody : Option Nat → Prog Unit (ForInStep (Option Nat))
  | none => Prog.pickCont Nat (fun _ => True) (fun n => Prog.pure (ForInStep.yield (some n)))
  | some 0 => Prog.pure (ForInStep.done (some 0))
  | some (n + 1) => Prog.pure (ForInStep.yield (some n))

/-- In the first round of the loop pick any `n : Nat`; then count down from it. The pick is
inside the loop, so the loop variable goes from `none` to `some n` for every `n`. -/
def pickThenCount : Prog Unit (Option Nat) :=
  Prog.repeatCont none countBody (fun b => Prog.pure b)

/-- The loop body of the image of `pickThenCount`. -/
def countL : Option Nat → Act Unit Unit (Option Nat ⊕ Option Nat) :=
  fun b => body (ofVelvet (countBody b))

private def countPost : ForInStep (Option Nat) → Unit → Prop :=
  stepPost
    (fun b' s' => (Act.loop countL b').wp (fun _ _ => True) (fun _ _ => False) s')
    (fun _ _ => True)

private theorem count_step {b : Option Nat}
    (h : (ofVelvet (countBody b)).wp countPost (fun _ _ => False) ()) :
    (Act.loop countL b).wp (fun _ _ => True) (fun _ _ => False) () := by
  refine Act.wpD_loop.2 ?_
  have h1 : (body (ofVelvet (countBody b))).wp
      (Act.sumPost
        (fun b' s' => (Act.loop countL b').wp (fun _ _ => True) (fun _ _ => False) s')
        (fun _ _ => True)) (fun _ _ => False) () := wpD_body.2 h
  exact h1

private theorem count_down (n : Nat) :
    (Act.loop countL (some n)).wp (fun _ _ => True) (fun _ _ => False) () := by
  induction n with
  | zero =>
    refine count_step ?_
    have h1 : (Act.pure (ForInStep.done (some 0)) : Act Unit Unit (ForInStep (Option Nat))).wp
        countPost (fun _ _ => False) () := Act.wpD_pure.2 True.intro
    exact h1
  | succ n ih =>
    refine count_step ?_
    have h1 : (Act.pure (ForInStep.yield (some n)) : Act Unit Unit (ForInStep (Option Nat))).wp
        countPost (fun _ _ => False) () := Act.wpD_pure.2 ih
    exact h1

/-- The arithmetic of both theorems below: no measure in `Nat` is below `m none` at every
`some n` and decreases from `some (n + 1)` to `some n`. -/
private theorem no_measure {I : Option Nat → Prop} {m : Option Nat → Nat}
    (h0 : ∀ n : Nat, I (some n) ∧ m (some n) < m none)
    (hs : ∀ n : Nat, I (some (n + 1)) → I (some n) ∧ m (some n) < m (some (n + 1))) : False := by
  have hge : ∀ n : Nat, n ≤ m (some n) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hlt := (hs n (h0 (n + 1)).1).2
      omega
  have hlt := (h0 (m none)).2
  have hle := hge (m none)
  omega

/-- **Velvet's `wp` at `E = False` is not complete for total correctness: `Nat`.** Every run
of `pickThenCount` halts without error, so total correctness holds of its image; Velvet's
`wp` does not hold. Its total loop rule needs `measure : Option Nat → Nat` with
`measure (some n) < measure none` for every `n` and `measure (some n) < measure (some (n+1))`,
so `n ≤ measure (some n) < measure none` for all `n`. -/
theorem wp_false_incomplete :
    (ofVelvet pickThenCount).wp (fun _ _ => True) (fun _ _ => False) () ∧
      ¬ wp False pickThenCount (fun _ _ => True) () := by
  constructor
  · have h0 : (Act.bind (pickOrFail (fun _ : Nat => True)) fun n =>
        ofVelvet (Prog.pure (ForInStep.yield (some n)) :
          Prog Unit (ForInStep (Option Nat)))).wp countPost (fun _ _ => False) () := by
      refine Act.wpD_bind.2 (wpD_pickOrFail.2 ⟨fun hne => hne ⟨0, True.intro⟩, fun n _ => ?_⟩)
      have h1 : (Act.pure (ForInStep.yield (some n)) :
          Act Unit Unit (ForInStep (Option Nat))).wp countPost (fun _ _ => False) () :=
        Act.wpD_pure.2 (count_down n)
      exact h1
    have h2 : (Act.loop countL none).wp (fun _ _ => True) (fun _ _ => False) () :=
      count_step h0
    have h3 : (Act.bind (Act.loop countL none) fun b => ofVelvet (Prog.pure b)).wp
        (fun _ _ => True) (fun _ _ => False) () := by
      refine Act.wpD_bind.2 (Act.wpD_mono ?_ (fun _ _ he => he) h2)
      intro b t _
      have h4 : (Act.pure b : Act Unit Unit (Option Nat)).wp (fun _ _ => True)
          (fun _ _ => False) t := Act.wpD_pure.2 True.intro
      exact h4
    exact h3
  · intro h
    rcases h with ⟨inv, sp, h1, h2, h3, h4, h5⟩ | ⟨inv, m, h1, h2, h3⟩
    · exact h5 none () h2
    · have hp : (¬ (∃ _a : Nat, True) → False) ∧
          ∀ n : Nat, True → (inv (.yield (some n)) () ∧ m (some n) < m none) :=
        h1 none () h2
      have hstep : ∀ n : Nat, inv (.yield (some (n + 1))) () →
          inv (.yield (some n)) () ∧ m (some n) < m (some (n + 1)) :=
        fun n hn => h1 (some (n + 1)) () hn
      exact no_measure (I := fun b => inv (.yield b) ()) (m := m)
        (fun n => hp.2 n True.intro) hstep

/-- **The step layer's variant rule has the same gap.** No invariant and measure in `Nat`
satisfy the premise of `Act.wpD_loop_var` at `D = False` for the loop of `pickThenCount`'s
image, which halts (`wp_false_incomplete`; its proof uses the fixpoint `Act.wpD_loop`). A
complete rule needs a well-founded order, which is not stated here. -/
theorem loop_var_incomplete :
    ¬ ∃ (I : Option Nat → Unit → Prop) (m : Option Nat → Unit → Nat), I none () ∧
        ∀ a s, I a s → (countL a).wp
          (Act.sumPost (fun a' s' => I a' s' ∧ m a' s' < m a s) (fun _ _ => True))
          (fun _ _ => False) s := by
  intro h
  obtain ⟨I, m, h0, hI⟩ := h
  have hnone : ∀ n : Nat, I (some n) () ∧ m (some n) () < m none () := by
    intro n
    have h1 : (Act.bind (pickOrFail (fun _ : Nat => True)) fun n =>
        ofVelvet (Prog.pure (ForInStep.yield (some n)) :
          Prog Unit (ForInStep (Option Nat)))).wp
        (stepPost (fun a' s' => I a' s' ∧ m a' s' < m none ()) (fun _ _ => True))
        (fun _ _ => False) () := wpD_body.1 (hI none () h0)
    have h2 := (wpD_pickOrFail.1 (Act.wpD_bind.1 h1)).2 n True.intro
    have h3 : (Act.pure (ForInStep.yield (some n)) :
        Act Unit Unit (ForInStep (Option Nat))).wp
        (stepPost (fun a' s' => I a' s' ∧ m a' s' < m none ()) (fun _ _ => True))
        (fun _ _ => False) () := h2
    have h4 : stepPost (fun a' s' => I a' s' ∧ m a' s' < m none ()) (fun _ _ => True)
        (ForInStep.yield (some n)) () := Act.wpD_pure.1 h3
    exact h4
  have hsucc : ∀ n : Nat, I (some (n + 1)) () →
      I (some n) () ∧ m (some n) () < m (some (n + 1)) () := by
    intro n hn
    have h1 : (Act.pure (ForInStep.yield (some n)) :
        Act Unit Unit (ForInStep (Option Nat))).wp
        (stepPost (fun a' s' => I a' s' ∧ m a' s' < m (some (n + 1)) ()) (fun _ _ => True))
        (fun _ _ => False) () := wpD_body.1 (hI (some (n + 1)) () hn)
    have h4 : stepPost (fun a' s' => I a' s' ∧ m a' s' < m (some (n + 1)) ())
        (fun _ _ => True) (ForInStep.yield (some n)) () := Act.wpD_pure.1 h1
    exact h4
  exact no_measure (I := fun b => I b ()) (m := fun b => m b ()) hnone hsucc

end Composed.Velvet
