import Composed.Act

/-!
# Velvet's demonic programs in the step layer

Velvet (verse-lab/velvet ce0dc5c, Lean 4.35) cannot be imported on Lean 4.36, so this file
transcribes its definitions at one instance and proves theorems about the transcription. The
instance is `DemonicT (StateT σ Option)`: assertions are `σ → Prop`, and the exception
postcondition `epost : Unit → Prop` is a single proposition, written `E` here.

* `Prog σ α` is `NonDetT .demonic (StateT σ Option) α` (`Velvet/Core/NonDet/Defs.lean:36-40`)
  without the `Findable` instance of `pickCont`, which only `NonDetT.run` uses.
* `wp E x Q` is `NonDetT.wp x Q E` (`Velvet/Core/NonDet/WP.lean:76-99`), with the lattice
  operations of `σ → Prop` unfolded: `⨆` is `∃`, `⊓` is `∧`, `⊑` is `∀ s, _ → _`, `⌜p⌝` is `p`.
  The demonic `choice` is `NondetMode.choice` (`WP.lean:22-25`), and `div_pre epost` is `E`
  (`Velvet/Core/Partial/Instances.lean:111-112` for `Option`, `143-145` for `StateT`). The `wp`
  of a base computation `c : StateT σ Option β` is `Std.WP`'s: `Q b s'` when `c s = some (b, s')`
  and `E` when `c s = none` (Lean core, not vendored; `Option.wp_bot`, `Instances.lean:53-66`,
  is the `none` case).

Velvet has one slot, `E`, for three things: a base computation that returns `none`, a choice
with no witness, and a loop that may not terminate. The step layer keeps them apart (`fail`,
`Blocks`, `Diverges`), and the image `ofVelvet` maps `none` to `fail ()`. The relation is:

* `wp_iff_of_true`: at `E = True`, Velvet's `wp` is the step layer's partial `wp` with every
  error accepted. This holds for all programs.
* `wp_sound_of_false`: at `E = False`, Velvet's `wp` implies the step layer's total `wpT`.
  `wp_iff_of_false_of_loopFree`: for loop-free programs the two are equal.
* `wp_false_incomplete`: with loops the converse fails. Velvet's total loop rule asks for a
  measure in `Nat`; a loop that first picks any `n : Nat` and then counts down terminates on
  every run and has none.
* `wp_sound`, `wp_iff_of_loopFree`: both cases as one statement about `wpG`, with `E` in the
  error, empty-choice and divergence slots.
* `naive_false_assume`, `naive_false_spin`: "Velvet's `wp` is the step layer's `wp`" is false
  at `E = False`, on `assume False` and on `while true do skip`.
-/

namespace Composed.Velvet

/-- Transcribed: `NonDetT .demonic (StateT σ Option) α`, `Velvet/Core/NonDet/Defs.lean:36-40`.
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

/-- Transcribed: `NonDetT.wp` at `mode := .demonic`, `Velvet/Core/NonDet/WP.lean:76-99`. A
loop is justified by an invariant whose states permit divergence (`inv b ⊑ div_pre epost`,
line 86), or by an invariant and a measure that decreases (lines 88-96). -/
def wp {σ : Type} (E : Prop) : {α : Type} → Prog σ α → (α → σ → Prop) → σ → Prop
  | _, .pure a, post, s => post a s
  | _, .vis c f, post, s => optPost E (fun b s' => wp E (f b) post s') (c s)
  | _, .pickCont _ p f, post, s => (¬ (∃ a, p a) → E) ∧ ∀ a, p a → wp E (f a) post s
  | _, .repeatCont (β := β) init f cont, post, s =>
      (∃ (inv : β → σ → Prop) (stepPost : β → ForInStep β → σ → Prop),
        (∀ b s, inv b s → wp E (f b) (stepPost b) s) ∧
        inv init s ∧
        (∀ b b' s, stepPost b (.yield b') s → inv b' s) ∧
        (∀ b b' s, stepPost b (.done b') s → wp E (cont b') post s) ∧
        (∀ b s, inv b s → E)) ∨
      (∃ (inv : ForInStep β → σ → Prop) (measure : β → Nat),
        (∀ b s, inv (.yield b) s →
          wp E (f b) (Act.stepPost (fun b' s => inv (.yield b') s ∧ measure b' < measure b)
            (fun b' s => inv (.done b') s)) s) ∧
        inv (.yield init) s ∧
        (∀ b s, inv (.done b) s → wp E (cont b) post s))

/-- The image of a base computation's result: `none` is a failure. -/
def visStep {σ α β : Type} (r : Option (β × σ)) (k : β → Act σ Unit α) : Act σ Unit α :=
  match r with
  | none => Act.fail ()
  | some p => Act.set p.2 (k p.1)

/-- The image of a Velvet program in the step layer. `vis` takes any `StateT σ Option β`
computation, so its image reads the state and runs the computation on it. -/
def ofVelvet {σ : Type} : {α : Type} → Prog σ α → Act σ Unit α
  | _, .pure a => Act.pure a
  | _, .vis c f => Act.get (fun s => visStep (c s) (fun b => ofVelvet (f b)))
  | _, .pickCont _ p f => Act.pick (Dom.pred p) (fun a => ofVelvet (f a))
  | _, .repeatCont init f cont =>
      Act.iter init (fun b => ofVelvet (f b)) (fun b => ofVelvet (cont b))

/-- Programs without `repeatCont`. -/
inductive LoopFree {σ : Type} : {α : Type} → Prog σ α → Prop where
  | pure {α : Type} {a : α} : LoopFree (Prog.pure a : Prog σ α)
  | vis {α β : Type} {c : σ → Option (β × σ)} {f : β → Prog σ α} (h : ∀ b, LoopFree (f b)) :
      LoopFree (Prog.vis c f)
  | pickCont {α τ : Type} {p : τ → Prop} {f : τ → Prog σ α} (h : ∀ a, LoopFree (f a)) :
      LoopFree (Prog.pickCont τ p f)

variable {σ : Type}

/-! ## `E = True`: partial correctness -/

/-- Velvet's `wp`, at any `E`, implies the step layer's partial `wp` with errors accepted. -/
theorem wp_partial : ∀ {α : Type} (x : Prog σ α) (E : Prop) (Q : α → σ → Prop) (s : σ),
    wp E x Q s → (ofVelvet x).wp Q (fun _ _ => True) s := by
  intro α x
  induction x with
  | pure a =>
    intro E Q s h
    exact Act.wp_pure.2 h
  | vis c f ih =>
    intro E Q s h
    have h' : optPost E (fun b s' => wp E (f b) Q s') (c s) := h
    show (Act.get (fun s => visStep (c s) (fun b => ofVelvet (f b)))).wp Q (fun _ _ => True) s
    refine Act.wp_get.2 ?_
    revert h'
    cases c s with
    | none =>
      intro _ o ho
      have ho' := Act.run_fail.1 ho
      subst ho'
      exact True.intro
    | some p =>
      intro h'
      exact Act.wp_set.2 (ih p.1 E Q p.2 h')
  | pickCont τ p f ih =>
    intro E Q s h
    have h' : (¬ (∃ a, p a) → E) ∧ ∀ a, p a → wp E (f a) Q s := h
    exact Act.wp_pick.2 (fun a ha => ih a E Q s (h'.2 a ha))
  | repeatCont init f cont ihf ihc =>
    intro E Q s h
    rcases h with ⟨inv, sp, h1, h2, h3, h4, _⟩ | ⟨inv, m, h1, h2, h3⟩
    · refine Act.wp_iter_inv (I := inv) (fun b s hI =>
        Act.wp_mono (fun r t hr => ?_) (fun _ _ h => h) (ihf b E (sp b) s (h1 b s hI))) h2
      cases r with
      | done b' => exact ihc b' E Q t (h4 b b' t hr)
      | yield b' => exact h3 b b' t hr
    · refine Act.wp_iter_inv (I := fun b s => inv (.yield b) s) (fun b s hI =>
        Act.wp_mono (fun r t hr => ?_) (fun _ _ h => h) (ihf b E _ s (h1 b s hI))) h2
      cases r with
      | done b' => exact ihc b' E Q t (h3 b' t hr)
      | yield b' =>
        have hr' : inv (.yield b') t ∧ m b' < m b := hr
        exact hr'.1

/-- At `E = True` the converse holds: the step layer's `wp` of a loop is itself an invariant
for Velvet's partial loop rule. -/
theorem wp_partial_complete : ∀ {α : Type} (x : Prog σ α) (E : Prop), E →
    ∀ (Q : α → σ → Prop) (s : σ), (ofVelvet x).wp Q (fun _ _ => True) s → wp E x Q s := by
  intro α x
  induction x with
  | pure a =>
    intro E _ Q s h
    exact (Act.wp_pure (b := a) (Q := Q) (E := fun _ _ => True) (s := s)).1 h
  | vis c f ih =>
    intro E hE Q s h
    have h1 : (visStep (c s) (fun b => ofVelvet (f b))).wp Q (fun _ _ => True) s :=
      Act.wp_get.1 h
    show optPost E (fun b s' => wp E (f b) Q s') (c s)
    revert h1
    cases c s with
    | none => intro _; exact hE
    | some p =>
      intro h1
      exact ih p.1 E hE Q p.2 (Act.wp_set.1 h1)
  | pickCont τ p f ih =>
    intro E hE Q s h
    exact And.intro (fun _ => hE) (fun a ha => ih a E hE Q s (Act.wp_pick.1 h a ha))
  | repeatCont init f cont ihf ihc =>
    intro E hE Q s h
    have hgoal : ∃ (inv : _ → σ → Prop) (sp : _ → ForInStep _ → σ → Prop),
        (∀ b s, inv b s → wp E (f b) (sp b) s) ∧
        inv init s ∧
        (∀ b b' s, sp b (.yield b') s → inv b' s) ∧
        (∀ b b' s, sp b (.done b') s → wp E (cont b') Q s) ∧
        (∀ b s, inv b s → E) := by
      refine ⟨fun b s => (Act.iter b (fun b => ofVelvet (f b))
          (fun b => ofVelvet (cont b))).wp Q (fun _ _ => True) s,
        fun _ => Act.stepPost
          (fun b' s => (Act.iter b' (fun b => ofVelvet (f b))
            (fun b => ofVelvet (cont b))).wp Q (fun _ _ => True) s)
          (fun b' s => (ofVelvet (cont b')).wp Q (fun _ _ => True) s),
        ?_, h, ?_, ?_, fun _ _ _ => hE⟩
      · intro b s hI
        exact ihf b E hE _ s (Act.wp_iter.1 hI)
      · intro b b' s h'
        exact h'
      · intro b b' s h'
        exact ihc b' E hE Q s h'
    exact Or.inl hgoal

/-- **Velvet at `E = True`.** Velvet's `wp` is the step layer's partial `wp` in which every
error is accepted: `none`, an empty choice and divergence all satisfy it, on both sides. -/
theorem wp_iff_of_true {α : Type} (x : Prog σ α) {E : Prop} (hE : E) (Q : α → σ → Prop)
    (s : σ) : wp E x Q s ↔ (ofVelvet x).wp Q (fun _ _ => True) s :=
  ⟨wp_partial x E Q s, wp_partial_complete x E hE Q s⟩

/-! ## `E = False`: total correctness -/

/-- **Velvet at `E = False`, soundness.** Velvet's `wp` implies the step layer's total `wpT`:
no `none`, no empty choice, no divergence, and the postcondition on every result. -/
theorem wp_sound_of_false : ∀ {α : Type} (x : Prog σ α) (Q : α → σ → Prop) (s : σ),
    wp False x Q s → (ofVelvet x).wpT Q (fun _ _ => False) s := by
  intro α x
  induction x with
  | pure a =>
    intro Q s h
    exact Act.wpT_pure.2 h
  | vis c f ih =>
    intro Q s h
    have h' : optPost False (fun b s' => wp False (f b) Q s') (c s) := h
    show (Act.get (fun s => visStep (c s) (fun b => ofVelvet (f b)))).wpT Q
      (fun _ _ => False) s
    refine Act.wpT_get.2 ?_
    revert h'
    cases c s with
    | none => intro h'; exact False.elim h'
    | some p =>
      intro h'
      exact Act.wpT_set.2 (ih p.1 Q p.2 h')
  | pickCont τ p f ih =>
    intro Q s h
    have h' : (¬ (∃ a, p a) → False) ∧ ∀ a, p a → wp False (f a) Q s := h
    exact Act.wpT_pick.2 ⟨Classical.byContradiction h'.1, fun a ha => ih a Q s (h'.2 a ha)⟩
  | repeatCont init f cont ihf ihc =>
    intro Q s h
    rcases h with ⟨inv, sp, h1, h2, h3, h4, h5⟩ | ⟨inv, m, h1, h2, h3⟩
    · exact False.elim (h5 init s h2)
    · refine Act.wpT_iter_measure (I := fun b s => inv (.yield b) s) (m := m) (fun b s hI =>
        Act.wpT_mono (fun r t hr => ?_) (fun _ _ h => h) (ihf b _ s (h1 b s hI))) h2
      cases r with
      | done b' => exact ihc b' Q t (h3 b' t hr)
      | yield b' => exact hr

/-- For loop-free programs the converse holds. -/
theorem wp_complete_of_false_of_loopFree : ∀ {α : Type} (x : Prog σ α), LoopFree x →
    ∀ (Q : α → σ → Prop) (s : σ), (ofVelvet x).wpT Q (fun _ _ => False) s → wp False x Q s := by
  intro α x
  induction x with
  | pure a =>
    intro _ Q s h
    exact (Act.wpT_pure (b := a) (Q := Q) (E := fun _ _ => False) (s := s)).1 h
  | vis c f ih =>
    intro hlf Q s h
    have hf : ∀ b, LoopFree (f b) := by
      cases hlf with
      | vis hf => exact hf
    have h1 : (visStep (c s) (fun b => ofVelvet (f b))).wpT Q (fun _ _ => False) s :=
      Act.wpT_get.1 h
    show optPost False (fun b s' => wp False (f b) Q s') (c s)
    revert h1
    cases c s with
    | none =>
      intro h1
      exact (Act.wpT_fail (e := ()) (Q := Q) (E := fun _ _ => False) (s := s)).1 h1
    | some p =>
      intro h1
      exact ih p.1 (hf p.1) Q p.2 (Act.wpT_set.1 h1)
  | pickCont τ p f ih =>
    intro hlf Q s h
    have hf : ∀ a, LoopFree (f a) := by
      cases hlf with
      | pickCont hf => exact hf
    have h1 := Act.wpT_pick.1 h
    exact And.intro (fun hne => hne h1.1) (fun a ha => ih a (hf a) Q s (h1.2 a ha))
  | repeatCont init f cont ihf ihc =>
    intro hlf
    cases hlf

/-- **Velvet at `E = False`, loop-free.** Velvet's `wp` is the step layer's total `wpT`. -/
theorem wp_iff_of_false_of_loopFree {α : Type} (x : Prog σ α) (hx : LoopFree x)
    (Q : α → σ → Prop) (s : σ) :
    wp False x Q s ↔ (ofVelvet x).wpT Q (fun _ _ => False) s :=
  ⟨wp_sound_of_false x Q s, wp_complete_of_false_of_loopFree x hx Q s⟩

/-! ## Both cases as one statement -/

theorem wp_congr_E : ∀ {α : Type} (x : Prog σ α) (E E' : Prop), (E ↔ E') →
    ∀ (Q : α → σ → Prop) (s : σ), wp E x Q s ↔ wp E' x Q s := by
  intro α x E E' h
  have h' : E = E' := propext h
  subst h'
  intro Q s
  exact Iff.rfl

/-- **Velvet's `wp` is sound for the step layer**, at any `E`: it implies the four-outcome
`wpG` with `E` as the postcondition of an error, of an empty choice and of divergence. -/
theorem wp_sound {α : Type} (x : Prog σ α) (E : Prop) (Q : α → σ → Prop) (s : σ)
    (h : wp E x Q s) : (ofVelvet x).wpG Q (fun _ _ => E) E E s := by
  by_cases hE : E
  · exact ⟨Act.wp_mono (fun _ _ h => h) (fun _ _ _ => hE) (wp_partial x E Q s h),
      fun _ => hE, fun _ => hE⟩
  · have h1 : wp False x Q s := (wp_congr_E x E False ⟨hE, False.elim⟩ Q s).1 h
    have h2 := Act.wpT_iff_wpG.1 (wp_sound_of_false x Q s h1)
    exact ⟨Act.wp_mono (fun _ _ h => h) (fun _ _ hf => False.elim hf) h2.1,
      fun hb => False.elim (h2.2.1 hb), fun hd => False.elim (h2.2.2 hd)⟩

/-- **Velvet's `wp` is the step layer's `wpG` on loop-free programs**, at any `E`. -/
theorem wp_iff_of_loopFree {α : Type} (x : Prog σ α) (hx : LoopFree x) (E : Prop)
    (Q : α → σ → Prop) (s : σ) :
    wp E x Q s ↔ (ofVelvet x).wpG Q (fun _ _ => E) E E s := by
  refine ⟨wp_sound x E Q s, fun h => ?_⟩
  by_cases hE : E
  · exact wp_partial_complete x E hE Q s (Act.wp_mono (fun _ _ h => h) (fun _ _ _ => True.intro) h.1)
  · have h1 : (ofVelvet x).wpT Q (fun _ _ => False) s :=
      Act.wpT_iff_wpG.2 ⟨Act.wp_mono (fun _ _ h => h) (fun _ _ he => hE he) h.1,
        fun hb => hE (h.2.1 hb), fun hd => hE (h.2.2 hd)⟩
    exact (wp_congr_E x E False ⟨hE, False.elim⟩ Q s).2
      (wp_complete_of_false_of_loopFree x hx Q s h1)

/-! ## Counterexamples -/

/-- `assume False`: a choice with no witness (`NonDetT.assume'`, `Defs.lean:120-121`). -/
def assumeFalse : Prog Unit Unit := Prog.pickCont Unit (fun _ => False) (fun _ => Prog.pure ())

/-- `while true do skip`. -/
def spin : Prog Unit Unit :=
  Prog.repeatCont () (fun _ => Prog.pure (ForInStep.yield ())) (fun b => Prog.pure b)

/-- **The naive embedding is false at `E = False`, on an empty choice.** The step layer's
partial `wp` holds of `assume False`, which has no outcome; Velvet's `wp` does not, because it
asks for `E` when a choice has no witness. -/
theorem naive_false_assume :
    (ofVelvet assumeFalse).wp (fun _ _ => True) (fun _ _ => False) () ∧
      ¬ wp False assumeFalse (fun _ _ => True) () := by
  constructor
  · exact Act.wp_pick.2 (fun _ ha => False.elim ha)
  · intro h
    have h' : (¬ (∃ _a : Unit, False) → False) ∧
        ∀ a : Unit, False → wp False (Prog.pure ()) (fun _ _ => True) () := h
    exact h'.1 (fun hex => hex.elim (fun _ hf => hf))

/-- **The naive embedding is false at `E = False`, on divergence.** The step layer's partial
`wp` holds of `while true do skip`, with any postcondition; Velvet's `wp` does not: the partial
loop rule needs `E`, and no measure decreases. -/
theorem naive_false_spin :
    (ofVelvet spin).wp (fun _ _ => False) (fun _ _ => False) () ∧
      (ofVelvet spin).Diverges () ∧
      ¬ wp False spin (fun _ _ => True) () := by
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    exact absurd ho Act.not_run_spin
  · exact Act.diverges_spin
  · intro h
    rcases h with ⟨inv, sp, h1, h2, h3, h4, h5⟩ | ⟨inv, m, h1, h2, h3⟩
    · exact h5 () () h2
    · have h' : inv (.yield ()) () ∧ m () < m () := h1 () () h2
      exact Nat.lt_irrefl _ h'.2

/-- A loop over `Option Nat`: from `none`, pick any `n` and go to `some n`; from `some (n+1)`
go to `some n`; stop at `some 0`. -/
def countBody : Option Nat → Prog Unit (ForInStep (Option Nat))
  | none => Prog.pickCont Nat (fun _ => True) (fun n => Prog.pure (ForInStep.yield (some n)))
  | some 0 => Prog.pure (ForInStep.done (some 0))
  | some (n + 1) => Prog.pure (ForInStep.yield (some n))

/-- Pick any `n : Nat`, then count down from it. -/
def pickThenCount : Prog Unit (Option Nat) :=
  Prog.repeatCont none countBody (fun b => Prog.pure b)

private def countB : Option Nat → Act Unit Unit (ForInStep (Option Nat)) :=
  fun b => ofVelvet (countBody b)

private def countK : Option Nat → Act Unit Unit (Option Nat) :=
  fun b => ofVelvet (Prog.pure b)

private def countPost : ForInStep (Option Nat) → Unit → Prop :=
  Act.stepPost
    (fun b' s' => (Act.iter b' countB countK).wpT (fun _ _ => True) (fun _ _ => False) s')
    (fun b' s' => (countK b').wpT (fun _ _ => True) (fun _ _ => False) s')

private theorem count_down (n : Nat) :
    (Act.iter (some n) countB countK).wpT (fun _ _ => True) (fun _ _ => False) () := by
  induction n with
  | zero =>
    have h0 : (countK (some 0)).wpT (fun _ _ => True) (fun _ _ => False) () :=
      Act.wpT_pure.2 True.intro
    have h1 : (countB (some 0)).wpT countPost (fun _ _ => False) () := Act.wpT_pure.2 h0
    exact Act.wpT_iter.2 h1
  | succ n ih =>
    have h1 : (countB (some (n + 1))).wpT countPost (fun _ _ => False) () :=
      Act.wpT_pure.2 ih
    exact Act.wpT_iter.2 h1

/-- **Velvet's `wp` at `E = False` is not complete for total correctness.** Every run of
`pickThenCount` terminates without error or empty choice, so the step layer's `wpT` holds; but
Velvet's `wp` does not. Its total loop rule needs `measure : Option Nat → Nat` with
`measure (some n) < measure none` for every `n` and `measure (some n) < measure (some (n+1))`,
so `n ≤ measure (some n) < measure none` for all `n`. -/
theorem wp_false_incomplete :
    (ofVelvet pickThenCount).wpT (fun _ _ => True) (fun _ _ => False) () ∧
      ¬ wp False pickThenCount (fun _ _ => True) () := by
  constructor
  · have hex : ∃ x : Nat, (Dom.pred (fun _ : Nat => True)).Mem x := ⟨0, True.intro⟩
    have hall : ∀ n : Nat, (Dom.pred (fun _ : Nat => True)).Mem n →
        (ofVelvet (Prog.pure (ForInStep.yield (some n)) :
          Prog Unit (ForInStep (Option Nat)))).wpT countPost (fun _ _ => False) () :=
      fun n _ => Act.wpT_pure.2 (count_down n)
    have h1 : (countB none).wpT countPost (fun _ _ => False) () :=
      Act.wpT_pick.2 ⟨hex, hall⟩
    have h2 : (Act.iter none countB countK).wpT (fun _ _ => True) (fun _ _ => False) () :=
      Act.wpT_iter.2 h1
    exact h2
  · intro h
    rcases h with ⟨inv, sp, h1, h2, h3, h4, h5⟩ | ⟨inv, m, h1, h2, h3⟩
    · exact h5 none () h2
    · have hp : (¬ (∃ _a : Nat, True) → False) ∧
          ∀ n : Nat, True → (inv (.yield (some n)) () ∧ m (some n) < m none) :=
        h1 none () h2
      have hstep : ∀ n : Nat, inv (.yield (some (n + 1))) () →
          inv (.yield (some n)) () ∧ m (some n) < m (some (n + 1)) :=
        fun n hn => h1 (some (n + 1)) () hn
      have hge : ∀ n : Nat, n ≤ m (some n) := by
        intro n
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih =>
          have hlt := (hstep n (hp.2 (n + 1) True.intro).1).2
          omega
      have hlt := (hp.2 (m none) True.intro).2
      have hle := hge (m none)
      omega

end Composed.Velvet
