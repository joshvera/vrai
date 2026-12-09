import Lean
import Velvet.Core.NonDet.WP
import Velvet.Core.Partial.Instances
import Composed.Velvet
import Composed.Finite

/-!
# The Velvet transcription is Velvet

`Composed/Velvet.lean` transcribes Velvet's demonic programs and their `wp` (verse-lab/velvet
ce0dc5c) because Velvet cannot be imported on Lean 4.36. This package builds on Lean 4.35
against Velvet at that commit and relates the transcription to the original, at the instance
`DemonicT (StateT σ Option)` and universe `Type`.

The transcription is not definitionally the original: `Prog` drops the `Findable` instance of
`pickCont`, and `wp` unfolds the lattice operations of `σ → Prop`. So the statements are a
translation and theorems, not `rfl`:

* `toTrans : VProg σ α → Prog σ α` is structural and forgets the `Findable` instance.
* `wp_eq`: `NonDetT.wp x post epost = Composed.Velvet.wp (epost ()) (toTrans x) post`. Velvet's
  exception postcondition is `epost : Unit → Prop`; the transcription's `E` is `epost ()`.
  Velvet's `div_pre epost : σ → Prop` at this instance is `fun _ => epost ()`
  (`div_pre_eq`, by `rfl`).
* `ofTrans : Prog σ α → VProg σ α` is a section, `toTrans (ofTrans p) = p`, using a classical
  `Findable` instance for every predicate. So `toTrans` is surjective, and `wp_ofTrans` reads
  the transcription's `wp` at any `E : Prop` as Velvet's `wp` of an original program.
* `wp_sound`, `wp_iff`: the theorems of `Composed/Velvet.lean` with Velvet's own `wp` on the
  left.
* `countState`, `pickThenCount`: the two counterexamples written as Velvet programs, with
  Velvet's own `Findable` instance. `wp_false_incomplete_state` and `wp_false_incomplete` say
  that Velvet's `wp` at `epost = fun _ => False` fails for them, while their images in the
  step layer are totally correct.
* `naive_false_assume`, `naive_false_spin`: the two remaining counterexamples of
  `Composed/Velvet.lean`, on Velvet's `assume' False` and on `spin`.
* `wp_iff_eval`: the key theorem of `Composed/Finite.lean` (Velvet's `wp` of a listed program
  is a check of the outcomes `Act.eval` lists) with Velvet's own `wp` on the left. This
  package compiles `Composed/Finite.lean`; its other theorems about `Composed.Velvet.wp` are
  not restated and transfer by `wp_eq`.

**Scope.** Only Velvet's `wp` is related to the transcription. The image `ofVelvet` in the
step layer is defined in `Composed/Velvet.lean`; nothing here relates it to Velvet's
executable semantics `NonDetT.run` or to Velvet's soundness theorems. So `wp_sound` and
`wp_iff` relate Velvet's `wp` to that image, and the incompleteness results
(`wp_false_incomplete_state`, `wp_false_incomplete`, `naive_false_spin`) say that Velvet's
`wp` is incomplete for total correctness of the image. They are statements about Velvet's
programs as far as the image is their intended semantics, which is not proved here.
-/

open Std.WP Lean.Order

namespace InteropVelvet

open Composed.Velvet (Prog LoopFree ofVelvet)

/-- Velvet's demonic programs over `StateT σ Option`, at universe `Type`. -/
abbrev VProg (σ α : Type) : Type 1 := NonDetT .demonic (StateT σ Option) α

/-- The transcription of a Velvet program: the same tree without the `Findable` instances. -/
def toTrans {σ : Type} : {α : Type} → VProg σ α → Prog σ α
  | _, .pure a => .pure a
  | _, .vis c f => .vis c fun b => toTrans (f b)
  | _, @NonDetT.pickCont _ _ _ τ p _ f => .pickCont τ p fun a => toTrans (f a)
  | _, .repeatCont init f cont =>
      .repeatCont init (fun b => toTrans (f b)) fun b => toTrans (cont b)

variable {σ α : Type}

/-- Velvet's `div_pre` at `StateT σ Option` (`Partial/Instances.lean:112,145`): the weakest
precondition of divergence is `epost ()` in every state. -/
theorem div_pre_eq (epost : Unit → Prop) :
    WPPartial.WPPartial.divergence_pre (StateT σ Option) epost = fun _ : σ => epost () := rfl

/-- **Velvet's `wp` is the transcribed `wp`**, pointwise, with `E := epost ()`. -/
theorem wp_iff_trans (x : VProg σ α) (post : α → σ → Prop) (epost : Unit → Prop) (s : σ) :
    NonDetT.wp x post epost s ↔ Composed.Velvet.wp (epost ()) (toTrans x) post s := by
  induction x generalizing s with
  | pure a => exact Iff.rfl
  | vis c f ih =>
    show Std.WP.wp c (fun b => NonDetT.wp (f b) post epost) epost s ↔
      Composed.Velvet.optPost (epost ())
        (fun b s' => Composed.Velvet.wp (epost ()) (toTrans (f b)) post s') (c s)
    rw [StateT.wp_apply_eq]
    show pushOption _ epost (c s) ↔ _
    cases c s with
    | none => exact Iff.rfl
    | some p => exact ih p.1 post p.2
  | pickCont τ p f ih =>
    show NondetMode.demonic.choice p (fun t => NonDetT.wp (f t) post epost)
        (fun _ => epost ()) s ↔
      ((¬ (∃ a, p a) → epost ()) ∧
        ∀ a, p a → Composed.Velvet.wp (epost ()) (toTrans (f a)) post s)
    simp [NondetMode.choice, ih]
  | @repeatCont _ β init f cont ihf ihc =>
    have hm : ∀ (i : ForInStep β → σ → Prop) (m : β → Nat) (b : β),
        (fun r => match r with
          | .yield b' => i (.yield b') ⊓ ⌜m b' < m b⌝
          | .done b' => i (.done b')) =
        Composed.Velvet.stepPost (fun b' s => i (.yield b') s ∧ m b' < m b)
          (fun b' s => i (.done b') s) := by
      intro i m b
      funext r s
      cases r <;> simp [Composed.Velvet.stepPost]
    have hf := fun i m b s => congrArg (fun P => NonDetT.wp (f b) P epost s) (hm i m b)
    simp only [NonDetT.wp, Composed.Velvet.wp, toTrans, ← ihf, ← ihc, join_apply,
      iSup_apply, meet_apply, CompleteLattice.ofProp_apply, ofProp_prop_eq, le_iff_forall_le_1,
      le_prop_eq_imp, iSup_prop_eq_exists, meet_prop_eq_and, join_prop_eq_or]
    constructor
    · rintro (⟨i, x, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ | ⟨i, m, ⟨h1, h2⟩, h3⟩)
      · exact Or.inl ⟨i, x, h1, h2, h3, h4, h5⟩
      · exact Or.inr ⟨i, m, fun b s hi => (hf i m b s).mp (h1 b s hi), h2, h3⟩
    · rintro (⟨i, x, h1, h2, h3, h4, h5⟩ | ⟨i, m, h1, h2, h3⟩)
      · exact Or.inl ⟨i, x, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      · exact Or.inr ⟨i, m, ⟨fun b s hi => (hf i m b s).mpr (h1 b s hi), h2⟩, h3⟩

/-- **Velvet's `wp` is the transcribed `wp`**, as an equation of predicate transformers. -/
theorem wp_eq (x : VProg σ α) (post : α → σ → Prop) (epost : Unit → Prop) :
    NonDetT.wp x post epost = Composed.Velvet.wp (epost ()) (toTrans x) post :=
  funext fun s => propext (wp_iff_trans x post epost s)

/-! ## Every transcribed program is the transcription of a Velvet program -/

/-- A `Findable` instance for any predicate, by excluded middle and choice. Not computable:
`NonDetT.run` cannot execute it. -/
@[instance_reducible] noncomputable def classicalFindable {τ : Type} (p : τ → Prop) : Findable p :=
  open Classical in
  { find := fun _ => if h : ∃ x, p x then some (Classical.choose h) else none
    find_none := by
      intro h x hx
      have hex : ∃ x, p x := ⟨x, hx⟩
      simp [hex] at h
    find_some_p := by
      intro x h
      split at h
      · next hex =>
        cases h
        exact Classical.choose_spec hex
      · cases h }

/-- A Velvet program with a given transcription, with `classicalFindable` at every choice. -/
noncomputable def ofTrans {σ : Type} : {α : Type} → Prog σ α → VProg σ α
  | _, .pure a => .pure a
  | _, .vis c f => .vis (m := StateT σ Option) c fun b => ofTrans (f b)
  | _, .pickCont τ p f => @NonDetT.pickCont _ _ _ τ p (classicalFindable p) fun a => ofTrans (f a)
  | _, .repeatCont init f cont =>
      .repeatCont init (fun b => ofTrans (f b)) fun b => ofTrans (cont b)

/-- `ofTrans` is a section of `toTrans`. -/
theorem toTrans_ofTrans (p : Prog σ α) : toTrans (ofTrans p) = p := by
  induction p with
  | pure a => rfl
  | vis c f ih => simp only [ofTrans, toTrans, ih]
  | pickCont τ p f ih => simp only [ofTrans, toTrans, ih]
  | repeatCont init f cont ihf ihc => simp only [ofTrans, toTrans, ihf, ihc]

/-- **`toTrans` is surjective.** -/
theorem toTrans_surjective (p : Prog σ α) : ∃ x : VProg σ α, toTrans x = p :=
  ⟨ofTrans p, toTrans_ofTrans p⟩

/-- The transcribed `wp`, at any `E`, is Velvet's `wp` of an original program. -/
theorem wp_ofTrans (E : Prop) (p : Prog σ α) (post : α → σ → Prop) :
    Composed.Velvet.wp E p post = NonDetT.wp (ofTrans p) post (fun _ => E) := by
  rw [wp_eq, toTrans_ofTrans]

/-! ## The theorems of `Composed/Velvet.lean`, about Velvet's `wp` -/

/-- **Velvet's `wp` is sound for the step layer**: it implies `Act.wpD` of the image, with
`epost ()` as the postcondition of an error and of divergence. -/
theorem wp_sound (x : VProg σ α) (post : α → σ → Prop) (epost : Unit → Prop) (s : σ)
    (h : NonDetT.wp x post epost s) :
    (ofVelvet (toTrans x)).wpD (epost ()) post (fun _ _ => epost ()) s :=
  Composed.Velvet.wp_sound _ _ _ _ ((wp_iff_trans x post epost s).1 h)

/-- **Velvet's `wp` in the step layer.** When `epost ()` holds or the program is loop-free,
Velvet's `wp` is `Act.wpD` of the image. -/
theorem wp_iff (x : VProg σ α) (post : α → σ → Prop) (epost : Unit → Prop)
    (hx : epost () ∨ LoopFree (toTrans x)) (s : σ) :
    NonDetT.wp x post epost s ↔
      (ofVelvet (toTrans x)).wpD (epost ()) post (fun _ _ => epost ()) s :=
  (wp_iff_trans x post epost s).trans (Composed.Velvet.wp_iff _ _ hx _ _)

/-! ## The counterexamples, as Velvet programs -/

/-- `while state ≠ 0 do state := state - 1`, with loop variable `Unit`: a Velvet program
without `pickCont`. -/
def countState : VProg Nat Unit :=
  .repeatCont ()
    (fun _ => .vis (m := StateT Nat Option) (fun s => some (s, s - 1)) fun n =>
      .pure (Composed.Velvet.stateStep n))
    (fun b => .pure b)

theorem toTrans_countState : toTrans countState = Composed.Velvet.countState := rfl

/-- In the first round pick any `n : Nat`, then count down from it. The `Findable` instance
is Velvet's `Findable.of_inhabited`, so `NonDetT.run` executes this program. -/
def countBody : Option Nat → VProg Unit (ForInStep (Option Nat))
  | none => .pickCont Nat (fun _ => True) fun n => .pure (.yield (some n))
  | some 0 => .pure (.done (some 0))
  | some (n + 1) => .pure (.yield (some n))

/-- See `countBody`. -/
def pickThenCount : VProg Unit (Option Nat) := .repeatCont none countBody fun b => .pure b

theorem toTrans_pickThenCount : toTrans pickThenCount = Composed.Velvet.pickThenCount := by
  have h : (fun b => toTrans (countBody b)) = Composed.Velvet.countBody := by
    funext b
    match b with
    | none => rfl
    | some 0 => rfl
    | some (n + 1) => rfl
  show Prog.repeatCont none (fun b => toTrans (countBody b)) (fun b => Prog.pure b) = _
  rw [h]
  rfl

/-- **Velvet's `wp` at `epost = False` is not complete for total correctness: the state.**
The image of `countState` halts without error from every state, and Velvet's `wp` fails from
state `1`. -/
theorem wp_false_incomplete_state :
    (∀ t, (ofVelvet (toTrans countState)).wp (fun _ _ => True) (fun _ _ => False) t) ∧
      ¬ NonDetT.wp countState (fun _ _ => True) (fun _ => False) 1 := by
  rw [wp_eq, toTrans_countState]
  exact Composed.Velvet.wp_false_incomplete_state

/-- **Velvet's `wp` at `epost = False` is not complete for total correctness: `Nat`.** Every
run of the image of `pickThenCount` halts without error, and Velvet's `wp` does not hold. -/
theorem wp_false_incomplete :
    (ofVelvet (toTrans pickThenCount)).wp (fun _ _ => True) (fun _ _ => False) () ∧
      ¬ NonDetT.wp pickThenCount (fun _ _ => True) (fun _ => False) () := by
  rw [wp_eq, toTrans_pickThenCount]
  exact Composed.Velvet.wp_false_incomplete

/-- Velvet's `assume' False` is the transcription's `assumeFalse`. -/
theorem toTrans_assumeFalse :
    toTrans (NonDetT.assume' False : VProg Unit Unit) = Composed.Velvet.assumeFalse := rfl

/-- **The naive image is wrong**, on Velvet's `assume' False`
(`Composed.Velvet.naive_false_assume`). If an empty choice stays an empty choice (`Act.pick`)
instead of becoming `fail`, total correctness holds of it in the step layer, and Velvet's `wp`
at `epost = fun _ => False` does not. -/
theorem naive_false_assume :
    (Composed.Act.pick (.pred fun _ : Unit => False) : Composed.Act Unit Unit Unit).wp
        (fun _ _ => True) (fun _ _ => False) () ∧
      ¬ NonDetT.wp (NonDetT.assume' False : VProg Unit Unit) (fun _ _ => True)
        (fun _ => False) () := by
  rw [wp_eq, toTrans_assumeFalse]
  exact Composed.Velvet.naive_false_assume

/-- `while true do skip`, as a Velvet program. -/
def spin : VProg Unit Unit := .repeatCont () (fun _ => .pure (.yield ())) fun b => .pure b

theorem toTrans_spin : toTrans spin = Composed.Velvet.spin := rfl

/-- **The divergence conjunct is needed**, on a Velvet program
(`Composed.Velvet.naive_false_spin`). `spin` satisfies the `wlp` of its image with any
postcondition, its image diverges, and Velvet's `wp` at `epost = fun _ => False` fails. -/
theorem naive_false_spin :
    (ofVelvet (toTrans spin)).wlp (fun _ _ => False) (fun _ _ => False) () ∧
      (ofVelvet (toTrans spin)).Diverges () ∧
      ¬ NonDetT.wp spin (fun _ _ => True) (fun _ => False) () := by
  rw [wp_eq, toTrans_spin]
  exact Composed.Velvet.naive_false_spin

/-! ## `Composed/Finite.lean`, about Velvet's `wp` -/

/-- **Velvet's `wp` of a listed program, by `eval`** (`Composed.Velvet.wp_iff_eval`). Where
`wp_iff` holds and the search through the listed image never gave up, Velvet's own `wp` is a
check of the listed outcomes. -/
theorem wp_iff_eval (x : VProg σ α) (w : Composed.Velvet.Listing (toTrans x))
    (post : α → σ → Prop) (epost : Unit → Prop) (hx : epost () ∨ LoopFree (toTrans x))
    {s : σ} {n : Nat} (h : none ∉ Composed.Act.eval n (Composed.Velvet.ofVelvetL w) s) :
    NonDetT.wp x post epost s ↔
      ∀ o, some o ∈ Composed.Act.eval n (Composed.Velvet.ofVelvetL w) s →
        o.post post (fun _ _ => epost ()) :=
  (wp_iff_trans x post epost s).trans (Composed.Velvet.wp_iff_eval w hx h)

end InteropVelvet

/-! ## Axioms

Every constant in this package's namespace is checked, not a hand-kept list: the build fails
if one depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`
(`sorryAx` included). One line is logged per theorem, in the format of `#print axioms`. -/

open Lean Elab Command in
run_cmd
  let ns := `InteropVelvet
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let names := (← getEnv).constants.fold (init := #[]) fun acc n _ =>
    if ns.isPrefixOf n then acc.push n else acc
  let mut bad : Array MessageData := #[]
  let mut theorems := 0
  for n in names.qsort Name.lt do
    let axioms := (← collectAxioms n).qsort Name.lt
    unless axioms.all allowed.contains do
      bad := bad.push m!"'{n}' depends on axioms: {axioms.toList}"
    if ((← getEnv).find? n matches some (.thmInfo _)) && !n.isInternalDetail then
      theorems := theorems + 1
      if axioms.isEmpty then logInfo m!"'{n}' does not depend on any axioms"
      else logInfo m!"'{n}' depends on axioms: {axioms.toList}"
  if theorems == 0 then throwError "no theorem in namespace {ns}"
  unless bad.isEmpty do
    throwError "axioms other than {allowed}:{indentD (MessageData.joinSep bad.toList "\n")}"
