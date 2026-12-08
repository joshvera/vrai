import Veil.Frontend.DSL.Action.Semantics.Definitions
import Composed.Veil

/-!
# The Veil transcription is Veil

`Composed/Veil.lean` transcribes Veil's action semantics (verse-lab/veil b1128cc5, which pins
Loom dc269f2) because Veil cannot be imported on Lean 4.36. This package builds on Lean 4.35
against Veil at that commit and proves the transcription equal to the original. So the theorems
of `Composed/Veil.lean` are theorems about Veil's own definitions; they are restated here with
Veil's definitions on the left.

Unlike Lentil's, the equalities are not all `rfl`: the transcription is a separate inductive
type, and Loom's `wp` is a monad algebra folded through three transformers. What is proved:

* **Types.** `toDiv`/`ofDiv` is an isomorphism between Loom's `DivM` and the transcribed one.
  `VeilExecM m ρ σ α` is `ρ → σ → DivM (Except Int α × σ)` by `rfl` (`veilExecM_eq`), so
  `toExec`/`ofExec` is an isomorphism with `ExecM ρ σ α`. `toTrans`/`ofTrans` is an isomorphism
  between `VeilM m ρ σ α` and `Prog ρ σ α`, structural over Loom's `NonDetT`. The `Mode` index
  is a phantom and is dropped.
* **Base `wp`.** `base_wp`: Loom's `wp` of a `VeilExecM` computation, under any algebra `inst`
  of `DivM` over `Prop` and any handler `hd`, is `basePost hd (inst.μ .div)`.
* **`wp`.** `demonic_wp_eq` and `angelic_wp_eq`: `DemonicChoice.NonDetT.wp` is `wpD` and
  `AngelicChoice.NonDetT.wp` is `wpAng` of the translation, at `D = inst.μ .div`. That is
  `True` under `PartialCorrectness` and `False` under `TotalCorrectness` (`DivM.total`), by
  `rfl`: `wpD_partial_eq`, `wpD_total_eq`, `wpAng_partial_eq`, `wpAng_total_eq`.
* **Readings.** `demonSucc_eq`, `demonFail_eq`, `ignoreEx_eq`, `angelFail_eq`, on Loom's
  generic `wp` as Veil writes it, and `*_triple` for the triples.
* **Derived notions.** `toTransition_eq`, `enabled_eq`, `toTransitionDerived_eq`,
  `operational_eq`.
* **Headline theorems on the originals.** `wpD_iff`, `wpD_total_iff`, `wpAng_iff`,
  `toTransition_iff`, `enabled_iff`, `toTransitionDerived_iff`, `operational_iff`.

Universes are fixed at `Type`, as in Veil: `VeilExecM` and `VeilM` take `ρ σ α : Type`.
-/

open Loom Loom.Order Veil

namespace InteropVeil

open Composed.Veil (ExecM Prog basePost wpD wpAng ofVeil)

variable {m : Mode} {ρ σ α β : Type}

/-! ## Types -/

/-- Loom's `DivM` to the transcribed one. -/
def toDiv : _root_.DivM α → Composed.Veil.DivM α
  | .res x => .res x
  | .div => .div

/-- The transcribed `DivM` to Loom's. -/
def ofDiv : Composed.Veil.DivM α → _root_.DivM α
  | .res x => .res x
  | .div => .div

@[simp] theorem toDiv_ofDiv (x : Composed.Veil.DivM α) : toDiv (ofDiv x) = x := by
  cases x <;> rfl

@[simp] theorem ofDiv_toDiv (x : _root_.DivM α) : ofDiv (toDiv x) = x := by
  cases x <;> rfl

/-- `VeilExecM` unfolds to a function into Loom's `DivM`, whatever the mode. -/
theorem veilExecM_eq :
    VeilExecM m ρ σ α = (ρ → σ → _root_.DivM (Except Int α × σ)) := rfl

/-- `VeilExecM m ρ σ β` to its transcription `ExecM ρ σ β`. -/
def toExec (c : VeilExecM m ρ σ β) : ExecM ρ σ β := fun r s => toDiv (c r s)

/-- The converse of `toExec`. -/
def ofExec (c : ExecM ρ σ β) : VeilExecM m ρ σ β := fun r s => ofDiv (c r s)

@[simp] theorem toExec_ofExec (c : ExecM ρ σ β) : toExec (m := m) (ofExec c) = c := by
  funext r s
  exact toDiv_ofDiv _

@[simp] theorem ofExec_toExec (c : VeilExecM m ρ σ β) : ofExec (toExec c) = c := by
  funext r s
  exact ofDiv_toDiv _

/-- `VeilM m ρ σ α` to its transcription `Prog ρ σ α`, structurally over Loom's `NonDetT`. -/
def toTrans : VeilM m ρ σ α → Prog ρ σ α
  | .pure a => .pure a
  | .vis c f => .vis (toExec c) fun b => toTrans (f b)
  | .pickCont τ p f => .pickCont τ p fun a => toTrans (f a)

/-- The converse of `toTrans`. -/
def ofTrans : Prog ρ σ α → VeilM m ρ σ α
  | .pure a => .pure a
  | .vis c f => .vis (ofExec c) fun b => ofTrans (f b)
  | .pickCont τ p f => .pickCont τ p fun a => ofTrans (f a)

theorem toTrans_ofTrans (p : Prog ρ σ α) : toTrans (m := m) (ofTrans p) = p := by
  induction p with
  | pure a => rfl
  | vis c f ih => simp only [ofTrans, toTrans, toExec_ofExec, ih]
  | pickCont τ p f ih => simp only [ofTrans, toTrans, ih]

theorem ofTrans_toTrans (x : VeilM m ρ σ α) : ofTrans (toTrans x) = x := by
  induction x with
  | pure a => rfl
  | vis c f ih => simp only [ofTrans, toTrans, ofExec_toExec, ih]
  | pickCont τ p f ih => simp only [ofTrans, toTrans, ih]

/-! ## The base monad's `wp` -/

theorem embed_prop (p : Prop) : (⌜p⌝ : Prop) = p := by
  by_cases h : p <;> simp [Loom.Order.embed, h]

theorem embed_apply {ι : Type} {l : Type} [CompleteLattice l] (p : Prop) (i : ι) :
    (⌜p⌝ : ι → l) i = ⌜p⌝ := by
  by_cases h : p <;> simp [Loom.Order.embed, h]

/-- Loom's `wp` of a base computation, under any algebra of `DivM` over `Prop` and any
handler, is the transcribed `basePost`, with the algebra's value at `div` for divergence. -/
theorem base_wp [inst : MAlgOrdered _root_.DivM Prop] (hd : Int → Prop) [IsHandler hd]
    (c : VeilExecM m ρ σ β) (post : β → ρ → σ → Prop) (r : ρ) (s : σ) :
    wp c post r s = basePost hd (inst.μ .div) (fun b s' => post b r s') (toExec c r s) := by
  have hres : ∀ p : Prop, inst.μ (.res p) = p := inst.μ_ord_pure
  have key : ∀ y : _root_.DivM (Except Int β × σ), c r s = y →
      wp c post r s = basePost hd (inst.μ .div) (fun b s' => post b r s') (toDiv y) := by
    intro y hy
    show inst.μ _ = _
    simp only [Functor.map, ExceptT.map, StateT.map, ExceptT.mk, bind, StateT.bind, pure, hy]
    rcases y with ⟨⟨e | b, t⟩⟩ | _
    · exact (hres _).trans ((embed_apply _ _).trans (embed_prop _))
    · exact hres _
    · rfl
  exact key _ rfl

/-! ## `wp` over choices -/

/-- **Loom's demonic `wp` at Veil's instance is `wpD`**, for any algebra of `DivM` over `Prop`
and any handler. -/
theorem demonic_wp_eq [inst : MAlgOrdered _root_.DivM Prop] (hd : Int → Prop) [IsHandler hd]
    (x : VeilM m ρ σ α) (post : α → ρ → σ → Prop) (r : ρ) (s : σ) :
    DemonicChoice.NonDetT.wp x post r s = wpD hd (inst.μ .div) (toTrans x) post r s := by
  induction x generalizing r s with
  | pure a => rfl
  | vis c f ih =>
    show wp c (fun a => DemonicChoice.NonDetT.wp (f a) post) r s = _
    rw [base_wp hd]
    have h : (fun b s' => DemonicChoice.NonDetT.wp (f b) post r s') =
        fun b s' => wpD hd (inst.μ .div) (toTrans (f b)) post r s' := by
      funext b s'
      exact ih b r s'
    rw [h]
    rfl
  | pickCont τ p f ih =>
    show (⨅ a, ⨅ _ha : p a, DemonicChoice.NonDetT.wp (f a) post) r s =
      ∀ a, p a → wpD hd (inst.μ .div) (toTrans (f a)) post r s
    rw [pi_iInf_apply, pi_iInf_apply, prop_iInf]
    apply forall_congr
    intro a
    rw [pi_iInf_apply, pi_iInf_apply, prop_iInf, ih]

/-- **Loom's angelic `wp` at Veil's instance is `wpAng`.** -/
theorem angelic_wp_eq [inst : MAlgOrdered _root_.DivM Prop] (hd : Int → Prop) [IsHandler hd]
    (x : VeilM m ρ σ α) (post : α → ρ → σ → Prop) (r : ρ) (s : σ) :
    AngelicChoice.NonDetT.wp x post r s = wpAng hd (inst.μ .div) (toTrans x) post r s := by
  induction x generalizing r s with
  | pure a => rfl
  | vis c f ih =>
    show wp c (fun a => AngelicChoice.NonDetT.wp (f a) post) r s = _
    rw [base_wp hd]
    have h : (fun b s' => AngelicChoice.NonDetT.wp (f b) post r s') =
        fun b s' => wpAng hd (inst.μ .div) (toTrans (f b)) post r s' := by
      funext b s'
      exact ih b r s'
    rw [h]
    rfl
  | pickCont τ p f ih =>
    show (⨆ a, ⌜p a⌝ ⊓ AngelicChoice.NonDetT.wp (f a) post) r s =
      ∃ a, p a ∧ wpAng hd (inst.μ .div) (toTrans (f a)) post r s
    rw [pi_iSup_apply, pi_iSup_apply, prop_iSup]
    congr 1
    funext a
    show ((⌜p a⌝ : ρ → σ → Prop) r s ∧ AngelicChoice.NonDetT.wp (f a) post r s) = _
    rw [embed_apply, embed_apply, embed_prop, ih]

/-- Loom's generic `wp` on `VeilM` under `DemonicChoice`, which is how Veil writes it, is
`wpD` of the translation (`DemonicChoice.NonDetT.wp_eq_wp`). -/
theorem wp_demonic_eq [inst : MAlgOrdered _root_.DivM Prop] (hd : Int → Prop) [IsHandler hd]
    (x : VeilM m ρ σ α) (post : α → ρ → σ → Prop) :
    (open DemonicChoice in wp x post) = wpD hd (inst.μ .div) (toTrans x) post := by
  funext r s
  rw [DemonicChoice.NonDetT.wp_eq_wp]
  exact demonic_wp_eq hd x post r s

/-- Loom's generic `wp` on `VeilM` under `AngelicChoice` is `wpAng` of the translation. -/
theorem wp_angelic_eq [inst : MAlgOrdered _root_.DivM Prop] (hd : Int → Prop) [IsHandler hd]
    (x : VeilM m ρ σ α) (post : α → ρ → σ → Prop) :
    (open AngelicChoice in wp x post) = wpAng hd (inst.μ .div) (toTrans x) post := by
  funext r s
  rw [AngelicChoice.NonDetT.wp_eq_wp]
  exact angelic_wp_eq hd x post r s

/-! ## Partial and total correctness

The divergence postcondition is `True` under `PartialCorrectness` and `False` under
`TotalCorrectness`, where the instance is `DivM.total Prop`. -/

section correctness
variable (hd : Int → Prop) (x : VeilM m ρ σ α) (post : α → ρ → σ → Prop)

theorem wpD_partial_eq :
    (open PartialCorrectness in let _ : IsHandler hd := ⟨⟩; DemonicChoice.NonDetT.wp x post) =
      wpD hd True (toTrans x) post := by
  letI : IsHandler hd := ⟨⟩
  funext r s
  exact demonic_wp_eq (inst := PartialCorrectness.instMAlgOrderedDivMProp) hd x post r s

theorem wpD_total_eq :
    (open TotalCorrectness in let _ : IsHandler hd := ⟨⟩; DemonicChoice.NonDetT.wp x post) =
      wpD hd False (toTrans x) post := by
  letI : IsHandler hd := ⟨⟩
  funext r s
  exact demonic_wp_eq (inst := DivM.total Prop) hd x post r s

theorem wpAng_partial_eq :
    (open PartialCorrectness in let _ : IsHandler hd := ⟨⟩; AngelicChoice.NonDetT.wp x post) =
      wpAng hd True (toTrans x) post := by
  letI : IsHandler hd := ⟨⟩
  funext r s
  exact angelic_wp_eq (inst := PartialCorrectness.instMAlgOrderedDivMProp) hd x post r s

theorem wpAng_total_eq :
    (open TotalCorrectness in let _ : IsHandler hd := ⟨⟩; AngelicChoice.NonDetT.wp x post) =
      wpAng hd False (toTrans x) post := by
  letI : IsHandler hd := ⟨⟩
  funext r s
  exact angelic_wp_eq (inst := DivM.total Prop) hd x post r s

/-! ## Veil's four readings -/

/-- `IgnoreEx hd` is `wpD hd True`. -/
theorem ignoreEx_eq : [IgnoreEx hd| wp x post] = wpD hd True (toTrans x) post := by
  letI : IsHandler hd := ⟨⟩
  exact wp_demonic_eq (inst := PartialCorrectness.instMAlgOrderedDivMProp) hd x post

/-- `DemonSucc` is `wpD (fun _ => True) True`. -/
theorem demonSucc_eq : [DemonSucc| wp x post] = wpD (fun _ => True) True (toTrans x) post :=
  ignoreEx_eq _ x post

/-- `DemonFail` is `wpD (fun _ => False) True`. -/
theorem demonFail_eq : [DemonFail| wp x post] = wpD (fun _ => False) True (toTrans x) post :=
  ignoreEx_eq _ x post

/-- The demonic total reading, which is none of Veil's four, is `wpD hd False`. -/
theorem demonTotal_eq :
    (open TotalCorrectness DemonicChoice in let _ : IsHandler hd := ⟨⟩; wp x post) =
      wpD hd False (toTrans x) post := by
  letI : IsHandler hd := ⟨⟩
  exact wp_demonic_eq (inst := DivM.total Prop) hd x post

/-- The angelic total reading with any handler is `wpAng hd False`. -/
theorem angelTotal_eq :
    (open TotalCorrectness AngelicChoice in let _ : IsHandler hd := ⟨⟩; wp x post) =
      wpAng hd False (toTrans x) post := by
  letI : IsHandler hd := ⟨⟩
  exact wp_angelic_eq (inst := DivM.total Prop) hd x post

/-- `AngelFail` is `wpAng (fun _ => False) False`. -/
theorem angelFail_eq : [AngelFail| wp x post] = wpAng (fun _ => False) False (toTrans x) post :=
  angelTotal_eq _ x post

variable (pre : ρ → σ → Prop)

theorem ignoreEx_triple :
    [IgnoreEx hd| triple pre x post] ↔ ∀ r s, pre r s → wpD hd True (toTrans x) post r s := by
  rw [← ignoreEx_eq]
  exact Iff.rfl

theorem demonSucc_triple :
    [DemonSucc| triple pre x post] ↔
      ∀ r s, pre r s → wpD (fun _ => True) True (toTrans x) post r s :=
  ignoreEx_triple _ x post pre

theorem demonFail_triple :
    [DemonFail| triple pre x post] ↔
      ∀ r s, pre r s → wpD (fun _ => False) True (toTrans x) post r s :=
  ignoreEx_triple _ x post pre

theorem angelFail_triple :
    [AngelFail| triple pre x post] ↔
      ∀ r s, pre r s → wpAng (fun _ => False) False (toTrans x) post r s := by
  rw [← angelFail_eq]
  exact Iff.rfl

end correctness

/-! ## Transitions, enabledness and the operational reading -/

theorem toTransition_eq (x : VeilM m ρ σ α) :
    x.toTransition = Composed.Veil.toTransition (toTrans x) := by
  funext r₀ s₀ s₁
  exact propext (angelFail_triple x _ _)

theorem enabled_eq (x : VeilM m ρ σ α) : x.enabled = Composed.Veil.enabled (toTrans x) :=
  angelFail_eq x _

/-- `Cont.inv` is the complement of the `wp` at the complement of the postcondition, which
is how the transcription spells it. -/
theorem toTransitionDerived_eq (x : VeilM m ρ σ α) :
    x.toTransitionDerived = Composed.Veil.toTransitionDerived (toTrans x) := by
  funext r₀ s₀ s₁
  show (¬ [IgnoreEx (fun _ => True)| wp x fun _ r s => ¬ (r = r₀ ∧ s = s₁)] r₀ s₀) = _
  rw [ignoreEx_eq]
  rfl

theorem operational_eq (c : VeilExecM m ρ σ α) :
    c.operational = Composed.Veil.operational (toExec c) := by
  funext r₀ s₀ s₁ res
  unfold VeilExecM.operational Composed.Veil.operational toExec
  rcases c r₀ s₀ with ⟨⟨e | a, t⟩⟩ | _ <;> rfl

/-! ## The headline theorems of `Composed/Veil.lean`, on Veil's definitions -/

section headline
variable (x : VeilM m ρ σ α) (r : ρ) (s s' : σ)

/-- `Composed.Veil.wpD_iff` at `D = True`: `IgnoreEx hd`, and so `DemonSucc` and `DemonFail`,
is `wlp` of the image, with `hd` for an error. -/
theorem wpD_iff (hd : Int → Prop) (Q : α → ρ → σ → Prop) :
    [IgnoreEx hd| wp x Q] r s ↔
      (ofVeil r (toTrans x)).wlp (fun a t => Q a r t) (fun e _ => hd e) s := by
  rw [ignoreEx_eq]
  exact (Composed.Veil.wpD_iff hd True _ Q r s).trans Composed.Act.wpD_true

/-- `Composed.Veil.wpD_iff` at `D = False`: the demonic total reading is the total `wp` of
the image. -/
theorem wpD_total_iff (hd : Int → Prop) (Q : α → ρ → σ → Prop) :
    (open TotalCorrectness DemonicChoice in let _ : IsHandler hd := ⟨⟩; wp x Q) r s ↔
      (ofVeil r (toTrans x)).wp (fun a t => Q a r t) (fun e _ => hd e) s := by
  rw [demonTotal_eq]
  exact Composed.Veil.wpD_iff hd False _ Q r s

/-- `Composed.Veil.wpAng_iff`: `AngelFail` is the angelic `wpA` of the image, in which errors
fail. -/
theorem wpAng_iff (Q : α → ρ → σ → Prop) :
    [AngelFail| wp x Q] r s ↔
      (ofVeil r (toTrans x)).wpA (fun a t => Q a r t) (fun _ _ => False) s := by
  rw [angelFail_eq]
  exact Composed.Veil.wpAng_iff _ _ Q r s

/-- `Composed.Veil.toTransition_iff`, on `VeilM.toTransition`. -/
theorem toTransition_iff :
    x.toTransition r s s' ↔ (ofVeil r (toTrans x)).toTransition s s' := by
  rw [toTransition_eq]
  exact Composed.Veil.toTransition_iff _ r s s'

/-- `Composed.Veil.enabled_iff`, on `VeilM.enabled`. -/
theorem enabled_iff : x.enabled r s ↔ ∃ s', (ofVeil r (toTrans x)).toTransition s s' := by
  rw [enabled_eq]
  exact Composed.Veil.enabled_iff _ r s

/-- `Composed.Veil.toTransitionDerived_iff`, on `VeilM.toTransitionDerived`. -/
theorem toTransitionDerived_iff :
    x.toTransitionDerived r s s' ↔ (ofVeil r (toTrans x)).toTransition s s' := by
  rw [toTransitionDerived_eq]
  exact Composed.Veil.toTransitionDerived_iff _ r s s'

/-- `Composed.Veil.operational_iff`, on `VeilExecM.operational`. -/
theorem operational_iff (c : VeilExecM m ρ σ α) (res : Except Int α) :
    c.operational r s s' res ↔
      (Composed.Veil.base (toExec c r)).Run s (Composed.Veil.resOut (res, s')) := by
  rw [operational_eq]
  exact Composed.Veil.operational_iff _ r s s' res

end headline

end InteropVeil

#print axioms InteropVeil.toTrans_ofTrans
#print axioms InteropVeil.ofTrans_toTrans
#print axioms InteropVeil.base_wp
#print axioms InteropVeil.demonic_wp_eq
#print axioms InteropVeil.angelic_wp_eq
#print axioms InteropVeil.wpD_partial_eq
#print axioms InteropVeil.wpD_total_eq
#print axioms InteropVeil.wpAng_total_eq
#print axioms InteropVeil.ignoreEx_eq
#print axioms InteropVeil.demonSucc_eq
#print axioms InteropVeil.demonFail_eq
#print axioms InteropVeil.angelFail_eq
#print axioms InteropVeil.toTransition_eq
#print axioms InteropVeil.enabled_eq
#print axioms InteropVeil.toTransitionDerived_eq
#print axioms InteropVeil.operational_eq
#print axioms InteropVeil.wpD_iff
#print axioms InteropVeil.wpD_total_iff
#print axioms InteropVeil.wpAng_iff
#print axioms InteropVeil.toTransition_iff
#print axioms InteropVeil.enabled_iff
#print axioms InteropVeil.toTransitionDerived_iff
#print axioms InteropVeil.operational_iff
