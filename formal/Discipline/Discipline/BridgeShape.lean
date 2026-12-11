import Discipline.Bridge
import Composed.EffectAnswer

/-!
# The shape of the programs an IR model gives

The effects theorems ask three things of a program's syntax, and every action of
`EModel.ofIR` has all three, with no hypothesis on the model:

* **no loop** (`noLoop_irAct`): the translator builds no `Source.Tm.iter`, so no `Prog.loop`;
  the steps of a term and the handler's programs are in the IR's image (`SpockIR.Img`);
* **listed** (`listed_irAct`, `listed_hd`): every choice is a list, so a search enumerates it;
* **committed** (`committed_irAct`): no guard of the action's own after an operation. For an
  accepted label this is `Discipline.committedB_sound`; a refused label is one blocked step.

Together the first two are `Prog.Searchable` (`searchable_ofIR`): the validator answers on
every log of such a model (`Prog.acheck_answers_id`).
-/

namespace Discipline

open SpockIR
open Composed
open Composed.Prog (inWorld)
open Composed.Source (trans worldH)

/-! ## The handler -/

/-- A program of the IR's image lists its choices. -/
theorem listed_of_img : ∀ {α : Type} {x : Act Val Err α}, Img x → x.Listed
  | _, .step _, h => h
  | _, .bind _ _, h => ⟨listed_of_img h.1, fun a => listed_of_img (h.2 a)⟩
  | _, .loop _ _, h => h.elim

theorem listed_opProg (K : Den) (o : ActionId) (args : List Val) : (opProg K o args).Listed := by
  refine ⟨Act.listed_det, fun t => ⟨listed_of_img (img_actionD _ _ _ _), fun _ =>
    ⟨Act.listed_det, fun y => ?_⟩⟩⟩
  unfold splitOut
  split
  · dsimp only
    split
    · exact ⟨Act.listed_det, fun _ => Act.listed_det⟩
    · exact Act.listed_det
  · exact ⟨Act.listed_det, fun _ => Act.listed_det⟩

theorem listed_opAt (K : Den) (o : ActionId) (p : List PathV) (args : List Val) :
    (opAt K o p args).Listed := by
  refine ⟨Act.listed_det, fun m => ?_⟩
  dsimp only
  split
  · exact Act.listed_det
  · refine ⟨Act.listed_det, fun _ => ⟨listed_opProg _ _ _, fun _ =>
      ⟨Act.listed_det, fun t' => ?_⟩⟩⟩
    dsimp only
    split
    · exact Act.listed_det
    · exact ⟨Act.listed_det, fun _ => Act.listed_det⟩

/-- **The model's handler lists its outcomes.** -/
theorem listed_hd (K : Den) : ∀ β (c : OpE β), (hd K β c).Listed := by
  intro β c
  cases c with
  | call n path args =>
    simp only [hd]
    split
    · exact Act.listed_det
    · split
      · exact listed_opProg _ _ _
      · exact listed_opAt _ _ _ _
  | fill pre m =>
    simp only [hd]
    split
    · split
      · exact ⟨Act.listed_det, fun t => ⟨Act.listed_det, fun _ => Act.listed_det⟩⟩
      · refine ⟨Act.listed_det, fun m => ?_⟩
        dsimp only
        split
        · exact Act.listed_det
        · split
          · exact Act.listed_det
          · exact ⟨Act.listed_det, fun _ => Act.listed_det⟩
    · exact Act.listed_det
  | read n p args =>
    simp only [hd]
    refine ⟨Act.listed_det, fun m => ?_⟩
    dsimp only
    split <;> exact Act.listed_det

/-! ## Terms -/

theorem listed_liftM (m : M Val) : (liftM m).Listed := by
  cases m <;> exact Act.listed_det

/-- The steps of a translated term list their outcomes. -/
theorem listed_adesc (K : Den) (d : ADesc) (ds : List Val) : (d.run K ds).Listed := by
  cases d <;> simp only [ADesc.run] <;>
    first
    | exact listed_liftM _
    | exact Act.listed_det
    | exact Act.listed_pick
    | (split <;> first | exact Act.listed_pick | exact Act.listed_det)

/-- **The translation of a translated term has no loop.** -/
theorem noLoop_trans (K : Den) : ∀ (t : ITm) (δ : Source.Var → Val),
    Prog.NoLoop (trans (t.toTm K) δ) := by
  intro t
  induction t with
  | ret x h => intro δ; exact True.intro
  | act x d ys k ih => intro δ; exact ⟨noLoop_adesc K d _, fun _ => ih _⟩
  | op h' x n b h ys k ih => intro δ; exact ⟨True.intro, fun _ => ih _⟩
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro δ
    simp only [ITm.toTm, Source.trans]
    split
    · exact ih₁ _
    · exact ih₂ _
  | bnd h' x e₁ e₂ ih₁ ih₂ => intro δ; exact ⟨ih₁ _, fun _ => ih₂ _⟩
  | fill h' x pre h ys k ih => intro δ; exact ⟨True.intro, fun _ => ih _⟩
  | rd x n pre h ys k ih => intro δ; exact ⟨True.intro, fun _ => ih _⟩

/-- **The translation of a translated term lists its outcomes.** -/
theorem listed_trans (K : Den) : ∀ (t : ITm) (δ : Source.Var → Val),
    Prog.Listed (trans (t.toTm K) δ) := by
  intro t
  induction t with
  | ret x h => intro δ; exact Act.listed_det
  | act x d ys k ih => intro δ; exact ⟨listed_adesc K d _, fun _ => ih _⟩
  | op h' x n b h ys k ih => intro δ; exact ⟨True.intro, fun _ => ih _⟩
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro δ
    simp only [ITm.toTm, Source.trans]
    split
    · exact ih₁ _
    · exact ih₂ _
  | bnd h' x e₁ e₂ ih₁ ih₂ => intro δ; exact ⟨ih₁ _, fun _ => ih₂ _⟩
  | fill h' x pre h ys k ih => intro δ; exact ⟨True.intro, fun _ => ih _⟩
  | rd x n pre h ys k ih => intro δ; exact ⟨True.intro, fun _ => ih _⟩

/-! ## Actions -/

section Wrap

variable {E : Type → Type} {ε ρ : Type} {x : ρ → Prog E Unit ε ρ} {g : ρ → ρ}

theorem noLoop_wrap (hx : ∀ d, Prog.NoLoop (x d)) : Prog.NoLoop (wrap x g) :=
  ⟨True.intro, fun d => ⟨Prog.noLoop_lift _ _ (hx d), fun _ => True.intro⟩⟩

theorem listed_wrap (hx : ∀ d, Prog.Listed (x d)) : Prog.Listed (wrap x g) :=
  ⟨Act.listed_det, fun d => ⟨Prog.listed_lift _ _ (hx d), fun _ => Act.listed_det⟩⟩

/-- As `committed_wrap`, with reads. -/
theorem committedR_wrap {Rd : ∀ {γ : Type}, E γ → Prop} (hx : ∀ d, Prog.CommittedR Rd (x d)) :
    Prog.CommittedR Rd (wrap x g) :=
  Or.inl ⟨True.intro, fun d =>
    Or.inr ⟨Prog.committedR_lift _ _ (hx d), fun _ => Act.noGuard_det⟩⟩

/-- Reading the state is before any operation, and storing the result is no guard. -/
theorem committed_wrap (hx : ∀ d, (x d).Committed) : (wrap x g).Committed :=
  Or.inl ⟨True.intro, fun d =>
    Or.inr ⟨Prog.committed_lift _ _ (hx d), fun _ => Act.noGuard_det⟩⟩

end Wrap

variable (L : Layout) (K : Den)

theorem noLoop_termOf (l : Label) (d : Val) : Prog.NoLoop (termOf L K l d) := by
  unfold termOf
  split
  · exact noLoop_trans K _ _
  · exact True.intro

theorem listed_termOf (l : Label) (d : Val) : Prog.Listed (termOf L K l d) := by
  unfold termOf
  split
  · exact listed_trans K _ _
  · exact Act.listed_pick

/-- **An action of an IR model has no loop.** -/
theorem noLoop_irAct (l : Label) : Prog.NoLoop (irAct L K l) := by
  unfold irAct
  split
  · exact noLoop_wrap (noLoop_termOf L K l)
  · exact True.intro

/-- **An action of an IR model lists its outcomes.** -/
theorem listed_irAct (l : Label) : Prog.Listed (irAct L K l) := by
  unfold irAct
  split
  · exact listed_wrap (listed_termOf L K l)
  · exact Act.listed_pick

/-- **An action of an IR model is committed, reads aside**: the discipline checker decided
it of the term. -/
theorem committedR_irAct (l : Label) : Prog.CommittedR RdE (irAct L K l) := by
  unfold irAct
  split
  · next hl =>
    obtain ⟨t, ht, -, hok, -⟩ := labelB_spec hl
    refine committedR_wrap fun d => ?_
    simp only [termOf, ht]
    exact Source.committedR_trans _ _ (disciplineRB_sound K hok).2
  · exact True.intro

/-- **An action of an IR model whose term passes the strict check is committed.** -/
theorem committed_irAct {l : Label} (hs : strictB L l = true) : (irAct L K l).Committed := by
  unfold irAct
  split
  · unfold strictB at hs
    split at hs
    · next t ht =>
      refine committed_wrap fun d => ?_
      simp only [termOf, ht]
      exact Source.committed_trans _ _ (disciplineB_sound K hs).2
    · cases hs
  · exact True.intro

/-- **The model of an IR model is searchable**, whatever the model: the validator answers on
every log of it. -/
theorem searchable_ofIR : Prog.Searchable (worldH Val (hd K))
    (fun l => inWorld Val (irAct L K l)) where
  handlerListed _ c := Act.listed_zoom _ _ (listed_hd K _ c)
  handlerNoLoop _ c := Act.noLoop_zoom _ _ (noLoop_hd K _ c)
  actsListed l := Prog.listed_lift _ _ (listed_irAct L K l)
  actsNoLoop l := Prog.noLoop_lift _ _ (noLoop_irAct L K l)

end Discipline
